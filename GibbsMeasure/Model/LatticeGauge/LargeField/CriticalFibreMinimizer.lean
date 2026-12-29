/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreCoarseSum
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreSplitting

/-!
# The print's `H₀ B` in the weighted norms, and (136)

T. Bałaban, CMP 102 (1985), 277, (129)–(136), pp. 297–298, at `η = 1`, for
`H₀ = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`, `m = L^j`, and every coarse field `B` whose colour vectors have norm
at most `β`: `|Δ_{U₀} H₀ B|_{(-3)}`, `|D P D* H₀ B|_{(-3)}`, `|H₀ B|_{(-1)}`,
`|∇ H₀ B|_{(-2)} ≤ K β`, `|Δ' H₀ B|_{(-3)} ≤ K ε β`, and a reduction of (136). Each `_of_sup`
theorem sums its kernel form in `ConstrainedMinimizerLaplacian` over the coarse bonds and keeps
that form's readings: the print's averages are the carrier's tower averages, all links of the
torus, the plaquettes only, `L ≥ 3`, `E = Δ'`, the operator of record with its averaging mass
`Qbᴴ W Qb` (`submatrix_oneFormLaplacian_add_oneFormMass_eq`). The constants depend on `d`, `L`,
`a` and the colour algebra with `b`, `τ` only, before the volume, the depth, the geometry, the
separation and the background.

## Main results

* `exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup`: the second form of (130).
* `exists_norm_covariantLaplacian_add_constrainedMinimizer_le`: a reduction of (136).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-! ### The second form of (130) and the Laplacian of the critical field -/

section PrintSum

open scoped ComplexOrder Real

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The second form of (130), `|Δ_{U₀} H₀ B|_{(-3)} ≤ B₀ |B|`:
`‖(D_Uᴴ D_U (H₀ B))(x, ν)‖ ≤ C ℓ(x)⁻³ β`; the sup form of
`exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three`. -/
theorem exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField ((of fun z z' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          if z.1.2 = z'.1.2 then ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) (z.1.1, z.2) (z'.1.1, z'.2) else 0) *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_laplacian_constrainedMinimizer_normalized_le_pow_three b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hq : 0 ≤ 4 * Fintype.card ι * Real.log L / lam :=
    div_nonneg (mul_nonneg (by positivity) hlog) hlam.le
  have hlq : lam / 2 * (4 * Fintype.card ι * Real.log L / lam) =
      lam / lam * (2 * Fintype.card ι * Real.log L) := by ring
  rw [div_self hlam.ne', one_mul] at hlq
  refine ⟨C * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L lam),
    mul_nonneg hC (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)), εs,
    max ϱs (2 + 4 * Fintype.card ι * Real.log L / lam), νs, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp B β hβ0 hβ x ν₁ ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ₀, hq]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg hlam.le zero_le_two))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have h := norm_euclideanField_mulVec_mulVec_le_of_anchor_decay hgeom hϱ1 hsep hlam hcond _ _
    (x, ν₁) (layerCorner L k Ω x) (mul_nonneg hC (inv_nonneg.2 (pow_nonneg hℓ.le 3)))
    (fun u g hg ↦ H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb
      Qp hQp u g hg x ν₁) B hβ0 hβ
  exact h.trans_eq (by ring)

/-- A REDUCTION of (136), `|Δ_{U₀} A′₁|_{(-3)} ≤ O(1) C₁ B₃ ε₁` for `A′₁ = A₀ + H₀ B`, to the
hypotheses of `exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq` for `v` in the place
of `A₀` (with the bound `B_v`): for every coarse field `B` whose colour vectors have norm at most
`β`, `‖(Δ_U (v + H₀ B)_ν)(x)‖ ≤ C₁ B_v ℓ(x)⁻³ e^{-λ D(x, c₀)} + C₂ ℓ(x)⁻³ β`; at `λ = 0`, with
`B_v` and `β` of order `C₁ B₃ ε₁`, this is (136). -/
theorem exists_norm_covariantLaplacian_add_constrainedMinimizer_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C₁ C₂ lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (v F : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      (torusHessianMatrix b τᵣ W +
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
              (ι → ZMod (towerSize L N K)) × κ) *
          multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ //
              z.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
              (ι → ZMod (towerSize L N K)) × κ))ᴴ) *ᵥ v = F →
      ∀ Bv : ℝ, 0 ≤ Bv →
      (∀ y : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField F y‖ ≤
        Bv * layerScale L k Ω y.1 ^ (-3 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 c₀))) →
      (∀ y : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField v y‖ ≤
        Bv * layerScale L k Ω y.1 ^ (-1 : ℤ) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 c₀))) →
      (∀ (y : ι → ZMod (towerSize L N K)) (ν μ : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s ↦ v ((s.1, ν), s.2))
          (y, μ)‖ ≤ Bv * layerScale L k Ω y ^ (-2 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ (v +
              fun b' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) ((s.1, ν), s.2)) x‖ ≤
          C₁ * Bv * layerScale L k Ω x ^ (-3 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) +
          C₂ * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨C₁, lam₀, ε₁, ϱ₁, ν₁, hC₁, hlam₀, hε₁, H1⟩ :=
    exists_norm_covariantLaplacian_le_of_hessian_landau_mulVec_eq b τ htr hb
      (ι := ι) (κ := κ) (by omega : 2 ≤ L) ha
  obtain ⟨C₂, hC₂, ε₂, ϱ₂, ν₂, hε₂, H2⟩ :=
    exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup b τ htr hb
      (ι := ι) (κ := κ) hL ha
  refine ⟨C₁, C₂, lam₀, min ε₁ ε₂, max ϱ₁ ϱ₂, max ν₁ ν₂, hC₁, hC₂, hlam₀, lt_min hε₁ hε₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp lam hlam hlamle c₀ v F hEq
      Bv hBv hF hv hDv B β hβ0 hβ x ν ↦ ?_⟩
  exact norm_euclideanField_mulVec_add_le_of_componentwise _ v _ x ν
    (H1 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ) hsep W ε
      hε0 (hε.trans (min_le_left _ _)) hW lam hlam hlamle c₀ v F hEq Bv hBv hF hv hDv x ν)
    (H2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ) hsep W ε
      hε0 (hε.trans (min_le_right _ _)) hW Qb hQb Qp hQp B β hβ0 hβ x ν)

/-- `|D P D* H₀ B|_{(-3)} ≤ K |B|` (`D P D*` of (134)): `‖(D P D* (H₀ B))(x, μ)‖ ≤ C ℓ(x)⁻³ β`;
the sup form of `exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le`. -/
theorem exists_norm_one_sub_landau_constrainedMinimizer_normalized_le_of_sup
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField ((((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)) *
          (1 - multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _))ᴴ) *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_torusDiff_one_sub_landau_constrainedMinimizer_normalized_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hq : 0 ≤ 4 * Fintype.card ι * Real.log L / lam :=
    div_nonneg (mul_nonneg (by positivity) hlog) hlam.le
  have hlq : lam / 2 * (4 * Fintype.card ι * Real.log L / lam) =
      lam / lam * (2 * Fintype.card ι * Real.log L) := by ring
  rw [div_self hlam.ne', one_mul] at hlq
  refine ⟨C * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L lam),
    mul_nonneg hC (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)), εs,
    max ϱs (2 + 4 * Fintype.card ι * Real.log L / lam), νs, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp B β hβ0 hβ x μ ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ₀, hq]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg hlam.le zero_le_two))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have h := norm_euclideanField_mulVec_mulVec_le_of_anchor_decay hgeom hϱ1 hsep hlam hcond _ _
    (x, μ) (layerCorner L k Ω x) (mul_nonneg hC (inv_nonneg.2 (pow_nonneg hℓ.le 3)))
    (fun u g hg ↦ H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb
      Qp hQp u g hg x μ) B hβ0 hβ
  exact h.trans_eq (by ring)

/-- `|Δ' H₀ B|_{(-3)} ≤ K ε |B|` (`Δ'` of (134); the form the print states for `H` after (139),
p. 299): at plaquettes within `ε ℓ(p)⁻²` of `1`, `0 ≤ ε ≤ ε_*`,
`‖(Δ' (H₀ B))(x, μ)‖ ≤ C ε ℓ(x)⁻³ β`; the sup form of
`exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le`. -/
theorem exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le_of_sup
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, μ)‖ ≤
        C * ε * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hq : 0 ≤ 4 * Fintype.card ι * Real.log L / lam :=
    div_nonneg (mul_nonneg (by positivity) hlog) hlam.le
  have hlq : lam / 2 * (4 * Fintype.card ι * Real.log L / lam) =
      lam / lam * (2 * Fintype.card ι * Real.log L) := by ring
  rw [div_self hlam.ne', one_mul] at hlq
  refine ⟨C * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L lam),
    mul_nonneg hC (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)), εs,
    max ϱs (2 + 4 * Fintype.card ι * Real.log L / lam), νs, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp B β hβ0 hβ x μ ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ₀, hq]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg hlam.le zero_le_two))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have h := norm_euclideanField_mulVec_mulVec_le_of_anchor_decay hgeom hϱ1 hsep hlam hcond _ _
    (x, μ) (layerCorner L k Ω x)
    (mul_nonneg (mul_nonneg hC hε0) (inv_nonneg.2 (pow_nonneg hℓ.le 3)))
    (fun u g hg ↦ H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb
      Qp hQp u g hg x μ) B hβ0 hβ
  exact h.trans_eq (by ring)

/-- `|H₀ B|_{(-1)} ≤ K |B|` (the value part of T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422,
with its factor `(L^j η)⁻¹`): `‖(H₀ B)(x, ν)‖ ≤ C ℓ(x)⁻¹ β`; the sup form of
`exists_norm_constrainedMinimizer_normalized_le`. -/
theorem exists_norm_constrainedMinimizer_normalized_le_of_sup
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (layerScale L k Ω x)⁻¹ * β := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_constrainedMinimizer_normalized_le b τ htr hb (ι := ι) (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd : (2 : ℝ) ≤ 8 * Fintype.card ι := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    linarith only [h1]
  have hq2 : 2 * Real.log L / lam ≤ 8 * Fintype.card ι * Real.log L / lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hlog) hlam.le
  have hlq : lam / 2 / 2 * (8 * Fintype.card ι * Real.log L / lam) =
      lam / lam * (2 * Fintype.card ι * Real.log L) := by ring
  rw [div_self hlam.ne', one_mul] at hlq
  refine ⟨C * (L * Real.exp (lam / 2 * Fintype.card ι)) *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 2)),
    mul_nonneg (mul_nonneg hC (mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (Real.exp_pos (lam / 2 * Fintype.card ι)).le))
      (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)), εs,
    max ϱs (2 + 8 * Fintype.card ι * Real.log L / lam), νs, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp B β hβ0 hβ x ν₁ ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ2 : 2 + 2 * Real.log L / lam ≤ ϱ := by linarith only [hϱ₀, hq2]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg (div_nonneg hlam.le zero_le_two) zero_le_two))
  exact norm_euclideanField_mulVec_le_of_inv_pow_anchor_decay hgeom hsep hlam hϱ2 hcond _ x ν₁ hC
    (fun u g hg ↦ H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW Qb hQb
      Qp hQp u g hg x ν₁) B hβ0 hβ

/-- `|∇ H₀ B|_{(-2)} ≤ K |B|` (the first-difference part of CMP 99 (3.133)):
`‖D_μ (H₀ B)(·, ν)(x)‖ ≤ C ℓ(x)⁻² β`; the sup form of
`exists_norm_grad_constrainedMinimizer_normalized_le`. -/
theorem exists_norm_grad_constrainedMinimizer_normalized_le_of_sup
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * (layerScale L k Ω x ^ 2)⁻¹ * β := by
  obtain ⟨lam, C, hlam, hC, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_grad_constrainedMinimizer_normalized_le b τ htr hb (ι := ι) (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd : (2 : ℝ) ≤ 8 * Fintype.card ι := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    linarith only [h1]
  have hq2 : 2 * Real.log L / lam ≤ 8 * Fintype.card ι * Real.log L / lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hlog) hlam.le
  have hlq : lam / 2 / 2 * (8 * Fintype.card ι * Real.log L / lam) =
      lam / lam * (2 * Fintype.card ι * Real.log L) := by ring
  rw [div_self hlam.ne', one_mul] at hlq
  refine ⟨C * (L * Real.exp (lam / 2 * Fintype.card ι)) *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 2)),
    mul_nonneg (mul_nonneg hC (mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (Real.exp_pos (lam / 2 * Fintype.card ι)).le))
      (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)), εs,
    max ϱs (2 + 8 * Fintype.card ι * Real.log L / lam), νs, hεs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb Qp hQp B β hβ0 hβ x ν₁ μ' ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ2 : 2 + 2 * Real.log L / lam ≤ ϱ := by linarith only [hϱ₀, hq2]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg (div_nonneg hlam.le zero_le_two) zero_le_two))
  exact norm_euclideanField_grad_mulVec_le_of_inv_pow_anchor_decay hgeom hsep hlam hϱ2 hcond _ _ x
    ν₁ μ' hC (fun u g hg ↦ H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW
      Qb hQb Qp hQp u g hg x ν₁ μ') B hβ0 hβ

end PrintSum

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_add_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantLaplacian_add_constrainedMinimizer_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_one_sub_landau_constrainedMinimizer_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_one_sub_landau_constrainedMinimizer_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_constrainedMinimizer_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_constrainedMinimizer_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_constrainedMinimizer_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_constrainedMinimizer_normalized_le_of_sup
