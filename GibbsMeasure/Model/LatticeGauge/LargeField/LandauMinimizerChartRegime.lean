/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerLinearizingBound
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChartCovariant

/-!
# The bounds (19)–(21) pass from `A′` to `A′ - H D(A′)`

T. Bałaban, CMP 102 (1985), 277, p. 299: the transformation (47) applied to `A′₁` gives
`A′₁ - H D(A′₁)` satisfying (19)–(21) of p. 281. The mechanism, for every `A′` with `‖A′‖ < r`
(the bounds of `A′₁` themselves, Proposition 6 and (136), are not composed here), at the
chart of the lift of `H_π` in the norm (43)
(`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`), with the readings of
`LandauMinimizerLaplacian` (first domain `Ω₀ = T_η`): `A = A′ - H D(A′)` has the averages of the
linear part of `A′` ((48)), `‖A‖ ≤ ‖A′‖ + K ‖A′‖²` in (43) ((57)–(58)), `|D*D A|_{(-3)}` and
`|Δ_{U₀} A|_{(-3)}` at most those of `A′` plus `K ‖A′‖²`, and `R D* A = R D* A′`.

## Main results

* `mulVec_repr_toFun_retainedLift_eq_zero_of_mul_eq_zero`: `M H_π = 0` gives `M v(H w) = 0`.
* `exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette`: the conditions.
* `retainedLift_linearizingMap_sub_regime_curved_witness`: their joint witness at a curved
  background.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

section Landau

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **A matrix annihilating `H_π` annihilates the coordinates of its lift**: if `M Hπ = 0`, then
`M v(H w) = 0` for the lift `H` of `Hπ` on the columns `g` times `diag(m)`, on every scaled space,
`v` the coordinates of the field in `b.ofSelfAdjoint`. -/
theorem mulVec_repr_toFun_retainedLift_eq_zero_of_mul_eq_zero {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] {L N K : ℕ} [NeZero L] [NeZero N] {P β δ : Type*} [Fintype P]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (M : Matrix δ (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (Hπ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) β ℂ)
    (g : (Σ j : Fin (K + 1), R j) × κ → β) (m : (Σ j : Fin (K + 1), R j) × κ → ℂ)
    (hM : M * Hπ = 0) (w : (j : Fin (K + 1)) → R j → A) :
    M *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
            Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
      (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g *
          Matrix.diagonal m) w) ⟨r.1.1, r.1.2⟩) r.2) =
      (Hπ.submatrix id g * Matrix.diagonal m) *ᵥ
        fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2 := by
    funext r
    rw [retainedLift_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rfl
  have h1 : M * Hπ.submatrix id g = 0 := Matrix.ext fun i j ↦ congrFun (congrFun hM i) (g j)
  rw [hv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.zero_mul, Matrix.zero_mulVec]

/-- The triangle inequality for a matrix applied to a difference, read at one colour vector and
scaled by `t ≥ 0`. -/
theorem mul_norm_euclideanField_mulVec_sub_le {X n m : Type*} [Fintype n] [Fintype m] {t c : ℝ}
    (ht : 0 ≤ t) (M : Matrix (X × n) m ℂ) (u y : m → ℂ) (z : X)
    (h : t * ‖euclideanField (M *ᵥ y) z‖ ≤ c) :
    t * ‖euclideanField (M *ᵥ (u - y)) z‖ ≤ t * ‖euclideanField (M *ᵥ u) z‖ + c := by
  rw [Matrix.mulVec_sub, euclideanField_sub]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht).trans
    ((mul_add _ _ _).trans_le (add_le_add le_rfl h))

end Landau

section Regime

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The bounds (19)–(21) pass from `A′` to `A′ - H D(A′)` up to `K ‖A′‖²`, at the chart of the
lift in the norm (43)** (T. Bałaban, CMP 102 (1985), 277, the step on p. 299 for `A′₁`, here for
every `A′` of the ball; the bounds of `A′₁` are not composed): with the constants chosen
before the volume, on every domain sequence and background as in
`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`, for `‖A′‖ < r` the field
`A₀ = A′ - H D(A′)` has `Φ(A₀) = Φ′(0) A′` ((48)), `‖A₀‖ ≤ ‖A′‖ + K_v ‖A′‖²` ((57)–(58)),
`ℓ³ |D*D A₀|` and `ℓ³ |Δ_{U₀} A₀|` at most those of `A′` plus `K ‖A′‖²` (the bounds before and
after (140) at `B = D(A′)`, with (55)), and `R D* A₀ = R D* A′` (`R D* H = 0`, (45)). -/
theorem exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kv Kc Kl r₃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ Kv ∧ 0 ≤ Kc ∧ 0 ≤ Kl ∧ 0 < r₃ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃, ∀ A₀ : ScaledSup S,
          A₀ = A' - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A') →
          Φ A₀ = fderiv ℂ Φ 0 A' ∧ ‖A₀‖ ≤ ‖A'‖ + Kv * ‖A'‖ ^ 2 ∧
          (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
            layerScale L K Ω x ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (x, ν)‖ ≤
            layerScale L K Ω x ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) (x, ν)‖ + Kc * ‖A'‖ ^ 2) ∧
          (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
            layerScale L K Ω x ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A₀ ⟨s.1, ν⟩) s.2) x‖ ≤
            layerScale L K Ω x ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A' ⟨s.1, ν⟩) s.2) x‖ + Kl * ‖A'‖ ^ 2) ∧
          (Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) =
            (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2 := by
  obtain ⟨K₁, hK₁, ε₁, ϱ₁, ν₁, hε₁, H₁⟩ :=
    exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨K₂, hK₂, ε₂, ϱ₂, ν₂, hε₂, H₂⟩ :=
    exists_norm_covariantLaplacian_retainedLift_le b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨μ, B₀, B₁, η₀, η₁, C₂, C, r, εs, εJs, ϱs, νs, -, -, -, hη₀, hη₁, hC₂, -, hr, hεs, hεJs,
    H₃⟩ := exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  refine ⟨(η₀ + η₁ * εJs) * (4 * C₂), K₁ * (4 * C₂), K₂ * (4 * C₂), r, min ε₁ (min ε₂ εs),
    min ε₁ (min ε₂ εJs), max ϱ₁ (max ϱ₂ ϱs), max ν₁ (max ν₂ νs),
    mul_nonneg (add_nonneg hη₀ (mul_nonneg hη₁ hεJs.le)) (mul_nonneg (by norm_num) hC₂),
    mul_nonneg hK₁ (mul_nonneg (by norm_num) hC₂), mul_nonneg hK₂ (mul_nonneg (by norm_num) hC₂),
    hr, lt_min hε₁ (lt_min hε₂ hεs), lt_min hε₁ (lt_min hε₂ hεJs),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hε hW εJ hεJ0 hεJ hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS A' hA' A₀ hA₀ ↦ ?_⟩
  have hspec := H₃ N K Mc (((le_max_right _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) W ε hε0
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hW εJ hεJ0
    (hεJ.trans ((min_le_right _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS
  have hA := hspec.2.2.2.2.2.1 A' hA'
  have hH := hspec.2.2.1
  have hR := hspec.2.1
  obtain ⟨S', -⟩ : ∃ S' : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A, True :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, trivial⟩
  obtain ⟨w, hAw, hw⟩ : ∃ w, A₀ = A' - retainedLift S b (retainedBonds L N K Ω) H₀ w ∧
      ‖w‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 := ⟨_, hA₀, hA.2.1⟩
  subst hAw
  have hS' : ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) =
      ScaledSup.toFun (retainedLift S' b (retainedBonds L N K Ω) H₀ w) :=
    funext fun l ↦ (retainedLift_apply S b _ H₀ w l).trans
      (retainedLift_apply S' b _ H₀ w l).symm
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
      (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩)
        r.2) =
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) -
      fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S' b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩)
          r.2 :=
    funext fun r ↦ by simp only [ScaledSup.toFun_sub, hS', Pi.sub_apply, map_sub, Finsupp.coe_sub]
  have hv₂ : ∀ ν : ι, (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ b.ofSelfAdjoint.repr
      (ScaledSup.toFun (A' - retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨s.1, ν⟩) s.2) =
      (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun A' ⟨s.1, ν⟩) s.2) -
      fun s : (ι → ZMod (towerSize L N K)) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S' b (retainedBonds L N K Ω) H₀ w) ⟨s.1, ν⟩) s.2 :=
    fun ν ↦ funext fun s ↦ by
      simp only [ScaledSup.toFun_sub, hS', Pi.sub_apply, map_sub, Finsupp.coe_sub]
  have hεJs' : εJ ≤ εJs := hεJ.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨by rw [hA₀]; exact hA.1, ?_, fun x ν ↦ ?_, fun x ν ↦ ?_, ?_⟩
  · exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (((retainedLift S b (retainedBonds L N K Ω) H₀).le_opNorm w).trans
        ((mul_le_mul (hH.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεJs' hη₁))) hw
          (norm_nonneg _) (add_nonneg hη₀ (mul_nonneg hη₁ hεJs.le))).trans_eq
          (mul_assoc _ _ _).symm)))
  · have hℓ := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    have h1 := H₁ N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W ε
      hε0 (hε.trans (min_le_left _ _)) hW εJ hεJ0 (hεJ.trans (min_le_left _ _)) hJ Qb hQb Wb hWb
      Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S' w x ν
    rw [hv]
    exact mul_norm_euclideanField_mulVec_sub_le (pow_nonneg hℓ.le 3) _ _ _ _
      (h1.trans ((mul_le_mul_of_nonneg_left hw hK₁).trans_eq (mul_assoc _ _ _).symm))
  · have hℓ := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    have h2 := H₂ N K Mc (((le_max_left _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
      (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) W ε hε0
      (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hW εJ hεJ0
      (hεJ.trans ((min_le_right _ _).trans (min_le_left _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
      hRℓ H₀ hH₀ S' w x ν
    rw [hv₂ ν]
    exact mul_norm_euclideanField_mulVec_sub_le (pow_nonneg hℓ.le 3) _ _ _ _
      (h2.trans ((mul_le_mul_of_nonneg_left hw hK₂).trans_eq (mul_assoc _ _ _).symm))
  · rw [hv, Matrix.mulVec_sub, hH₀,
      mulVec_repr_toFun_retainedLift_eq_zero_of_mul_eq_zero S' b _ (Rℓ * Dᴴ) _ _ _ hR w, sub_zero]

end Regime

section Witness

open scoped Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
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

open _root_.Matrix in
/-- The hypotheses of `exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette`
hold together at the curved background of `exists_curved_plaquette_current_const_univ` (`2 × 2`
matrices, depth `1`, every domain the torus, a domain sequence) on the space of the norm (43), and
its conclusion holds there for every `A′` of the ball.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorem; (iii) the curvature and `ε > 0` are stated in the same example. Not (ii). NOT
shown: `ε_J > 0`, a retained row, `D(A′) ≠ 0`, a nonzero left-hand side. -/
theorem retainedLift_linearizingMap_sub_regime_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kv Kc Kl r₃ : ℝ, 0 ≤ Kv ∧ 0 ≤ Kc ∧ 0 ≤ Kl ∧ 0 < r₃ ∧
    ∃ (N : ℕ) (ϱ : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < ε ∧ 0 ≤ εJ ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ hΩ : IsDomainSequence L (N + 1) 1 1 ϱ Ω,
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L (N + 1) 1)
          ((Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ) ℂ,
      H₀ = (constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (1 - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι × ι) (Matrix (Fin 2) (Fin 2) ℂ),
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))
            1 Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))
            1 Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j →
            Matrix (Fin 2) (Fin 2) ℂ := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L (N + 1) 1 Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃, ∀ A₀ : ScaledSup S,
          A₀ = A' - retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ (Dl A') →
          Φ A₀ = fderiv ℂ Φ 0 A' ∧ ‖A₀‖ ≤ ‖A'‖ + Kv * ‖A'‖ ^ 2 ∧
          (∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
            layerScale L 1 Ω x ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
              fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (x, ν)‖ ≤
            layerScale L 1 Ω x ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
              fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) (x, ν)‖ + Kc * ‖A'‖ ^ 2) ∧
          (∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
            layerScale L 1 Ω x ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A₀ ⟨s.1, ν⟩) s.2) x‖ ≤
            layerScale L 1 Ω x ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A' ⟨s.1, ν⟩) s.2) x‖ + Kl * ‖A'‖ ^ 2) ∧
          (Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) =
            (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2 := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨Kv, Kc, Kl, r₃, εs, εJs, ϱs, νs, hKv, hKc, hKl, hr₃, hεs, hεJs, H⟩ :=
    exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L (νs + 1) 1) (L := L) hμν
      (lt_min hεs hεJs) proj
  refine ⟨Kv, Kc, Kl, r₃, hKv, hKc, hKl, hr₃, νs, ϱs, W, ε, εJ, hcurv, hε, hJ0, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  exact ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hW, hJ,
    fun hΩ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦
      H (νs + 1) 1 1 (Nat.le_succ _) ϱs _ hΩ le_rfl W ε hε.le (hεm.trans (min_le_left _ _)) hW εJ
        hJ0 (hJm.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mulVec_repr_toFun_retainedLift_eq_zero_of_mul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mulVec_repr_toFun_retainedLift_eq_zero_of_mul_eq_zero

/-- info:
'LatticeGauge.Multiscale.mul_norm_euclideanField_mulVec_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_norm_euclideanField_mulVec_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette

/-- info:
'LatticeGauge.Multiscale.retainedLift_linearizingMap_sub_regime_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.retainedLift_linearizingMap_sub_regime_curved_witness
