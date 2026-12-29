/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradientSecondJet
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetColumn
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumnGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurrentMultiplierSecondJetWitness

/-!
# The covariant differences of the columns of `H₁`

T. Bałaban, CMP 99 (1985), 389. The columns of the print's `H₁ = G₁ Q* (Q G₁ Q*)⁻¹` ((3.129)) are
the density kernel of `T₁ = Δ_a - Δ^{(2)}` plus the correction `A u - G̃₁ 𝒲₁ u` on a solution of
`u = s₁ + Θ₁ u` (`exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette`). This file bounds
their covariant differences, one power of the scale below the values
(`exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le`).

* `exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le`:
  `‖D_{μ'} (H₁ m e_c)(·, ν)(x)‖` is at most
  `(C₀ + C₁ ε_J + C₂ B_φ) m_c^{-d} ℓ(x)⁻¹ e^{-(μ/256) D(x, a_c)}`;
* `mul_mul_add_add_add_le_mul_mul_mul`: its constant;
* `grad_pullbackGauge_constrainedMinimizer_sub_single_current_witness`: its hypotheses together at a
  current-carrying curved background with a nonvanishing real multiplier.

Readings as in `MultiscalePulledMinimizerSecondJetValue`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.138), pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The constant of the covariant differences of a column of `H₁`**: with `z = y`,
`0 ≤ ε_J ≤ ε_J*`, `0 ≤ B_φ ≤ B_*` and nonnegative `C₄`, `C₅`, `C_B`, `C_B′`, `M`, `y`, `e`, the
density kernel at `C (y M) (E e)`, the covariant differences of `A u` at
`C₃ (A' + A₁) z e` and those of `G̃₁ 𝒲₁ u` at `(C₄ ε_J + C₅ B_φ) A' z e`, with the source value
`A' = (C_B ε_J + C_B′ B_φ) M` and its transported Hölder constant `A₁ = (C_H ε_J + C_H′ B_φ) M`, add
up to at most `(C E + C₁ ε_J + C₂ B_φ) M y e`, `C₁ = C₃ (C_B + C_H) + K C_B`,
`C₂ = C₃ (C_B′ + C_H′) + K C_B′`, `K = C₄ ε_J* + C₅ B_*`. -/
theorem mul_mul_add_add_add_le_mul_mul_mul
    {C y M E e C₃ CB CB' CH CH' C₄ C₅ εJ εJs Bφ Bs z : ℝ} (hz : z = y) (hC₄ : 0 ≤ C₄)
    (hC₅ : 0 ≤ C₅) (hCB : 0 ≤ CB) (hCB' : 0 ≤ CB') (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs)
    (hBφ : 0 ≤ Bφ) (hBs : Bφ ≤ Bs) (hM : 0 ≤ M) (hy : 0 ≤ y) (he : 0 ≤ e) :
    C * (y * M) * (E * e) + (C₃ * ((CB * εJ + CB' * Bφ) * M + (CH * εJ + CH' * Bφ) * M) * z * e +
        (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * M) * z * e) ≤
      (C * E + (C₃ * (CB + CH) + (C₄ * εJs + C₅ * Bs) * CB) * εJ +
        (C₃ * (CB' + CH') + (C₄ * εJs + C₅ * Bs) * CB') * Bφ) * M * y * e := by
  rw [hz]
  have hX : 0 ≤ (CB * εJ + CB' * Bφ) * M * y * e := by positivity
  have hK : C₄ * εJ + C₅ * Bφ ≤ C₄ * εJs + C₅ * Bs :=
    add_le_add (mul_le_mul_of_nonneg_left hεJs hC₄) (mul_le_mul_of_nonneg_left hBs hC₅)
  have h := mul_le_mul_of_nonneg_right hK hX
  calc C * (y * M) * (E * e) + (C₃ * ((CB * εJ + CB' * Bφ) * M + (CH * εJ + CH' * Bφ) * M) * y * e +
        (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * M) * y * e)
      = C * (y * M) * (E * e) + C₃ * ((CB * εJ + CB' * Bφ) * M + (CH * εJ + CH' * Bφ) * M) * y * e +
        (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * M * y * e) := by ring
    _ ≤ C * (y * M) * (E * e) + C₃ * ((CB * εJ + CB' * Bφ) * M + (CH * εJ + CH' * Bφ) * M) * y * e +
        (C₄ * εJs + C₅ * Bs) * ((CB * εJ + CB' * Bφ) * M * y * e) := add_le_add le_rfl h
    _ = (C * E + (C₃ * (CB + CH) + (C₄ * εJs + C₅ * Bs) * CB) * εJ +
        (C₃ * (CB' + CH') + (C₄ * εJs + C₅ * Bs) * CB') * Bφ) * M * y * e := by ring

section Regime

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

open scoped Matrix.Norms.L2Operator in
/-- **The covariant differences of the columns of `H₁` on the whole torus at CMP 109's average
(0.4), at every small rate, uniformly in the multiplier** (the gradient form of
`exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le`, under its hypotheses
and readings: a READING of the entry `|∇H₁(x, y')|` of the bounds (3.133) that the print extends
to `H₁` on p. 422, not that statement, whose operators live on `Ω₀` with Dirichlet conditions):
for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for
every `0 < μ ≤ μ₀` there are `C₀, C₁, C₂ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`,
bound before the volume, the depth, the geometry, the separation, the background and the
multiplier, with `‖D_{μ'} (H(G₁, Qb) diag(m) e_c)(·, ν)(x)‖ ≤`
`(C₀ + C₁ ε_J + C₂ B_φ) m_c^{-d} ℓ(x)⁻¹ e^{-(μ/256) D(x, a_c)}`.
Proof: the identity of `exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette` and
`norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection` at `H - Ξ`; the covariant
differences of the density kernel
(`exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le`), the value and the
transported Hölder bound at `β = 1/2` of the source
(`exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le`,
`exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le`) and the covariant differences
of the correction (`exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le`). -/
theorem exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₀ C₁ C₂ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < Bs ∧ 0 < εs ∧
      0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
            (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2)) (x, μ')‖ ≤
          (C₀ + C₁ * εJ + C₂ * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            (layerScale L k Ω x)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun Bs₀ h ↦ h.elim fun ν₀ hD2 ↦ ?_
  refine (exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le b τ htr hb
    (ι := ι) (κ := κ) hL ha).elim fun lam₁ h ↦ h.elim fun C hH₁ ↦ ?_
  refine hH₁.2.2.elim fun Bs₁ h ↦ h.elim fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le b τ htr hb
    (ι := ι) hL ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj (β₀ := 1 / 2) (by norm_num)).elim fun μ₃ h₃ ↦ ?_
  refine (exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj (β := 1 / 2) (by norm_num) (by norm_num)).elim fun μ₄ h₄ ↦ ?_
  obtain ⟨_KQ, _CΞ, -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₇, ϱ₇, ν₇, hα₇, H7q⟩ := H7 1 one_pos
  have hlam₁ := hH₁.1
  have hC := hH₁.2.1
  refine ⟨min (min μ₂ μ₃) (min μ₄ (256 * lam₁)), lt_min (lt_min h₂.1 h₃.1)
    (lt_min h₄.1 (mul_pos (by norm_num) hlam₁)), fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun CB h ↦ h.elim fun CB' h ↦ h.elim fun Bs₂ h ↦ h.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦
      h.elim fun νs₂ H₂ ↦ ?_
  refine (h₃.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun CH h ↦ h.elim fun CH' h ↦ h.elim fun Bs₃ h ↦ h.elim fun εs₃ h ↦ h.elim fun ϱs₃ h ↦
      h.elim fun νs₃ H₃ ↦ ?_
  refine (h₄.2 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))).elim
    fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun C₅ h ↦ h.elim fun Bs₄ h ↦ h.elim fun εs₄ h ↦
      h.elim fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦ h.elim fun νs₄ H₄ ↦ ?_
  have hμl : μ / 8 / 32 ≤ lam₁ := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hμ8 : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hCB := H₂.1
  have hCB' := H₂.2.1
  have hCH := H₃.1
  have hCH' := H₃.2.1
  have hC₃ := H₄.1
  have hC₄ := H₄.2.1
  have hC₅ := H₄.2.2.1
  have hεJs₄ := H₄.2.2.2.2.2.1
  have hBs : 0 < min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ Bs₄)) :=
    lt_min (lt_min hD2.2.1 H₁.1) (lt_min H₂.2.2.1 (lt_min H₃.2.2.1 H₄.2.2.2.1))
  have hK : 0 ≤ C₄ * εJs₄ + C₅ * min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ Bs₄)) :=
    add_nonneg (mul_nonneg hC₄ hεJs₄.le) (mul_nonneg hC₅ hBs.le)
  refine ⟨C * Real.exp (μ / 8 / 32 * Fintype.card ι),
    C₃ * (CB + CH) + (C₄ * εJs₄ + C₅ * min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ Bs₄))) * CB,
    C₃ * (CB' + CH') + (C₄ * εJs₄ + C₅ * min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ Bs₄))) * CB',
    min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ Bs₄)),
    min (min (min ε₁ εs₁) (min εs₂ (min εs₃ εs₄))) α₇, εJs₄,
    max (max (max ϱ₀ ϱs₁) (max ϱs₂ (max ϱs₃ ϱs₄))) ϱ₇,
    max (max (max ν₀ νs₁) (max νs₂ (max νs₃ νs₄))) ν₇,
    mul_nonneg hC (Real.exp_pos _).le,
    add_nonneg (mul_nonneg hC₃ (add_nonneg hCB hCH)) (mul_nonneg hK hCB),
    add_nonneg (mul_nonneg hC₃ (add_nonneg hCB' hCH')) (mul_nonneg hK hCB'), hBs,
    lt_min (lt_min (lt_min hD2.1 H₁.2.1) (lt_min H₂.2.2.2.1 (lt_min H₃.2.2.2.1 H₄.2.2.2.2.1)))
      hα₇, hεJs₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ P hP φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ c x ν μ' ↦ ?_⟩
  have hBφs' := hBφs
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hBφs
  obtain ⟨⟨⟨hϱ₀, hϱ₁⟩, hϱ₂, hϱ₃, hϱ₄⟩, hϱ₇⟩ := hϱ
  obtain ⟨⟨⟨hN₀, hN₁⟩, hN₂, hN₃, hN₄⟩, hN₇⟩ := hN
  obtain ⟨⟨⟨hε₁, hεs₁⟩, hεs₂, hεs₃, hεs₄⟩, hα⟩ := hεs
  obtain ⟨⟨hB₀, hB₁⟩, hB₂, hB₃, hB₄⟩ := hBφs
  have hL0 : 0 < L := by omega
  have hD2' := hD2.2.2 N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₁ (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    Dm hDm Rℓ hRℓ P hP φm Bφ hBφ0 hB₀ hφ hφr Ξ hΞ _ rfl
  refine hD2'.2.2.1.elim fun N₁ hNe ↦ ?_
  have hid := hD2'.2.2.2 N₁ hNe
  have hcol := H₂.2.2.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hεs₂ hW εJ hεJ hJ Qb hQb φm Bφ
    hBφ0 hB₂ hφ hφr Ξ hΞ c
  have hhol := H₃.2.2.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hεs₃ hW εJ hεJ hJ Qb hQb φm Bφ
    hBφ0 hB₃ hφ hφr Ξ hΞ c
  have H4 := H₄.2.2.2.2.2.2 N K k Ω hgeom hkK hN₄ ϱ hϱ₄ hsep W ε hε0 hεs₄ hW εJ hεJ hεJs hJ Qb hQb
    φm Bφ hBφ0 hB₄ hφ hφr Ξ hΞ
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
  have H1 := H₁.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hεs₁ hW Qb hQb φm Bφ hBφ0 hB₁ hφ hφr
    Ξ hΞ c.1 (Pi.single c 1) (fun r hr ↦ Classical.byContradiction fun h ↦
      hr (Pi.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)) 1))
  have hs1 : √(∑ r, ‖(Pi.single c 1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
      k Ω × κ → ℂ) r‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c fun r hr ↦ by
        rw [Pi.single_eq_of_ne hr, norm_zero, zero_pow two_ne_zero],
      Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₇ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₇ ϱ hϱ₇ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  have hΞH : Ξ.IsHermitian := by
    rw [hΞ]
    exact Hc.2.2.2.2.2 φm hφr
  subst hWb hQ' hDm hRℓ hP
  have hB6 := submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_sub_eq b τ htr hb Ω
    W (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (L : ℝ) ^ (c.1.1.1.1 : ℕ)) Ξ
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
        Ω W c z 𝒜)) a
  have hm : 0 ≤ (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  refine (norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) N₁
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) (torusHessianMatrix b τᵣ W - Ξ) _
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ _ Qb ((1 - constrainedMinimizer
        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
            gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
      (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
              * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N
                  K))) κ → _)))
                      * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix
                          L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb
                              a +
      (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹)
    (constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb
            a +
      (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
              * diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ
                  ↦ (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ)))
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦ (L : ℝ) ^
        (c.1.1.1.1 : ℕ)) _ (torusDiffMatrix (fun l ↦ 𝒜 (W l))) hRp.isSelfAdjoint
    hRp.isIdempotentElem isHermitian_multiscaleOperator
    ((isHermitian_torusHessianMatrix b τᵣ W).sub hΞH) rfl rfl rfl hB6.1 hB6.2 hNe hid
    (Pi.single c 1)
    (fun x' ↦ C * ((layerScale L k Ω x')⁻¹ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
      (Real.exp (μ / 8 / 32 * Fintype.card ι) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))))))
    (fun x' ↦ C₃ * ((CB * εJ + CB' * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ +
          (CH * εJ + CH' * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        layerScale L k Ω x' ^ (-1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) +
      (C₄ * εJ + C₅ * Bφ) *
        ((CB * εJ + CB' * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        layerScale L k Ω x' ^ (-1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))))
    (fun x' ν' μ'' ↦ ((H1 x' ν' μ'').trans_eq (by rw [hs1, mul_one])).trans
      (mul_le_mul_of_nonneg_left (exp_neg_mul_layerDist_layerCorner_le hgeom hμ8 hμl x' _)
        (mul_nonneg hC (mul_nonneg (inv_nonneg.2 (layerScale_pos hL0 x').le) hm))))
    (fun u hu x' ν' μ'' ↦ (H4 u _ _ hu hcol _ (fun y w hw ↦ hhol y w hw (1 / 2) (by norm_num)
      le_rfl) x' ν' μ'').elim fun h1 h2 ↦ add_le_add h1 h2) x ν μ').trans ?_
  exact mul_mul_add_add_add_le_mul_mul_mul (_root_.zpow_neg_one _) hC₄ hC₅ hCB hCB' hεJ hεJs
    hBφ0 hBφs' hm (inv_nonneg.2 (layerScale_pos hL0 x).le) (Real.exp_pos _).le

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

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

/-- **The joint witness of the covariant differences of the columns of `H₁` at a current-carrying
curved background**: the hypotheses of
`exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le` hold together at one datum
(`2 × 2` matrices, depth `K = k = 1`, the uniform geometry, the background of
`exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero`, the theorem at its rate
`μ₀`), with `ε > 0` and `ε_J > 0` the bound of the current read off the plaquettes, and its
conclusion holds there; for every real multiplier of class `B_φ ≤ B₀` the pulled form does not
reduce to `H - Ξ`: `(H - Ξ) P ≠ 0`.

Exercises: (i) premise satisfiability, jointly; (iii) the curvature, `ε_J > 0`, the current
nonzero at every link along `μ₀`, a nonzero real multiplier of the class and `(H - Ξ) P ≠ 0` for
every multiplier of the class are stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0`; a
lower bound of the covariant differences. -/
theorem grad_pullbackGauge_constrainedMinimizer_sub_single_current_witness [Nonempty κ]
    {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r₀ C₀ C₁ C₂ : ℝ, 0 < r₀ ∧ ∃ (N : ℕ)
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ B₀ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun _ ↦ univ
      0 < ε ∧ 0 < εJ ∧ 0 < B₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      (∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
        (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧
        ∀ c i, ‖φm c i‖ ≤ B₀ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ :=
        diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))
      let Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
          ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ :=
        cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)
      let D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val
      let Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a
      let P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ
      (∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ)
          (Bφ : ℝ), 0 ≤ Bφ → Bφ ≤ B₀ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^
            (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
        let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
            (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
          Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
              (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
                (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                  towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                    ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ))
        (torusHessianMatrix b τᵣ W - Ξ) * P ≠ 0 ∧
        ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (x : ι → ZMod (towerSize L (N + 1) 1)) (ν μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
              (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
              Qb * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                L 1 Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1)
                ((s.1, ν), s.2)) (x, μ')‖ ≤
            (C₀ + C₁ * εJ + C₂ * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              (layerScale L 1 Ω x)⁻¹ *
              Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x
                (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                  else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                    (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  obtain ⟨r₀, hr₀, H4⟩ := exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨C₀, C₁, C₂, Bs, εs, εJs, ϱs, νs, -, -, -, hBs, hεs, hεJs, H⟩ := H4 r₀ hr₀ le_rfl
  obtain ⟨ν₀', ε₁, hε₁, HP⟩ := exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero b
    τ htr hb hL hμν ha proj hproj
  have hpz : proj (Matrix.pauli 0) ≠ 0 := proj_pauli_zero_ne_zero b τ hb proj hproj
  have hpr : 0 < ‖proj‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ hpz ?_)
    rw [(ContinuousLinearMap.opNorm_zero_iff (f := proj)).1 h0]
    exact _root_.zero_apply _
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨μ₀⟩)
  have hc0 : 0 < 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) :=
    mul_pos (mul_pos (mul_pos two_pos hι) hpr) (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
  have hm : 0 < εJs := hεJs
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min εs (min ε₁ (εJs /
      (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1))) := ⟨_, rfl⟩
  have hεt : 0 < ε := by
    rw [hεdef]
    exact lt_min hεs (lt_min hε₁ (div_pos hm (by linarith)))
  have hε₁' : ε ≤ ε₁ := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεs₁ : ε ≤ εs := by
    rw [hεdef]
    exact min_le_left _ _
  have h1 : ε ≤ εJs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, hW, hcurv, hJ, v, p, hv⟩ := HP (max νs ν₀')
    ((le_max_right _ _).trans (Nat.le_succ _)) ε hεt hε₁'
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (max νs ν₀' + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨_, towerSize_eq 1⟩
  have hcur := fun l ↦ norm_current_le_of_plaquette_layerScale_pow hL1 hgeom.nested
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) le_rfl proj W hεt.le hW l
  have hεJm : 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε ≤ εJs := by
    calc 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε ≤
          (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hεt.le
      _ ≤ (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) *
          (εJs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = εJs := mul_div_cancel₀ _ (by linarith)
  have hω : ∀ c : LevelBond (univ : Finset (ι → ZMod
      (towerSize L (max νs ν₀' + 1) 1))) L 1 (fun _ ↦ univ),
      0 ≤ ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 :=
    fun _ ↦ by positivity
  obtain ⟨B₁, hB₁, HB⟩ := Matrix.exists_pos_forall_sub_mulVec_apply_ne_zero
    (torusHessianMatrix b τᵣ W)
    (fun (c : LevelBond (univ : Finset (ι → ZMod
      (towerSize L (max νs ν₀' + 1) 1))) L 1 (fun _ ↦ univ)) (i : κ) ↦
      Matrix.of fun p q : ((ι → ZMod (towerSize L (max νs ν₀' + 1) 1)) × ι) × κ ↦
        ((b.repr (fderiv ℝ
          (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (max νs ν₀' + 1) 1 ↦
            fderiv ℝ (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L
              (max νs ν₀' + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (max νs ν₀' + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
            Yf) 0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
              ℝ) : ℂ))
    hω _ hv
  have hB : 0 < min B₁ Bs := lt_min hB₁ hBs
  refine ⟨r₀, C₀, C₁, C₂, hr₀, max νs ν₀', W, ε,
    2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε, min B₁ Bs, ?_⟩
  intro Ω
  refine ⟨hεt, mul_pos hc0 hεt, hB, hW, hcur, hcurv, hJ, ⟨fun c _ ↦
    ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ), fun c _ ↦ ?_, fun c _ ↦ ?_, fun c _ ↦ ?_⟩, ?_⟩
  · have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hω' : 0 < ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 :=
      div_pos (pow_pos (pow_pos hLr _) _) (pow_pos (pow_pos hLr _) _)
    exact Complex.ofReal_ne_zero.2 (mul_pos hB hω').ne'
  · exact Complex.conj_ofReal _
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_nonneg (mul_nonneg hB.le (hω c))).le
  refine fun φm Bφ hBφ0 hBφ hφ hφr ↦
    ⟨fun hFP ↦ HB Bφ φm (hBφ.trans (min_le_left _ _)) hφ ?_, fun c x ν μ' ↦
      H (max νs ν₀' + 1) 1 1 (fun _ ↦ univ) hgeom le_rfl ((le_max_left _ _).trans
        (Nat.le_succ _)) ϱs le_rfl
        (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W ε hεt.le hεs₁ hW _
        (mul_pos hc0 hεt).le hεJm hcur _ rfl _ rfl _ rfl _ rfl _ rfl
        _ rfl φm Bφ hBφ0 (hBφ.trans (min_le_right _ _)) hφ hφr _ rfl c x ν μ'⟩
  have h1 := congrArg (fun M ↦ (M *ᵥ v) p) hFP
  simp only [zero_mulVec, Pi.zero_apply] at h1
  rw [← mulVec_mulVec] at h1
  exact h1

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mul_mul_add_add_add_le_mul_mul_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_mul_add_add_add_le_mul_mul_mul

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le

/-- info:
'LatticeGauge.Multiscale.grad_pullbackGauge_constrainedMinimizer_sub_single_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.grad_pullbackGauge_constrainedMinimizer_sub_single_current_witness
