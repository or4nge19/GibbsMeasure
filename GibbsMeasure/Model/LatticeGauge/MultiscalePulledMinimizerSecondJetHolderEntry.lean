/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradientSecondJetHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetColumnHolderWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetColumnGradient

/-!
# The third entry of (3.133) for the columns of `H₁`

T. Bałaban, CMP 99 (1985), 389. The columns of the print's `H₁ = G₁ Q* (Q G₁ Q*)⁻¹` ((3.129)) are
the density kernel of `T₁ = Δ_a - Δ^{(2)}` plus the correction `A u - G̃₁ 𝒲₁ u` on a solution of
`u = s₁ + Θ₁ u`. This file bounds the transported Hölder norm (3.40) of their cut covariant
differences, the third entry of (3.133) (p. 422), from the three terms.

* `exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le`: the bound
  `(C₀ + C₁ ε_J + C₂ B_φ) (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-(μ/256) D(y, a_c)}` for
  every `0 ≤ β ≤ β₀ < 1`;
* `exists_pullbackGauge_constrainedMinimizer_sub_column_bounds`: the three entries of (3.133)
  (values, covariant differences, their transported Hölder norm) together, a READING;
* `mul_add_mul_add_mul_le_of_holder_sub`: the constant of the third entry;
* `pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_current_witness`: the hypotheses of
  the third entry together at a current-carrying curved background, with its conclusion there.

Readings as in `MultiscalePulledMinimizerSecondJetValue`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), (3.45), pp. 397–398, (3.111)–(3.138), pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The constant of the third entry of (3.133) for a column of `H₁`**: the density kernel at
`C_f Z a b I M e₁`, the term `A u` at the source `(C_B ε_J + C_B′ B_φ) M` with the transported
Hölder constant `(C_H ε_J + C_H′ B_φ) M`, and the term `G̃₁ 𝒲₁ u` at `C₄ ε_J + C₅ B_φ`, with
`ℓ_m = I`, `e₁ ≤ e₂`, `0 ≤ ε_J ≤ ε_J*`, `0 ≤ B_φ ≤ B_*` and nonnegative data, sum to at most
`(C_f + C₁ ε_J + C₂ B_φ) Z a b I M e₂`. -/
theorem mul_add_mul_add_mul_le_of_holder_sub
    {Cf CA C₄ C₅ CB CB' CH CH' εJ εJs Bφ Bs Zs a b I M e₁ e₂ ℓm : ℝ} (hCf : 0 ≤ Cf)
    (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hCB : 0 ≤ CB) (hCB' : 0 ≤ CB') (hεJ : 0 ≤ εJ)
    (hεJs : εJ ≤ εJs) (hBφ : 0 ≤ Bφ) (hBs : Bφ ≤ Bs)
    (hZs : 0 ≤ Zs) (ha : 0 ≤ a) (hb : 0 ≤ b) (hI : 0 ≤ I) (hM : 0 ≤ M) (he : e₁ ≤ e₂)
    (he₂ : 0 ≤ e₂) (hℓm : ℓm = I) :
    Cf * Zs * a * b * I * M * e₁ +
      (CA * Zs * a * b * (((CB * εJ + CB' * Bφ) * M + (CH * εJ + CH' * Bφ) * M) * ℓm * e₂) +
        (C₄ * εJ + C₅ * Bφ) * Zs * a * b * ((CB * εJ + CB' * Bφ) * M * ℓm * e₂)) ≤
      (Cf + (CA * (CB + CH) + (C₄ * εJs + C₅ * Bs) * CB) * εJ +
        (CA * (CB' + CH') + (C₄ * εJs + C₅ * Bs) * CB') * Bφ) * Zs * a * b * I * M * e₂ := by
  rw [hℓm]
  have hX : 0 ≤ Zs * a * b * I * M * e₂ := by positivity
  have h1 : Cf * Zs * a * b * I * M * e₁ ≤ Cf * Zs * a * b * I * M * e₂ :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hK : C₄ * εJ + C₅ * Bφ ≤ C₄ * εJs + C₅ * Bs :=
    add_le_add (mul_le_mul_of_nonneg_left hεJs hC₄) (mul_le_mul_of_nonneg_left hBs hC₅)
  have hY : 0 ≤ (CB * εJ + CB' * Bφ) * (Zs * a * b * I * M * e₂) := by positivity
  have h3 := mul_le_mul_of_nonneg_right hK hY
  calc _ = Cf * Zs * a * b * I * M * e₁ +
        (CA * ((CB + CH) * εJ + (CB' + CH') * Bφ) * (Zs * a * b * I * M * e₂) +
          (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * (Zs * a * b * I * M * e₂))) := by ring
    _ ≤ Cf * Zs * a * b * I * M * e₂ +
        (CA * ((CB + CH) * εJ + (CB' + CH') * Bφ) * (Zs * a * b * I * M * e₂) +
          (C₄ * εJs + C₅ * Bs) * ((CB * εJ + CB' * Bφ) * (Zs * a * b * I * M * e₂))) :=
        add_le_add h1 (add_le_add le_rfl h3)
    _ = _ := by ring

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
/-- **The third entry of (3.133) for the columns of `H₁` on the whole torus at CMP 109's average
(0.4), at every small rate, uniformly in the multiplier, with one constant for all exponents up to
`β₀`** (the transported Hölder form of
`exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le`, under its hypotheses and
readings: a READING of the entry `‖ζ ∇H₁(·, y′)‖_β` of the bounds (3.133) that the print extends to
`H₁` on p. 422, not that statement, whose operators live on `Ω₀` with Dirichlet conditions): for
`L ≥ 3`, `a > 0`, an observation radius `R` and `0 ≤ β₀ < 1` there is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are `C₀, C₁, C₂ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound
before the volume, the depth, the geometry, the separation, the background and the multiplier, with
`‖T_w (ζ D_{μ'} (H(G₁, Qb) diag(m) e_c)(·, ν))(x_w) -
(ζ D_{μ'} (H(G₁, Qb) diag(m) e_c)(·, ν))(x)‖ ≤`
`(C₀ + C₁ ε_J + C₂ B_φ) (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-(μ/256) D(y, a_c)}` for every
`0 ≤ β ≤ β₀`, cutoff `ζ` near `y` and word `w`. Proof: the identity of
`exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette` and
`norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection` at `H - Ξ`; the density kernel
(`exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le`); the value and the
transported Hölder bound at `β₁ = (1 + β₀) / 2` of the source
(`exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le`,
`exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le`); the term `A u` at the Hölder
source (`exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_hessianCurlDefect_sub` at `(β₀, β₁)`,
the form of (3.45)); the term `G̃₁ 𝒲₁ u`
(`exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le`). -/
theorem exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ)
    {β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) :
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
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (β : ℝ),
        0 ≤ β → β ≤ β₀ →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((constrainedMinimizer
                  ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) +
                    D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
                diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((constrainedMinimizer
              ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
            (x, μ')‖ ≤
          (C₀ + C₁ * εJ + C₂ * Bφ) * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
            (w.length : ℝ) ^ β * (layerScale L k Ω y ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hβ₁1 : (1 + β₀) / 2 < 1 := by linarith
  have hβ₀β₁ : β₀ < (1 + β₀) / 2 := by linarith
  refine (exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun Bs₀ h ↦ h.elim fun ν₀ hD2 ↦ ?_
  obtain ⟨Cf, lam₁, Bs₁, εs₁, ϱs₁, νs₁, hlam₁, hBs₁, hεs₁, hCf, H₁⟩ :=
    exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha R
  refine (exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le b τ htr hb
    (ι := ι) hL ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_pathHolonomy_gaugeDefect_sub_conjTranspose_column_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj hβ₁1).elim fun μ₃ h₃ ↦ ?_
  refine (exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_hessianCurlDefect_sub b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj R hβ₀0 hβ₀β₁ hβ₁1).elim fun μ₄ h₄ ↦ ?_
  refine (exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj R).elim fun μ₅ h₅ ↦ ?_
  obtain ⟨_KQ, _CΞ, -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₇, ϱ₇, ν₇, hα₇, H7q⟩ := H7 1 one_pos
  refine ⟨min (min μ₂ μ₃) (min (min μ₄ μ₅) (256 * lam₁)), lt_min (lt_min h₂.1 h₃.1)
    (lt_min (lt_min h₄.1 h₅.1) (mul_pos (by norm_num) hlam₁)), fun μ hμ hμ₀ ↦ ?_⟩
  have hμ₂ : μ ≤ μ₂ := hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ₃ : μ ≤ μ₃ := hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ₄ : μ ≤ μ₄ :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hμ₅ : μ ≤ μ₅ :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hμl : μ / 8 / 32 ≤ lam₁ := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  refine (h₂.2 μ hμ hμ₂).elim fun CB h ↦ h.elim fun CB' h ↦ h.elim fun Bs₂ h ↦ h.elim
    fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  refine (h₃.2 μ hμ hμ₃).elim fun CH h ↦ h.elim fun CH' h ↦ h.elim fun Bs₃ h ↦ h.elim
    fun εs₃ h ↦ h.elim fun ϱs₃ h ↦ h.elim fun νs₃ H₃ ↦ ?_
  refine (h₄.2 μ hμ hμ₄).elim fun CA h ↦ h.elim fun Bs₄ h ↦ h.elim fun εs₄ h ↦ h.elim
    fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦ h.elim fun νs₄ H₄ ↦ ?_
  refine (h₅.2 μ hμ hμ₅).elim fun C₄ h ↦ h.elim fun C₅ h ↦ h.elim fun Bs₅ h ↦ h.elim
    fun εs₅ h ↦ h.elim fun εJs₅ h ↦ h.elim fun ϱs₅ h ↦ h.elim fun νs₅ H₅ ↦ ?_
  have hCB := H₂.1
  have hCB' := H₂.2.1
  have hCH := H₃.1
  have hCH' := H₃.2.1
  have hCA := H₄.1
  have hC45 := H₅.1 β₀ hβ₀0 hβ₀1
  have hBs : 0 < min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ (min Bs₄ Bs₅))) :=
    lt_min (lt_min hD2.2.1 hBs₁) (lt_min H₂.2.2.1 (lt_min H₃.2.2.1 (lt_min H₄.2.1 H₅.2.1)))
  have hεJs : 0 < min εJs₄ εJs₅ := lt_min H₄.2.2.2.1 H₅.2.2.2.1
  have hK : 0 ≤ C₄ β₀ * min εJs₄ εJs₅ +
      C₅ β₀ * min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ (min Bs₄ Bs₅))) :=
    add_nonneg (mul_nonneg hC45.1 hεJs.le) (mul_nonneg hC45.2 hBs.le)
  refine ⟨Cf β₀,
    CA * (CB + CH) + (C₄ β₀ * min εJs₄ εJs₅ +
      C₅ β₀ * min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ (min Bs₄ Bs₅)))) * CB,
    CA * (CB' + CH') + (C₄ β₀ * min εJs₄ εJs₅ +
      C₅ β₀ * min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ (min Bs₄ Bs₅)))) * CB',
    min (min Bs₀ Bs₁) (min Bs₂ (min Bs₃ (min Bs₄ Bs₅))),
    min (min (min ε₁ εs₁) (min εs₂ εs₃)) (min (min εs₄ εs₅) α₇), min εJs₄ εJs₅,
    max (max (max ϱ₀ ϱs₁) (max ϱs₂ ϱs₃)) (max (max ϱs₄ ϱs₅) ϱ₇),
    max (max (max ν₀ νs₁) (max νs₂ νs₃)) (max (max νs₄ νs₅) ν₇),
    hCf β₀ hβ₀0 hβ₀1, add_nonneg (mul_nonneg hCA (add_nonneg hCB hCH)) (mul_nonneg hK hCB),
    add_nonneg (mul_nonneg hCA (add_nonneg hCB' hCH')) (mul_nonneg hK hCB'), hBs,
    lt_min (lt_min (lt_min hD2.1 hεs₁) (lt_min H₂.2.2.2.1 H₃.2.2.2.1))
      (lt_min (lt_min H₄.2.2.1 H₅.2.2.1) hα₇), hεJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs' hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ P hP φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ c β hβ0 hββ₀ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x
      w ↦ ?_⟩
  have hBφs' := hBφs
  have hεJs'' := hεJs'
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hBφs hεJs'
  obtain ⟨⟨⟨hϱ₀, hϱ₁⟩, hϱ₂, hϱ₃⟩, ⟨hϱ₄, hϱ₅⟩, hϱ₇⟩ := hϱ
  obtain ⟨⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩, ⟨hN₄, hN₅⟩, hN₇⟩ := hN
  obtain ⟨⟨⟨hε₁, hεs₁'⟩, hεs₂, hεs₃⟩, ⟨hεs₄, hεs₅⟩, hα⟩ := hεs
  obtain ⟨⟨hB₀, hB₁⟩, hB₂, hB₃, hB₄, hB₅⟩ := hBφs
  obtain ⟨hJ₄, hJ₅⟩ := hεJs'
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
  have H4 := H₄.2.2.2.2 N K k Ω hgeom hkK hN₄ ϱ hϱ₄ hsep W ε hε0 hεs₄ hW εJ hεJ hJ₄ hJ Qb hQb
    φm Bφ hBφ0 hB₄ hφ hφr Ξ hΞ
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
  have H5 := H₅.2.2.2.2 N K k Ω hgeom hkK hN₅ ϱ hϱ₅ hsep W ε hε0 hεs₅ hW εJ hεJ hJ₅ hJ Qb hQb
    φm Bφ hBφ0 hB₅ hφ hφr Ξ hΞ
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
  have H1 := H₁ N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hεs₁' hW Qb hQb φm Bφ hBφ0 hB₁ hφ hφr
    Ξ hΞ c.1 (Pi.single c 1) (fun r hr ↦ Classical.byContradiction fun h ↦
      hr (Pi.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)) 1)) β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ
    hZβ hζZ hζy hζβ ν μ' x w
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
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  have hℓm : layerScale L k Ω y ^ (-2 : ℤ) = (layerScale L k Ω y ^ 2)⁻¹ := by
    rw [_root_.zpow_neg, zpow_ofNat]
  have he : Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
      (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
        else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
          (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) ≤
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
            (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hμl
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))
  refine (norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection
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
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
      (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ζ
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) x ν μ' _ _
    (H1.trans_eq (by rw [hs1, mul_one]))
    (fun u hu ↦ add_le_add
      (H4 u _ _ hu hcol _ (fun y' w' hw' ↦ hhol y' w' hw' ((1 + β₀) / 2) (by linarith) le_rfl)
        β hβ0 hββ₀ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w)
      (H5 u _ _ hu hcol β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w))).trans ?_
  exact mul_add_mul_add_mul_le_of_holder_sub (hCf β₀ hβ₀0 hβ₀1) hC45.1 hC45.2 hCB hCB' hεJ hεJs''
    hBφ0 hBφs' (add_nonneg hZβ hZ) (Real.rpow_nonneg hℓ.le _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (inv_nonneg.2 (pow_nonneg hℓ.le 2)) hm he
    (Real.exp_pos _).le hℓm

open scoped Matrix.Norms.L2Operator in
/-- **The bounds (3.133) for the columns of `H₁`, at the torus reading** (T. Bałaban, CMP 99 (1985),
389, (3.133), p. 422, the three entries `|H₁|`, `|∇H₁|`, `‖ζ ∇H₁‖_β` that the print extends to `H₁`
on p. 422, under the hypotheses and readings of
`exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le`: a READING, not that
statement, whose operators live on `Ω₀` with Dirichlet conditions): one rate `μ₀` and, for every
`0 < μ ≤ μ₀`, one set of thresholds with constants `(C₀ + C₁ ε_J + C₂ B_φ)` for the values,
`(C₃ + C₄ ε_J + C₅ B_φ)` for the covariant differences and `(C₆ + C₇ ε_J + C₈ B_φ)` for their
transported Hölder norm at every `0 ≤ β ≤ β₀ < 1`. Proof:
`exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le`,
`exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le` and
`exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le` at the smallest rate and
the common thresholds. -/
theorem exists_pullbackGauge_constrainedMinimizer_sub_column_bounds [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ)
    {β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 ≤ C₆ ∧ 0 ≤ C₇ ∧ 0 ≤ C₈ ∧ 0 < Bs ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
        (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
              (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
            (C₀ + C₁ * εJ + C₂ * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
                (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                  else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                    (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))))) ∧
        (∀ (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
              (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2)) (x, μ')‖ ≤
            (C₃ + C₄ * εJ + C₅ * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              (layerScale L k Ω x)⁻¹ *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
                (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                  else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                    (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))))) ∧
        ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((constrainedMinimizer
                  ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) +
                    D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
                diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((constrainedMinimizer
              ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
            diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
            (x, μ')‖ ≤
          (C₆ + C₇ * εJ + C₈ * Bφ) * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
            (w.length : ℝ) ^ β * (layerScale L k Ω y ^ 2)⁻¹ *
            (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ₁ h₁ ↦ ?_
  refine (exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj R hβ₀0 hβ₀1).elim fun μ₃ h₃ ↦ ?_
  refine ⟨min μ₁ (min μ₂ μ₃), lt_min h₁.1 (lt_min h₂.1 h₃.1), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C₀, C₁, C₂, Bs₁, εs₁, εJs₁, ϱs₁, νs₁, hC₀, hC₁, hC₂, hBs₁, hεs₁, hεJs₁, H₁⟩ :=
    h₁.2 μ hμ (hμ₀.trans (min_le_left _ _))
  obtain ⟨C₃, C₄, C₅, Bs₂, εs₂, εJs₂, ϱs₂, νs₂, hC₃, hC₄, hC₅, hBs₂, hεs₂, hεJs₂, H₂⟩ :=
    h₂.2 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C₆, C₇, C₈, Bs₃, εs₃, εJs₃, ϱs₃, νs₃, hC₆, hC₇, hC₈, hBs₃, hεs₃, hεJs₃, H₃⟩ :=
    h₃.2 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨C₀, C₁, C₂, C₃, C₄, C₅, C₆, C₇, C₈, min Bs₁ (min Bs₂ Bs₃), min εs₁ (min εs₂ εs₃),
    min εJs₁ (min εJs₂ εJs₃), max ϱs₁ (max ϱs₂ ϱs₃), max νs₁ (max νs₂ νs₃), hC₀, hC₁, hC₂, hC₃,
    hC₄, hC₅, hC₆, hC₇, hC₈, lt_min hBs₁ (lt_min hBs₂ hBs₃), lt_min hεs₁ (lt_min hεs₂ hεs₃),
    lt_min hεJs₁ (lt_min hεJs₂ hεJs₃),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ P hP φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ c ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hεJs hBφs
  obtain ⟨hϱ₁, hϱ₂, hϱ₃⟩ := hϱ
  obtain ⟨hN₁, hN₂, hN₃⟩ := hN
  obtain ⟨hε₁, hε₂, hε₃⟩ := hεs
  obtain ⟨hJ₁, hJ₂, hJ₃⟩ := hεJs
  obtain ⟨hB₁, hB₂, hB₃⟩ := hBφs
  exact ⟨fun x ν ↦ H₁ N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hJ₁ hJ Qb hQb Wb hWb
      Q' hQ' Dm hDm Rℓ hRℓ P hP φm Bφ hBφ0 hB₁ hφ hφr Ξ hΞ c x ν,
    fun x ν μ' ↦ H₂ N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ hJ₂ hJ Qb hQb Wb hWb
      Q' hQ' Dm hDm Rℓ hRℓ P hP φm Bφ hBφ0 hB₂ hφ hφr Ξ hΞ c x ν μ',
    H₃ N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW εJ hεJ hJ₃ hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ
      hRℓ P hP φm Bφ hBφ0 hB₃ hφ hφr Ξ hΞ c⟩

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

/-- **The joint witness of the third entry of (3.133) for the columns of `H₁` at a
current-carrying curved background**: the hypotheses of
`exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le` on the background hold
together at one datum (`2 × 2` matrices, depth `K = k = 1`, the uniform geometry, the background of
`exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero`, the theorem at its rate
`μ₀`), with `ε > 0` and `ε_J > 0`, and its conclusion holds there for every exponent `β ≤ β₀`,
cutoff and word; for every real multiplier of the class, `(H - Ξ) P ≠ 0`.

Exercises: (i) premise satisfiability, jointly; (iii) the curvature, `ε_J > 0`, the current nonzero
at every link along `μ₀`, a nonzero real multiplier of the class and `(H - Ξ) P ≠ 0` for every
multiplier of the class are stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0`; a lower
bound. -/
theorem pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_current_witness [Nonempty κ]
    {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) {β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) :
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
        ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) (β : ℝ),
          0 ≤ β → β ≤ β₀ →
        ∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ζ : (ι → ZMod (towerSize L (N + 1) 1)) → ℂ)
          (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
          (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 1 Ω y) →
          (∀ z z', torusDist z z' ≤ layerScale L 1 Ω y →
            layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
        ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1))
                (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w) •
                euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                  fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((constrainedMinimizer
                    ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) +
                      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
                  diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                    L 1 Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1)
                    ((s.1, ν), s.2))
                  (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w, μ')) -
            ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((constrainedMinimizer
                ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) +
                  D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                L 1 Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1)
                ((s.1, ν), s.2)) (x, μ')‖ ≤
            (C₀ + C₁ * εJ + C₂ * Bφ) * (Zβ + Z) * layerScale L 1 Ω y ^ (1 - β) *
              (w.length : ℝ) ^ β * (layerScale L 1 Ω y ^ 2)⁻¹ *
              (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y
                (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                  else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                    (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  obtain ⟨r₀, hr₀, H4⟩ := exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le b
    τ htr hb (ι := ι) (κ := κ) hL ha proj hproj R hβ₀0 hβ₀1
  obtain ⟨C₀, C₁, C₂, Bs, εs, εJs, ϱs, νs, -, -, -, hBs, hεs, hεJs, H⟩ := H4 r₀ hr₀ le_rfl
  obtain ⟨N, W, ε, εJ, B₀, hνN, hε, hεε, hεJ, hεJε, hB₀, hB₀B, hW, hcur, hcurv, hJ, hφ₀, hP⟩ :=
    exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero b τ htr hb hL hμν ha proj
      hproj hεs hεJs hBs νs
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨_, towerSize_eq 1⟩
  exact ⟨r₀, C₀, C₁, C₂, hr₀, N, W, ε, εJ, B₀,
    ⟨hε, hεJ, hB₀, hW, hcur, hcurv, hJ, hφ₀, fun φm Bφ hBφ0 hBφ hφ hφr ↦
    ⟨hP φm Bφ hBφ0 hBφ hφ hφr, H (N + 1) 1 1 (fun _ ↦ univ) hgeom le_rfl hνN ϱs le_rfl
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W ε hε.le hεε hW εJ hεJ.le hεJε hcur
      _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl φm Bφ hBφ0 (hBφ.trans hB₀B) hφ hφr _ rfl⟩⟩⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mul_add_mul_add_mul_le_of_holder_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_add_mul_add_mul_le_of_holder_sub

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_sub_column_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_sub_column_bounds

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_grad_pullbackGauge_constrainedMinimizer_sub_current_witness
