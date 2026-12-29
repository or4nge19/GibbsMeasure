/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetValue
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetSource
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJet

/-!
# The columns of `H₁ = G₁ Q* (Q G₁ Q*)⁻¹`

T. Bałaban, CMP 99 (1985), 389. The print's `G₁` is the inverse of the pulled form with
`Δ - Δ^{(2)}` ((3.128), (3.135), p. 421-422) and `H₁ = G₁ Q* (Q G₁ Q*)⁻¹` ((3.129)). Through
`G₀ = T₁⁻¹`, `T₁ = Δ_a - Δ^{(2)}`, the columns of `H₁` are the density kernel of `T₁` plus the
correction `A u - G̃₁ 𝒲₁ u` on a solution of `u = s₁ + Θ₁ u`
(`exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette`,
`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection` at `H - Ξ`). This file bounds them.

* `exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le`: the value entry
  `‖(H₁ diag(m) e_c)(x, ν)‖ ≤ (C₀ + C₁ ε_J + C₂ B_φ) m_c^{-d} e^{-(μ/256) D(x, a_c)}` on the whole
  torus at CMP 109's average (0.4), at every rate `μ ≤ μ₀`, uniformly in `ε ≤ ε_*`, `ε_J ≤ ε_J*`
  and the real multipliers of class `B_φ ≤ B_*`.
* `submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_sub_eq`,
  `add_add_le_mul_mul_of_le_of_le`: the reading on the links and the constant.

Readings as in `MultiscalePulledMinimizerSecondJetValue`; the covariant differences of the columns
are `exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le`
(`MultiscalePulledMinimizerSecondJetColumnGradient`).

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

/-- **The constant of a column at `Δ_a - Δ^{(2)}`**: with `0 ≤ ε_J ≤ ε_J*`, `0 ≤ B_φ ≤ B_*` and
nonnegative `C₄`, `C₅`, `C_B`, `C_B′`, `m`, `e`, the density kernel at the constant `C` plus the two
terms of the correction on the source `(C_B ε_J + C_B′ B_φ) m ℓ⁻¹ e` is at most
`(C E + K C_B ε_J + K C_B′ B_φ) m e`, `K = C₃ + C₄ ε_J* + C₅ B_*`. -/
theorem add_add_le_mul_mul_of_le_of_le {C E m CB CB' εJ εJs Bφ Bs C₃ C₄ C₅ e : ℝ}
    (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hCB : 0 ≤ CB) (hCB' : 0 ≤ CB') (hεJ : 0 ≤ εJ)
    (hεJs : εJ ≤ εJs) (hBφ : 0 ≤ Bφ) (hBs : Bφ ≤ Bs) (hm : 0 ≤ m) (he : 0 ≤ e) :
    C * m * (E * e) + (C₃ * ((CB * εJ + CB' * Bφ) * m) * e +
      (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * m) * e) ≤
      (C * E + (C₃ + C₄ * εJs + C₅ * Bs) * CB * εJ + (C₃ + C₄ * εJs + C₅ * Bs) * CB' * Bφ) *
        m * e := by
  have hX : 0 ≤ (CB * εJ + CB' * Bφ) * m * e :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hCB hεJ) (mul_nonneg hCB' hBφ)) hm) he
  have h : (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * m * e) ≤
      (C₄ * εJs + C₅ * Bs) * ((CB * εJ + CB' * Bφ) * m * e) :=
    mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hεJs hC₄)
      (mul_le_mul_of_nonneg_left hBs hC₅)) hX
  calc C * m * (E * e) + (C₃ * ((CB * εJ + CB' * Bφ) * m) * e +
        (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * m) * e)
      = C * m * (E * e) + C₃ * ((CB * εJ + CB' * Bφ) * m * e) +
        (C₄ * εJ + C₅ * Bφ) * ((CB * εJ + CB' * Bφ) * m * e) := by ring
    _ ≤ C * m * (E * e) + C₃ * ((CB * εJ + CB' * Bφ) * m * e) +
        (C₄ * εJs + C₅ * Bs) * ((CB * εJ + CB' * Bφ) * m * e) := add_le_add le_rfl h
    _ = (C * E + (C₃ + C₄ * εJs + C₅ * Bs) * CB * εJ + (C₃ + C₄ * εJs + C₅ * Bs) * CB' * Bφ) *
        m * e := by ring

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

/-- **`G̃₁` and `H₁m` read on the links of the torus**: for the operator of the class of rows at
`Δ' - Ξ` on the bonds of the torus and `T₁ = Δ + D R Dᴴ + Qbᴴ Wb Qb - Ξ` on its links,
`((1 - H(T_c⁻¹) Qb) T_c⁻¹)` is `(1 - H(T₁⁻¹) Qb) T₁⁻¹` and `H(T_c⁻¹) diag(m)` is `H(T₁⁻¹) diag(m)`
(`submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq` at `Ξ = 0`). -/
theorem submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_sub_eq {n : ℕ}
    [NeZero n] {L k : ℕ} (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Qb : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) (m : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℝ)
    (Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    let T := torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ +
      Qbᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb - Ξ
    let Tc := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a +
      (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
    ((1 - constrainedMinimizer Tc⁻¹
          (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * Tc⁻¹).submatrix
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
      (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ ∧
    (constrainedMinimizer Tc⁻¹
        (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        diagonal (fun c ↦ ((m c : ℝ) : ℂ))).submatrix
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) id =
      constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)) := by
  intro T Tc
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))
  have hTc : Tc = T.submatrix e e := by
    have h0 := multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) Q' Qb a
      (torusHessianMatrix b τᵣ W)
    ext i j
    have h := congrFun (congrFun h0 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.submatrix_apply] at h
    simp only [Tc, T, e, hessianCurlDefect, Equiv.subtypeUnivEquiv_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.submatrix_apply]
    linear_combination h
  have hinv : Tc⁻¹ = T⁻¹.submatrix e e := by
    rw [hTc]
    exact inv_submatrix_equiv T e e
  have hQ : Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      Qb.submatrix id e := rfl
  refine ⟨?_, ?_⟩
  · rw [hinv, hQ, Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv T⁻¹ Qb e]
    ext i j
    rfl
  · rw [hinv, hQ, Matrix.constrainedMinimizer_submatrix_equiv_left T⁻¹ Qb e]
    ext i j
    rfl

open scoped Matrix.Norms.L2Operator in
/-- **The columns of `H₁` on the whole torus at CMP 109's average (0.4), at every small rate,
uniformly in the multiplier**: for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are `C₀, C₁, C₂ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound
before the volume, the depth, the geometry, the separation, the background and the multiplier,
such that at every
background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, current at most `ε_J ℓ⁻³`, `ε_J ≤ ε_J*`, every
real multiplier of class `B_φ ≤ B_*` with second-jet matrix `Ξ`, and `G₁⁻¹ = (1 - P D*)ᴴ (H - Ξ)
(1 - P D*) + D R D* + Qb* Wb Qb`:
`‖(H(G₁, Qb) diag(m) e_c)(x, ν)‖ ≤ (C₀ + C₁ ε_J + C₂ B_φ) m_c^{-d} e^{-(μ/256) D(x, a_c)}`. Proof:
`exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette` and
`norm_euclideanField_mul_mulVec_le_add_of_wardCorrection` at `H - Ξ`, the density kernel by
`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le`, the source by
`exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le`, the correction by
`exists_norm_wardCorrection_hessianCurlDefect_sub_le`. -/
theorem exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le [Nonempty ι]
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
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
            (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
          (C₀ + C₁ * εJ + C₂ * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_pullbackGauge_constrainedMinimizer_sub_eq_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun Bs₀ h ↦ h.elim fun ν₀ hD2 ↦ ?_
  refine (exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun lam₁ h ↦ h.elim fun C hH₁ ↦ ?_
  refine hH₁.2.2.elim fun Bs₁ h ↦ h.elim fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le b τ htr hb
    (ι := ι) hL ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_wardCorrection_hessianCurlDefect_sub_le b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₄ h₄ ↦ ?_
  obtain ⟨_KQ, _CΞ, -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₇, ϱ₇, ν₇, hα₇, H7q⟩ := H7 1 one_pos
  have hlam₁ := hH₁.1
  have hC := hH₁.2.1
  refine ⟨min (min μ₂ μ₄) (256 * lam₁), lt_min (lt_min h₂.1 h₄.1) (mul_pos (by norm_num) hlam₁),
    fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun CB h ↦ h.elim fun CB' h ↦ h.elim fun Bs₂ h ↦ h.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦
      h.elim fun νs₂ H₂ ↦ ?_
  refine (h₄.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun C₅ h ↦ h.elim fun Bs₄ h ↦ h.elim fun εs₄ h ↦
      h.elim fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦ h.elim fun νs₄ H₄ ↦ ?_
  have hμl : μ / 8 / 32 ≤ lam₁ := by linarith only [hμ₀.trans (min_le_right _ _)]
  have hμ8 : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hCB := H₂.1
  have hCB' := H₂.2.1
  have hC₃ := H₄.1
  have hC₄ := H₄.2.1
  have hC₅ := H₄.2.2.1
  have hεJs₄ := H₄.2.2.2.2.2.1
  have hBs : 0 < min (min Bs₀ Bs₁) (min Bs₂ Bs₄) :=
    lt_min (lt_min hD2.2.1 H₁.1) (lt_min H₂.2.2.1 H₄.2.2.2.1)
  have hK : 0 ≤ C₃ + C₄ * εJs₄ + C₅ * min (min Bs₀ Bs₁) (min Bs₂ Bs₄) :=
    add_nonneg (add_nonneg hC₃ (mul_nonneg hC₄ hεJs₄.le)) (mul_nonneg hC₅ hBs.le)
  refine ⟨C * Real.exp (μ / 8 / 32 * Fintype.card ι),
    (C₃ + C₄ * εJs₄ + C₅ * min (min Bs₀ Bs₁) (min Bs₂ Bs₄)) * CB,
    (C₃ + C₄ * εJs₄ + C₅ * min (min Bs₀ Bs₁) (min Bs₂ Bs₄)) * CB',
    min (min Bs₀ Bs₁) (min Bs₂ Bs₄), min (min (min ε₁ εs₁) (min εs₂ εs₄)) α₇, εJs₄,
    max (max (max ϱ₀ ϱs₁) (max ϱs₂ ϱs₄)) ϱ₇, max (max (max ν₀ νs₁) (max νs₂ νs₄)) ν₇,
    mul_nonneg hC (Real.exp_pos _).le, mul_nonneg hK hCB, mul_nonneg hK hCB', hBs,
    lt_min (lt_min (lt_min hD2.1 H₁.2.1) (lt_min H₂.2.2.2.1 H₄.2.2.2.2.1)) hα₇, hεJs₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ P hP φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ c x ν ↦ ?_⟩
  have hBφs' := hBφs
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hBφs
  obtain ⟨⟨⟨hϱ₀, hϱ₁⟩, hϱ₂, hϱ₄⟩, hϱ₇⟩ := hϱ
  obtain ⟨⟨⟨hN₀, hN₁⟩, hN₂, hN₄⟩, hN₇⟩ := hN
  obtain ⟨⟨⟨hε₁, hεs₁⟩, hεs₂, hεs₄⟩, hα⟩ := hεs
  obtain ⟨⟨hB₀, hB₁⟩, hB₂, hB₄⟩ := hBφs
  have hD2' := hD2.2.2 N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₁ (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    Dm hDm Rℓ hRℓ P hP φm Bφ hBφ0 hB₀ hφ hφr Ξ hΞ _ rfl
  refine hD2'.2.2.1.elim fun N₁ hNe ↦ ?_
  have hid := hD2'.2.2.2 N₁ hNe
  have hcol := H₂.2.2.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hεs₂ hW εJ hεJ hJ Qb hQb φm Bφ
    hBφ0 hB₂ hφ hφr Ξ hΞ c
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
  refine (norm_euclideanField_mul_mulVec_le_add_of_wardCorrection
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
        (c.1.1.1.1 : ℕ)) _ hRp.isSelfAdjoint hRp.isIdempotentElem
    isHermitian_multiscaleOperator ((isHermitian_torusHessianMatrix b τᵣ W).sub hΞH) rfl rfl rfl
    hB6.1 hB6.2 hNe hid (Pi.single c 1)
    (fun x' ↦ C * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      (Real.exp (μ / 8 / 32 * Fintype.card ι) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))))))
    (fun x' ↦ C₃ * ((CB * εJ + CB' * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) +
      (C₄ * εJ + C₅ * Bφ) *
        ((CB * εJ + CB' * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))))
    (fun x' ν' ↦ ((H1 x' ν').trans_eq (by rw [hs1, mul_one])).trans
      (mul_le_mul_of_nonneg_left (exp_neg_mul_layerDist_layerCorner_le hgeom hμ8 hμl x' _)
        (mul_nonneg hC hm)))
    (fun u hu x' ν' ↦ (H4 u _ _ hu hcol x' ν').elim fun h1 h2 ↦ add_le_add h1 h2) x ν).trans ?_
  exact add_add_le_mul_mul_of_le_of_le hC₄ hC₅ hCB hCB' hεJ hεJs hBφ0 hBφs' hm (Real.exp_pos _).le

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

/-- **The hypotheses of `exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le`
hold together at a curved background with a nonvanishing real multiplier, and its conclusion holds
there**, at `2 × 2` complex matrices, depth `K = k = 1`, the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`, the rate `μ = μ₀`,
the bound of the current read off the background, `ε_J = ∑_l ‖J(l)‖ ℓ(l)³`.

Exercises: (i) premise satisfiability, jointly (through it, of the reduction
`exists_norm_conjTranspose_constrainedMinimizer_sub_le_of_plaquette`, whose regime is compiled in
the theorem); (iii) the curvature, a coarse bond and the nonvanishing multiplier are stated in the
same example. Not (ii). NOT shown: `ε_J > 0`, `Ξ ≠ 0`, a lower bound of `𝒲₁ᴴ H₁m e_c`. -/
theorem norm_gaugeDefect_sub_conjTranspose_hessianCurlDefect_sub_curved_witness [Nonempty κ]
    {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r₀ CB CB' Bs : ℝ, 0 < r₀ ∧ 0 ≤ CB ∧ 0 ≤ CB' ∧ 0 < Bs ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ) (εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧ 0 ≤ εJ ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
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
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (z : ι → ZMod (towerSize L (N + 1) 1)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
          ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ
            fun y ↦ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
                ((constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                    (cellKernelMatrix L 1 Ω (fun c z ↦
                      gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
                    (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                  (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
                  diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                    L 1 Ω × κ ↦ (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                  Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          (CB * εJ + CB' * Bs) * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L 1 Ω z ^ (-1 : ℤ) *
            Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z
              (if layer 1 Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨r₀, hr₀, H₀⟩ :=
    exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨CB, CB', Bs, εs, ϱs, νs, hCB, hCB', hBs, hεs, H⟩ := H₀ r₀ hr₀ le_rfl
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, hne, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  have hL1 : 1 ≤ L := by omega
  have hJ0 : ∀ l ∈ (univ : Finset (LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι)),
      0 ≤ ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l‖ *
        layerScale L 1 Ω l.site ^ 3 := fun l _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (layerScale_pos (k := 1) (Ω := Ω) hL1 _).le 3)
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l‖ ≤
        (∑ l' : LatticeLink (ι → ZMod (towerSize L (νs + 1) 1)) ι,
          ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) proj 1 W l'‖ *
            layerScale L 1 Ω l'.site ^ 3) / layerScale L 1 Ω l.site ^ 3 := fun l ↦ by
    rw [le_div_iff₀ (pow_pos (layerScale_pos (k := 1) (Ω := Ω) hL1 _) 3)]
    exact single_le_sum hJ0 (mem_univ l)
  refine ⟨r₀, CB, CB', Bs, hr₀, hCB, hCB', hBs, νs, Ω, W, φm, _, hcurv, hne, hφ0, hφr,
    sum_nonneg hJ0, hJ, ?_⟩
  intro Qb Ξ c₁ z
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    _ (sum_nonneg hJ0) hJ Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl c₁ z

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.add_add_le_mul_mul_of_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_add_le_mul_mul_of_le_of_le

/-- info:
'LatticeGauge.Multiscale.submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_sub_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_sub_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le

/-- info:
'LatticeGauge.Multiscale.norm_gaugeDefect_sub_conjTranspose_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_gaugeDefect_sub_conjTranspose_hessianCurlDefect_sub_curved_witness
