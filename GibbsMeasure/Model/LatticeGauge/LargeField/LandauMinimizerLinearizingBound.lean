/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerCovariantLaplacian

/-!
# `D*D H D(A′)` and `Δ_{U₀} H D(A′)` at the chart of the lift

T. Bałaban, CMP 102 (1985), 277, p. 299: the bound before (140) at `B = D(A′₁)`,
`|D*D H D(A′₁)|_{(-3)} ≤ O(1) |D(A′₁)| ≤ O(1) 4 C₂ |A′₁|²_{(-1)}` by (55), p. 286, and the same for
`Δ_{U₀} H`, at the lift `H` of `H_π` of the chart of
`exists_linearizingMap_retainedLift_spec_of_plaquette`, with the readings of
`LandauMinimizerLaplacian` (first domain `Ω₀ = T_η`).

## Main results

* `repr_toFun_retainedLift_eq_mulVec_extend`: the coordinates of the lift are the print's `H` on
  the extension by zero of the coordinates of the datum.
* `exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le`,
  `exists_norm_covariantLaplacian_retainedLift_le`: `|D*D H w|_{(-3)}`, `|Δ_{U₀} H w|_{(-3)}` at
  most `K ‖w‖` at the lift.
* `exists_norm_conjTranspose_mul_covariantCurlMatrix_linearizingMap_le_sq`,
  `exists_norm_covariantLaplacian_linearizingMap_le_sq`: the same at `w = D(A′)`, `≤ K ‖A′‖²`.
* `covariantLaplacian_linearizingMap_le_sq_curved_witness`: their joint witness at a curved
  background.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

section Lift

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

omit [PartialOrder A] [StarOrderedRing A] in
/-- **The coordinates of the lift of `H(G, Qb)` are the print's `H` on the extension by zero**: for
every matrix `G` on the bonds and `H₀ = H(G, Qb)` on the columns of the retained rows times
`diag(L^{d (K - j)})`, the coordinates of `retainedLift S b R H₀ w` are
`G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹` (`m = L^j`) applied to the extension by zero, along the retained level
bonds, of the coordinates of `w`. -/
theorem repr_toFun_retainedLift_eq_mulVec_extend [Nonempty ι] [FiniteDimensional ℂ A]
    {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Qb Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQb : Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (hQp : Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (G : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    {H₀ : Matrix (levelCoordIndex ι κ L N K)
      ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ}
    (hH₀ : H₀ = (constrainedMinimizer G Qb).submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))))
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
      (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩) r.2) =
    (constrainedMinimizer G Qp *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ
      Function.extend (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun q ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) 0 := by
  have hinj : Function.Injective fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2) := by
    intro q q' hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    exact Prod.ext (retainedLevelBond_injective hΩ h1) h2
  have key : ∀ n : ℕ, (L : ℂ) ^ (Fintype.card ι * n) =
      (((L : ℝ) ^ n : ℝ) : ℂ) * ((((L : ℝ) ^ n) ^ (Fintype.card ι - 1) : ℝ) : ℂ) := fun n ↦ by
    push_cast
    rw [mul_pow_sub_one Fintype.card_ne_zero]
    ring
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
      (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩) r.2) =
      ((constrainedMinimizer G Qb).submatrix id
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ
        fun q ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2 := by
    subst hH₀
    funext r
    rw [retainedLift_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rfl
  rw [hv, Matrix.submatrix_mul_diagonal_mulVec_eq_mulVec_extend _ hinj,
    constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds b le_rfl W hQb hQp,
    ← mulVec_mulVec]
  congr 1
  funext r
  simp only [mulVec_diagonal]
  by_cases hr : ∃ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2) = r
  · obtain ⟨q, rfl⟩ := hr
    exact (hinj.extend_apply _ _ q).trans (((congrArg
      (· * b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) (key (K - (q.1.1 : ℕ)))).trans
        (mul_assoc _ _ _)).trans (congrArg (fun z : ℂ ↦ _ * (_ * z))
          (hinj.extend_apply (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) 0 q).symm))
  · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr, Pi.zero_apply,
      mul_zero, mul_zero]

omit [DecidableEq κ] [PartialOrder A] [StarOrderedRing A] in
/-- The colour vectors of the extension by zero, along the retained level bonds, of the
coordinates of a datum `w` have norm at most `C ‖w‖` when the coordinates of `b` have norm at most
`C` times the norm. -/
theorem sqrt_sum_norm_sq_extend_repr_le [FiniteDimensional ℂ A] {L N K Mc : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) {C : ℝ} (hC : 0 ≤ C)
    (hrepr : ∀ y : A, √(∑ i, ‖b.ofSelfAdjoint.repr y i‖ ^ 2) ≤ C * ‖y‖)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω) :
    √(∑ i, ‖Function.extend (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
              (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
            (fun q ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) 0 (u, i)‖ ^ 2) ≤
      C * ‖w‖ := by
  have hinj : Function.Injective fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2) := by
    intro q q' hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    exact Prod.ext (retainedLevelBond_injective hΩ h1) h2
  by_cases hc : ∃ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      retainedLevelBond hΩ s.1 s.2 = u
  · obtain ⟨s, rfl⟩ := hc
    have hx : ∀ i, Function.extend (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
                (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
              (fun q ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) 0
        (retainedLevelBond hΩ s.1 s.2, i) = b.ofSelfAdjoint.repr (w s.1 s.2) i :=
      fun i ↦ hinj.extend_apply _ _ (s, i)
    have h1 := congrArg Real.sqrt (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hx i))
    refine h1.trans_le ((hrepr _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (w s.1) s.2).trans (norm_le_pi_norm w s.1)) hC))
  · have hx : ∀ i, Function.extend (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
                (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
              (fun q ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) 0 (u, i) = 0 :=
      fun i ↦ Function.extend_apply' _ _ _ (by
        rintro ⟨q, hq⟩
        exact hc ⟨q.1, congrArg Prod.fst hq⟩)
    have h1 := congrArg Real.sqrt (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hx i))
    refine h1.trans_le ?_
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    exact mul_nonneg hC (norm_nonneg _)

/-- **The bound before (140) at the lift of `H_π`**: with the constants chosen before the volume,
on every domain sequence at every background with plaquettes within `ε ℓ(p)⁻²` of `1` and current
at most `ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`, the lift `H` of `H_π` has
`ℓ(x)³ ‖(D*D v(H w))(x, ν)‖ ≤ K ‖w‖`, `D*D = ½ Cᴴ C`, for every datum `w` on the retained rows.
Proof: `repr_toFun_retainedLift_eq_mulVec_extend`, `sqrt_sum_norm_sq_extend_repr_le` and
`exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup` at `k = K`. -/
theorem exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
      H₀ = (constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        layerScale L K Ω x ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
          (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩)
              r.2)) (x, ν)‖ ≤ Kc * ‖w‖ := by
  have key : ∀ t K X : ℝ, t ≠ 0 → t * (K * t⁻¹ * X) = K * X := fun t K X ht ↦
    (congrArg (t * ·) (by ring : K * t⁻¹ * X = t⁻¹ * (K * X))).trans (mul_inv_cancel_left₀ ht _)
  obtain ⟨K₃, hK₃, ε₃, ϱ₃, ν₃, hε₃, H₃⟩ :=
    exists_norm_conjTranspose_mul_covariantCurlMatrix_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  refine ⟨K₃ * Cb, mul_nonneg hK₃ hCb, ε₃, ϱ₃, ν₃, hε₃, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW
    εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S w x ν ↦ ?_⟩
  rw [repr_toFun_retainedLift_eq_mulVec_extend b hΩ W hQb rfl _ hH₀ S w]
  have h := H₃ N K K Ω hΩ.isMultiscaleGeometry le_rfl hN ϱ hϱ hΩ.separated_of_one_le W ε hε0 hεs
    hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl _ (Cb * ‖w‖)
    (mul_nonneg hCb (norm_nonneg _)) (fun u ↦ sqrt_sum_norm_sq_extend_repr_le b hΩ hCb hrepr w u)
    x ν
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hℓ.le 3)).trans_eq
    ((key _ _ _ (pow_ne_zero 3 hℓ.ne')).trans (mul_assoc _ _ _).symm)

/-- **`|Δ_{U₀} H w|_{(-3)} ≤ K ‖w‖` at the lift of `H_π`**: in the setting of
`exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le`,
`ℓ(x)³ ‖(Δ_{U₀} v(H w)_ν)(x)‖ ≤ K ‖w‖`, `Δ_{U₀} = Dᴴ D` on each component. Proof:
`repr_toFun_retainedLift_eq_mulVec_extend`, `sqrt_sum_norm_sq_extend_repr_le` and
`exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup` at `k = K`. -/
theorem exists_norm_covariantLaplacian_retainedLift_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
      H₀ = (constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        layerScale L K Ω x ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
          torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨s.1, ν⟩) s.2) x‖ ≤
          Kc * ‖w‖ := by
  have key : ∀ t K X : ℝ, t ≠ 0 → t * (K * t⁻¹ * X) = K * X := fun t K X ht ↦
    (congrArg (t * ·) (by ring : K * t⁻¹ * X = t⁻¹ * (K * X))).trans (mul_inv_cancel_left₀ ht _)
  obtain ⟨K₉, hK₉, ε₉, ϱ₉, ν₉, hε₉, H₉⟩ :=
    exists_norm_covariantLaplacian_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  refine ⟨K₉ * Cb, mul_nonneg hK₉ hCb, ε₉, ϱ₉, ν₉, hε₉, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW
    εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S w x ν ↦ ?_⟩
  have hlift := repr_toFun_retainedLift_eq_mulVec_extend b hΩ W hQb rfl _ hH₀ S w
  have hfun : (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ b.ofSelfAdjoint.repr
      (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨s.1, ν⟩) s.2) =
      fun s ↦ _ := funext fun s ↦ congrFun hlift ((s.1, ν), s.2)
  rw [hfun]
  have h := H₉ N K K Ω hΩ.isMultiscaleGeometry le_rfl hN ϱ hϱ hΩ.separated_of_one_le W ε hε0 hεs
    hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl _ (Cb * ‖w‖)
    (mul_nonneg hCb (norm_nonneg _)) (fun u ↦ sqrt_sum_norm_sq_extend_repr_le b hΩ hCb hrepr w u)
    x ν
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hℓ.le 3)).trans_eq
    ((key _ _ _ (pow_ne_zero 3 hℓ.ne')).trans (mul_assoc _ _ _).symm)

/-- **The display after (139) at the chart of the lift**: with the constants chosen before the
volume, on every domain sequence at every background with plaquettes within `ε ℓ(p)⁻²` of `1` and
current at most `ε_J ℓ⁻³`, the lift `H` of `H_π` and the linearising map `D` of the chart have
`ℓ(x)³ ‖(D*D v(H D(A′)))(x, ν)‖ ≤ K ‖A′‖²` for `‖A′‖ < r`, `D*D = ½ Cᴴ C`:
`|D*D H D(A′)|_{(-3)} ≤ O(1) |D(A′)| ≤ O(1) 4 C₂ |A′|²_{(-1)}`. Proof:
`exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le` at `w = D(A′)` and (55) of
the chart (`exists_linearizingMap_retainedLift_spec_of_plaquette`). -/
theorem exists_norm_conjTranspose_mul_covariantCurlMatrix_linearizingMap_le_sq [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₈ r₃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₈ ∧ 0 < r₃ ∧ 0 < εs ∧ 0 < εJs ∧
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
      H₀ = (constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
        (∀ l, S.weight l = layerScale L K Ω l.site) → (∀ p, S.derWeight p = 0) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃, ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω x ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
          (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')) ⟨r.1.1, r.1.2⟩)
              r.2)) (x, ν)‖ ≤ K₈ * ‖A'‖ ^ 2 := by
  obtain ⟨K₁, hK₁, ε₁, ϱ₁, ν₁, hε₁, H₁⟩ :=
    exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨μ, B₀, B₁, η₀, η₁, C₂, C, r₃, εs, εJs, ϱs, νs, -, -, -, -, -, hC₂, -, hr₃, hεs, hεJs,
    H₂⟩ := exists_linearizingMap_retainedLift_spec_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  refine ⟨K₁ * (4 * C₂), r₃, min ε₁ εs, min ε₁ εJs, max ϱ₁ ϱs, max ν₁ νs,
    mul_nonneg hK₁ (mul_nonneg (by norm_num) hC₂), hr₃, lt_min hε₁ hεs, lt_min hε₁ hεJs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs' hW εJ hεJ0 hεJs' hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS1 hS2 A' hA' x ν ↦ ?_⟩
  have hspec := H₂ N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_right _ _)) hW εJ hεJ0 (hεJs'.trans (min_le_right _ _)) hJ Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS1 hS2
  have h55 := (hspec.2.2.2.2.2.1 A' hA').2.1
  refine (H₁ N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_left _ _)) hW εJ hεJ0 ((hεJs'.trans (min_le_left _ _))) hJ Qb hQb Wb
    hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S _ x ν).trans ?_
  exact (mul_le_mul_of_nonneg_left h55 hK₁).trans_eq (by ring)

/-- **`|Δ_{U₀} H D(A′)|_{(-3)} ≤ K ‖A′‖²` at the chart of the lift**: in the setting of
`exists_norm_conjTranspose_mul_covariantCurlMatrix_linearizingMap_le_sq`,
`ℓ(x)³ ‖(Δ_{U₀} v(H D(A′))_ν)(x)‖ ≤ K ‖A′‖²` for `‖A′‖ < r`. Proof:
`exists_norm_covariantLaplacian_retainedLift_le` at `w = D(A′)` and (55) of the chart. -/
theorem exists_norm_covariantLaplacian_linearizingMap_le_sq [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₈ r₃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₈ ∧ 0 < r₃ ∧ 0 < εs ∧ 0 < εJs ∧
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
      H₀ = (constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
        (∀ l, S.weight l = layerScale L K Ω l.site) → (∀ p, S.derWeight p = 0) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃, ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω x ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A')) ⟨s.1, ν⟩)
                s.2) x‖ ≤ K₈ * ‖A'‖ ^ 2 := by
  obtain ⟨K₁, hK₁, ε₁, ϱ₁, ν₁, hε₁, H₁⟩ :=
    exists_norm_covariantLaplacian_retainedLift_le b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨μ, B₀, B₁, η₀, η₁, C₂, C, r₃, εs, εJs, ϱs, νs, -, -, -, -, -, hC₂, -, hr₃, hεs, hεJs,
    H₂⟩ := exists_linearizingMap_retainedLift_spec_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  refine ⟨K₁ * (4 * C₂), r₃, min ε₁ εs, min ε₁ εJs, max ϱ₁ ϱs, max ν₁ νs,
    mul_nonneg hK₁ (mul_nonneg (by norm_num) hC₂), hr₃, lt_min hε₁ hεs, lt_min hε₁ hεJs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs' hW εJ hεJ0 hεJs' hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS1 hS2 A' hA' x ν ↦ ?_⟩
  have hspec := H₂ N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_right _ _)) hW εJ hεJ0 (hεJs'.trans (min_le_right _ _)) hJ Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS1 hS2
  have h55 := (hspec.2.2.2.2.2.1 A' hA').2.1
  refine (H₁ N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_left _ _)) hW εJ hεJ0 ((hεJs'.trans (min_le_left _ _))) hJ Qb hQb Wb
    hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S _ x ν).trans ?_
  exact (mul_le_mul_of_nonneg_left h55 hK₁).trans_eq (by ring)

end Lift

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
/-- The hypotheses of `exists_norm_conjTranspose_mul_covariantCurlMatrix_linearizingMap_le_sq` and
`exists_norm_covariantLaplacian_linearizingMap_le_sq` hold together at the curved background of
`exists_curved_plaquette_current_const_univ` (`2 × 2` matrices, depth `1`, every domain the torus, a
domain sequence) with a scaled space of link weights `ℓ` and no derivative part, and both
conclusions hold there on the ball of radius `r`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorems; (iii) the curvature and `ε > 0` are stated in the same example. Not (ii). NOT
shown: `ε_J > 0`, a retained row, `D(A′) ≠ 0`, a nonzero left-hand side. -/
theorem covariantLaplacian_linearizingMap_le_sq_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₈ K₉ r : ℝ, 0 ≤ K₈ ∧ 0 ≤ K₉ ∧ 0 < r ∧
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
      (∃ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι) (Matrix (Fin 2) (Fin 2) ℂ),
        (∀ l, S.weight l = layerScale L 1 Ω l.site) ∧ ∀ p, S.derWeight p = 0) ∧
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
          (LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι) (Matrix (Fin 2) (Fin 2) ℂ),
        (∀ l, S.weight l = layerScale L 1 Ω l.site) → (∀ p, S.derWeight p = 0) →
        let Φ : ScaledSup S → (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j →
            Matrix (Fin 2) (Fin 2) ℂ := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L (N + 1) 1 Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r, ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
          layerScale L 1 Ω x ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
          (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ (Dl A'))
              ⟨r.1.1, r.1.2⟩)
              r.2)) (x, ν)‖ ≤ K₈ * ‖A'‖ ^ 2 ∧
          layerScale L 1 Ω x ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ (Dl A'))
                ⟨s.1, ν⟩) s.2) x‖ ≤ K₉ * ‖A'‖ ^ 2 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  obtain ⟨K₈, r₈, ε₈, εJ₈, ϱ₈, ν₈, hK₈, hr₈, hε₈, hεJ₈, H₈⟩ :=
    exists_norm_conjTranspose_mul_covariantCurlMatrix_linearizingMap_le_sq b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨K₉, r₉, ε₉, εJ₉, ϱ₉, ν₉, hK₉, hr₉, hε₉, hεJ₉, H₉⟩ :=
    exists_norm_covariantLaplacian_linearizingMap_le_sq b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L (max ν₈ ν₉ + 1) 1) (L := L) hμν
      (lt_min (lt_min hε₈ hεJ₈) (lt_min hε₉ hεJ₉)) proj
  refine ⟨K₈, K₉, min r₈ r₉, hK₈, hK₉, lt_min hr₈ hr₉, max ν₈ ν₉, max ϱ₈ ϱ₉, W, ε, εJ, hcurv, hε,
    hJ0, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hW, hJ,
    ⟨⟨fun l ↦ layerScale L 1 (fun _ ↦ univ) l.site, fun l ↦ layerScale_pos hL0 _, fun _ ↦ 0,
      fun _ ↦ le_rfl, 0⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun hΩ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hSw hSd A' hA' x ν ↦ ⟨?_, ?_⟩⟩
  · exact H₈ (max ν₈ ν₉ + 1) 1 1 ((le_max_left _ _).trans (Nat.le_succ _)) (max ϱ₈ ϱ₉) _ hΩ
      (le_max_left _ _) W ε hε.le (hεm.trans ((min_le_left _ _).trans (min_le_left _ _))) hW εJ
      hJ0 (hJm.trans ((min_le_left _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ H₀ hH₀ S hSw hSd A' (Metric.ball_subset_ball (min_le_left _ _) hA') x ν
  · exact H₉ (max ν₈ ν₉ + 1) 1 1 ((le_max_right _ _).trans (Nat.le_succ _)) (max ϱ₈ ϱ₉) _ hΩ
      (le_max_right _ _) W ε hε.le (hεm.trans ((min_le_right _ _).trans (min_le_left _ _))) hW εJ
      hJ0 (hJm.trans ((min_le_right _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ H₀ hH₀ S hSw hSd A' (Metric.ball_subset_ball (min_le_right _ _) hA') x ν

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.repr_toFun_retainedLift_eq_mulVec_extend'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.repr_toFun_retainedLift_eq_mulVec_extend

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_sq_extend_repr_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_sq_extend_repr_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_conjTranspose_mul_covariantCurlMatrix_retainedLift_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_retainedLift_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantLaplacian_retainedLift_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_conjTranspose_mul_covariantCurlMatrix_linearizingMap_le_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_conjTranspose_mul_covariantCurlMatrix_linearizingMap_le_sq

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_linearizingMap_le_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantLaplacian_linearizingMap_le_sq

/-- info:
'LatticeGauge.Multiscale.covariantLaplacian_linearizingMap_le_sq_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.covariantLaplacian_linearizingMap_le_sq_curved_witness
