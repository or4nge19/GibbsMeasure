/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreLaplacian
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumn
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseKernel

/-!
# The bounded local part of the second-order operators on the linearising operator `H`

T. Bałaban, CMP 102 (1985), 277, Section E, (137)–(140), pp. 298–299: the operator
`H = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹` of the change of variables (47), `G⁻¹ = Δ_π + D R D* + Q* a Q`
(T. Bałaban, CMP 99 (1985), 389, (3.122)–(3.126), p. 420), has `D*D H` and `Δ_{U₀} H` bounded in
the norm `|·|_{(-3)}`. The argument splits `Δ = D*D + Δ'` with the local operator `Δ'` bounded by
`O(ε₁)` (after (139)). This file proves the parts that read only the columns of `H`.

Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`); the first domain is the torus, `Ω₀ = T_η` (allowed by
CMP 102, (1), p. 277): every link and plaquette, no Dirichlet boundary (CMP 99, p. 417), so a
proper `Ω₀ ⊊ T_η` is not covered (the operators are those of the torus whatever `Ω 0` is); the
plaquette bound stands in the place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`;
`η = 1`; `Δ' = Δ - ½ Cᴴ C` (`hessianCurlDefect`). The colour data (the algebra, `b`, `τ`,
`proj`, `a`) are fixed before the constants, as `G ⊂ U(N)` with `tr t_a t_b = δ_ab` is fixed
(CMP 99, p. 389).

* `norm_euclideanField_mulVec_le_of_single`: the colour columns of one coarse bond bound a matrix
  on the vectors living on that bond (`√|κ|` times the column bound).
* `constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds`: the print's `H` on all
  the bonds is `H_π = H(G, Qb)` at the rescaled datum, `H B = H_π diag(m) (m^{d-1} B)`.
* `exists_norm_hessianCurlDefect_pullbackGauge_normalized_le` (print-uniform): for `B` living on
  one coarse bond `u`, `‖(Δ' H B)(x, μ)‖ ≤ (C₀ + C₁ ε_J) ε ℓ(x)⁻² m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖`.
* `exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup` (print-uniform):
  `|Δ' H B|_{(-3)} ≤ (C₀ + C₁ ε_J) ε |B|`, the bound stated after (139).
* `hessianCurlDefect_pullbackGauge_normalized_of_sup_curved_witness`: the hypotheses of the
  print-uniform form hold together at a curved background with the current bound, and its
  conclusion holds there.

Downstream: (137), the second bound of (139) and the bound of `D*D H B` are proved in
`LandauMinimizerHessianBound`; the value half of (46) and `Δ_{U₀} H B` after (140) in
`LandauMinimizerCovariantLaplacian`; both at `B = D(A′)` in `LandauMinimizerLinearizingBound`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section ColumnSum

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The colour columns of one coarse bond bound a matrix on the vectors living on that bond**:
if `0 ≤ K` and the colour vector at `z` of every column `M e_{(u, i)}` has norm at most `K`, then
`‖(M g)(z)‖ ≤ √|κ| K ‖g‖` for every `g` living on `u`. Proof: `g = ∑_i g(u, i) e_{(u, i)}`
(`euclideanField_sum`, `mulVec_smul`) and the Cauchy–Schwarz inequality
`∑_i |g(u, i)| ≤ √|κ| (∑_i |g(u, i)|²)^{1/2}` (`Real.sum_mul_le_sqrt_mul_sqrt`). -/
theorem norm_euclideanField_mulVec_le_of_single {X R : Type*} [Fintype R] [DecidableEq R]
    (M : Matrix (X × κ) (R × κ) ℂ) (z : X) (u : R) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i, ‖euclideanField (M *ᵥ Pi.single (u, i) 1) z‖ ≤ K) (g : R × κ → ℂ)
    (hg : ∀ r, g r ≠ 0 → r.1 = u) :
    ‖euclideanField (M *ᵥ g) z‖ ≤ √(Fintype.card κ) * K * √(∑ r, ‖g r‖ ^ 2) := by
  have hg' : ∀ r' : R, r' ≠ u → ∀ i, g (r', i) = 0 := fun r' hr i ↦ by
    by_contra h
    exact hr (hg (r', i) h)
  have hdec : g = ∑ i, g (u, i) • (Pi.single (u, i) 1 : R × κ → ℂ) := by
    funext r
    obtain ⟨r₁, r₂⟩ := r
    by_cases hr : r₁ = u
    · subst hr
      simp [Finset.sum_apply, Pi.single_apply]
    · simp [Finset.sum_apply, hr, hg' r₁ hr r₂]
  have hM : euclideanField (M *ᵥ g) z =
      ∑ i, g (u, i) • euclideanField (M *ᵥ Pi.single (u, i) 1) z := by
    conv_lhs => rw [hdec]
    rw [mulVec_sum, euclideanField_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_smul]
    ext j
    simp [euclideanField]
  have hcs : ∑ i, ‖g (u, i)‖ ≤ √(Fintype.card κ) * √(∑ i, ‖g (u, i)‖ ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : κ ↦ (1 : ℝ)) (fun i ↦ ‖g (u, i)‖)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    exact h
  have h2 : ∑ r, ‖g r‖ ^ 2 = ∑ i, ‖g (u, i)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun r' _ hr ↦ by simp [hg' r' hr])
      (fun h ↦ absurd (mem_univ u) h)]
  rw [hM]
  calc ‖∑ i, g (u, i) • euclideanField (M *ᵥ Pi.single (u, i) 1) z‖
      ≤ ∑ i, ‖g (u, i)‖ * K := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hK i) (norm_nonneg _))
    _ = (∑ i, ‖g (u, i)‖) * K := (Finset.sum_mul _ _ _).symm
    _ ≤ (√(Fintype.card κ) * √(∑ i, ‖g (u, i)‖ ^ 2)) * K := mul_le_mul_of_nonneg_right hcs hK0
    _ = √(Fintype.card κ) * K * √(∑ r, ‖g r‖ ^ 2) := by
      rw [h2]
      ring

end ColumnSum

section PrintObjects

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

omit [PartialOrder A] [StarOrderedRing A] in
/-- **The print's `H` of (47), on all the bonds, is `H_π` at the rescaled datum** (T. Bałaban,
CMP 102 (1985), 277, (137), p. 298: `H = G Q* (Q G Q*)⁻¹ (L^j η)⁻¹`, at `η = 1`, with the print's
averages `Qp = Q_j(U)` of `eq_diagonal_mul_of_towerBlockSumAverage_normalized`; a diagonal scalar
product on the coarse bonds cancels in `G Q* (Q G Q*)⁻¹`): for every matrix `G` on the bonds of
the torus and every datum `B`, `G Qpᴴ (Qp G Qpᴴ)⁻¹ (m⁻¹ B) = H (m g)` with
`H = G Qbᴴ (Qb G Qbᴴ)⁻¹`, `m = L^j` on the bonds of level `j` and `g = m^{d-1} B`
(`Matrix.constrainedMinimizer_mul_left` at `diag(m^{d+1})`; the form of
`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq` on all the bonds). -/
theorem constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds [Nonempty ι]
    {L N K k : ℕ} [NeZero L] [NeZero N] (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Qb Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQb :
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (hQp :
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (G : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) :
    (constrainedMinimizer G Qp *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B =
    (constrainedMinimizer G Qb *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
      fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hd : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hS := eq_diagonal_mul_of_towerBlockSumAverage_normalized b hkK W hQb hQp
  have hdet : IsUnit (diagonal
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) : ℝ) : ℂ))).det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun r _ ↦ Complex.ofReal_ne_zero.2 (pow_ne_zero _ (pow_ne_zero _ hL0))
  have hinv : (diagonal
      (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) : ℝ) : ℂ)))⁻¹ =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun r ↦ ?_)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hL0)),
      Complex.ofReal_one]
  have hv : (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ)) *ᵥ B := by
    ext r
    rw [mulVec_diagonal]
  rw [hS, constrainedMinimizer_mul_left hdet, hinv, hv, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine congrArg (fun v ↦ (constrainedMinimizer G Qp * diagonal v) *ᵥ B) (funext fun r ↦ ?_)
  have hx : ((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ≠ 0 := pow_ne_zero _ hL0
  have key : ((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ =
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
        ((L : ℝ) ^ (r.1.1.1.1 : ℕ) * ((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) := by
    rw [mul_pow_sub_one hd, pow_succ, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← key]

open scoped Matrix.Norms.L2Operator in
/-- Said first: the readings of the module docstring (with the bound `ε_J ℓ⁻³` of the current).

**`Δ'` on the print's `H` of (47) at one coarse bond, with the factor `ε`** (the bounded local
operator `Δ'` of T. Bałaban, CMP 102 (1985), 277, after (139), p. 299,
`|Δ' H B|_{(-3)} ≤ O(ε₁) |B|`, read on the columns of `H`, `G⁻¹ = Δ_π + D R D* + Q* a Q` of
CMP 99 (1985), 389, (3.126), p. 420, at `η = 1`): for `L ≥ 3` and `a > 0` there are a rate
`λ > 0`, `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the
colour algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the
separation and the background, such that at every background with plaquettes within `ε ℓ(p)⁻²` of
`1` and current at most `ε_J ℓ⁻³`, `0 ≤ ε ≤ ε_*`, `0 ≤ ε_J ≤ ε_J*`, for every `B` living on one
coarse bond `u`:
`‖(Δ' (H B))(x, μ)‖ ≤ (C₀ + C₁ ε_J) ε ℓ(x)⁻² m_u⁻¹ e^{-λ D(r(x), a_u)} ‖B‖`,
`H = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`, `m = L^j`. Proof:
`constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds` (`H B = H_π diag(m) g`,
`g = m^{d-1} B`), the columns `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`
at their largest rate summed over the colours of `u` (`norm_euclideanField_mulVec_le_of_single`),
`norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay` at `p = 0` and `ϱ ≥ 4 L`, the decay read
at the corner (`exp_layerDist_layerCorner_le_mul`), and `m_u^{-d} m_u^{d-1} = m_u⁻¹`. -/
theorem exists_norm_hessianCurlDefect_pullbackGauge_normalized_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ lam C₀ C₁ : ℝ, 0 < lam ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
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
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, B r ≠ 0 → r.1 = u) → ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * ε * (layerScale L k Ω x ^ 2)⁻¹ * ((L : ℝ) ^ (u.1.1.1 : ℕ))⁻¹ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖B r‖ ^ 2) := by
  have key : ∀ e₀ ε F K₀ s C₀ C₁ εJ m S l X Y : ℝ, m ≠ 0 →
      e₀ * ε * F * K₀ * (s * (C₀ + C₁ * εJ) * (m ^ Fintype.card ι)⁻¹ *
        (m ^ (Fintype.card ι - 1) * S)) * l * (X * Y) =
      (e₀ * F * K₀ * s * X * C₀ + e₀ * F * K₀ * s * X * C₁ * εJ) * ε * l * m⁻¹ * Y * S :=
    fun e₀ ε F K₀ s C₀ C₁ εJ m S l X Y hm ↦ by
      rw [← mul_pow_sub_one Fintype.card_ne_zero m, mul_inv]
      have h1 : (m ^ (Fintype.card ι - 1))⁻¹ * m ^ (Fintype.card ι - 1) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hm)
      linear_combination (e₀ * ε * F * K₀ * s * (C₀ + C₁ * εJ) * m⁻¹ * S * l * X * Y) * h1
  refine (exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ₀ h ↦ ?_
  refine (h.2 μ₀ h.1 le_rfl).elim fun C₀ h' ↦ h'.elim fun C₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  have hμ : 0 < μ₀ / 8 / 32 := div_pos (div_pos h.1 (by norm_num)) (by norm_num)
  have he₀ : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) := by
    positivity
  have hF : 0 ≤ (Fintype.card κ : ℝ) * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι)) := by positivity
  have hK0 : 0 ≤ (L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (2 * L * ((0 : ℤ).natAbs * Real.log L + μ₀ / 8 / 32)) := by positivity
  have hE : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      ((Fintype.card κ : ℝ) * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) * ((L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (2 * L * ((0 : ℤ).natAbs * Real.log L + μ₀ / 8 / 32))) * √(Fintype.card κ) *
      Real.exp (μ₀ / 8 / 32 * Fintype.card ι) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he₀ hF) hK0) (Real.sqrt_nonneg _))
      (Real.exp_pos _).le
  refine ⟨μ₀ / 8 / 32, _ * C₀, _ * C₁, hμ, mul_nonneg hE H.1, mul_nonneg hE H.2.1, εs, εJs,
    max ϱs (4 * L), νs, H.2.2.1, H.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ Qp hQp u B hB x μ ↦ ?_⟩
  have h1 : ∀ (i : κ) (y : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single (u, i) 1) (y, ν)‖ ≤
        (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(μ₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) :=
    fun i y ν ↦ H.2.2.2.2 N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW
      εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ (u, i) y ν
  rw [constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds b hkK W hQb hQp]
  generalize constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
      D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at h1 ⊢
  generalize (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) = au at h1 ⊢
  have hg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r ≠ 0 → r.1 = u :=
    fun r hr ↦ hB r (right_ne_zero_of_mul hr)
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hnorm : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2 =
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1)) ^ 2 * ‖B r‖ ^ 2 := fun r ↦ by
    by_cases h0 : B r = 0
    · rw [h0, mul_zero, _root_.norm_zero]
      ring
    · rw [hB r h0, norm_mul, Complex.norm_of_nonneg (pow_nonneg hm.le _), mul_pow]
  have hsum : √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) *
      B r‖ ^ 2) = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) * √(∑ r, ‖B r‖ ^ 2) := by
    rw [Finset.sum_congr rfl fun r _ ↦ hnorm r, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hm.le _)]
  have hC : 0 ≤ C₀ + C₁ * εJ := add_nonneg H.1 (mul_nonneg H.2.1 hJ0)
  have hmd : 0 ≤ (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg hm.le _)
  have hA' : 0 ≤ √(Fintype.card κ) * (C₀ + C₁ * εJ) *
      (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) hmd) (Real.sqrt_nonneg _)
  have hv : ∀ y : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (Hm *ᵥ fun r ↦
        ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r) y‖ ≤
      √(Fintype.card κ) * (C₀ + C₁ * εJ) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        √(∑ r, ‖((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι - 1) : ℝ) : ℂ) * B r‖ ^ 2) *
        layerScale L k Ω y.1 ^ (0 : ℤ) *
        Real.exp (-(μ₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1 au)) :=
    fun y ↦ by
      have hy := norm_euclideanField_mulVec_le_of_single Hm y u
        (mul_nonneg (mul_nonneg hC hmd) (Real.exp_pos _).le) (fun i ↦ h1 i y.1 y.2) _ hg
      refine hy.trans (le_of_eq ?_)
      rw [zpow_zero]
      ring
  have h4L : 4 * (L : ℝ) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hD := norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay b τ htr hb hgeom h4L hsep
    W hε0 hW 0 hμ.le hA' au _ hv (x, μ)
  have hcx := (exp_layerDist_layerCorner_le_mul hgeom (-(μ₀ / 8 / 32)) au x).2
  rw [abs_neg, abs_of_nonneg hμ.le, neg_mul, neg_mul] at hcx
  have hℓ : layerScale L k Ω x ^ ((0 : ℤ) - 2) = (layerScale L k Ω x ^ 2)⁻¹ := by
    rw [show ((0 : ℤ) - 2) = -2 by norm_num, _root_.zpow_neg, zpow_two, sq]
  rw [hℓ] at hD
  have hℓx := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  refine hD.trans ((mul_le_mul_of_nonneg_left hcx ?_).trans (le_of_eq ?_))
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he₀ hε0) hF) hK0) hA')
      (inv_nonneg.2 (pow_nonneg hℓx.le 2))
  · rw [hsum]
    exact key _ _ _ _ _ _ _ _ _ _ _ _ _ hm.ne'

open scoped Matrix.Norms.L2Operator in
/-- Said first: the readings of the module docstring (with the bound `ε_J ℓ⁻³` of the current).

**`|Δ' H B|_{(-3)} ≤ K ε |B|` for the print's `H` of (47)** (T. Bałaban, CMP 102 (1985), 277, the
bound `|Δ' H B|_{(-3)} ≤ O(ε₁) |B|` stated after (139), p. 299, at `η = 1`): for `L ≥ 3` and `a > 0`
there are `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the
colour algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the
separation and the background, such that at every background with plaquettes within `ε ℓ(p)⁻²` of
`1` and current at most `ε_J ℓ⁻³`, `0 ≤ ε ≤ ε_*`, `0 ≤ ε_J ≤ ε_J*`, for every coarse field `B`
whose colour vectors have norm at most `β`: `‖(Δ' (H B))(x, μ)‖ ≤ (C₀ + C₁ ε_J) ε ℓ(x)⁻³ β`,
`H = G Qpᴴ (Qp G Qpᴴ)⁻¹ m⁻¹`, `m = L^j`. Proof: the kernel form
`exists_norm_hessianCurlDefect_pullbackGauge_normalized_le` on each coarse bond, with
`m_u⁻¹ e^{-λ D} ≤ L e^{λ d / 2} ℓ(x)⁻¹ e^{-(λ / 2) D}` (`inv_layerScale_mul_exp_neg_layerDist_le`),
summed by `norm_le_of_anchor_decay` at the rate `λ / 2`, with `ϱ_* ≥ 2 + 8 d log L / λ`. -/
theorem exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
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
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * ε * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨lam, C₀, C₁, hlam, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_hessianCurlDefect_pullbackGauge_normalized_le b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd : (2 : ℝ) ≤ 8 * Fintype.card ι := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    linarith only [h1]
  have hq2 : 2 * Real.log L / lam ≤ 8 * Fintype.card ι * Real.log L / lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hlog) hlam.le
  have hlq : lam / 2 / 2 * (8 * Fintype.card ι * Real.log L / lam) =
      lam / lam * (2 * Fintype.card ι * Real.log L) := by ring
  rw [div_self hlam.ne', one_mul] at hlq
  have hE : 0 ≤ L * Real.exp (lam / 2 * Fintype.card ι) *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 2)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _))
  have key : ∀ c m E a b E' S : ℝ, 0 ≤ c → 0 ≤ S → m * E ≤ a * b * E' →
      c * m * E * S ≤ c * a * b * E' * S := fun c m E a b E' S hc hS h ↦ by
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) hS
    calc c * m * E * S = c * (m * E) * S := by ring
      _ ≤ c * (a * b * E') * S := h'
      _ = c * a * b * E' * S := by ring
  refine ⟨_ * C₀, _ * C₁, mul_nonneg hE hC₀, mul_nonneg hE hC₁, εs, εJs,
    max ϱs (2 + 8 * Fintype.card ι * Real.log L / lam), νs, hεs, hεJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW εJ hJ0 hJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ Qp hQp B β hβ0 hβ x μ ↦ ?_⟩
  have hϱ₀ := (le_max_right _ _).trans hϱ
  have hϱ2 : 2 + 2 * Real.log L / lam ≤ ϱ := by linarith only [hϱ₀, hq2]
  have hϱ1 : 1 < ϱ := by
    linarith only [hϱ2, div_nonneg (mul_nonneg zero_le_two hlog) hlam.le]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 2 / 2 * (ϱ - 1) :=
    hlq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hϱ₀])
      (div_nonneg (div_nonneg hlam.le zero_le_two) zero_le_two))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have hc : 0 ≤ (C₀ + C₁ * εJ) * ε * (layerScale L k Ω x ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ hJ0)) hε0)
      (inv_nonneg.2 (pow_nonneg hℓ.le 2))
  have hK' : ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) →
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * ε * (layerScale L k Ω x ^ 2)⁻¹ *
          (L * Real.exp (lam / 2 * Fintype.card ι)) * (layerScale L k Ω x)⁻¹ *
          Real.exp (-(lam / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
          √(∑ r, ‖g r‖ ^ 2) := fun u g hg ↦ by
    have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) = (L : ℝ) ^ (u.1.1.1 : ℕ) := by
      rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
    have hkey := inv_layerScale_mul_exp_neg_layerDist_le hgeom hsep hlam hϱ2
      (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) x
    rw [hℓa] at hkey
    exact (H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hε hW εJ hJ0 hJs hJ
      Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ Qp hQp u g hg x μ).trans
      (key _ _ _ _ _ _ _ hc (Real.sqrt_nonneg _) hkey)
  have hΨ : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
      euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ (g₁ + g₂))) (x, μ) =
      euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g₁)) (x, μ) +
      euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g₂)) (x, μ) := fun g₁ g₂ ↦ by
    rw [mulVec_add, mulVec_add]
    rfl
  have h := norm_le_of_anchor_decay hgeom hϱ1 hsep (half_pos hlam) hcond
    (fun g ↦ euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ g)) (x, μ)) hΨ (layerCorner L k Ω x)
    (mul_nonneg (mul_nonneg hc (mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (Real.exp_pos (lam / 2 * Fintype.card ι)).le)) (inv_nonneg.2 hℓ.le)) hK' B hβ0 hβ
  exact h.trans_eq (by ring)

end PrintObjects

section Witness

open scoped ComplexOrder Real Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`, every domain
the whole torus).

**The hypotheses of `exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup` hold
together at one curved background with the current bound, and its conclusion holds there**: for
`L ≥ 3`, directions `μ₀ < ν₀` and `a > 0`, with the theorem's constants, there are a base `N + 1`,
a geometry `Ω` with a coarse bond, a plaquette constant `ε > 0`, `ε_J ≥ 0` and a background `W` of
`2 × 2` unitaries whose plaquettes are within `ε ℓ(p)⁻²` of `1`, whose current is at most
`ε_J ℓ⁻³` and whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that
`|Δ' H B|_{(-3)} ≤ (C₀ + C₁ ε_J) ε |B|` for every coarse field `B` whose colour vectors have norm at
most `β`, with the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem, jointly, at one curved background; its
regime-dependent hypotheses (the rates, the separation and counting conditions, the smallness of
the plaquettes and of the current) are compiled implications inside the theorem; (iii)
non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example, and the
coarse field is arbitrary. Not (ii). NOT shown: `ε_J > 0`, a nonzero left-hand side, or a lower
bound of either side. -/
theorem hessianCurlDefect_pullbackGauge_normalized_of_sup_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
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
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1)
        (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * ε * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₀, C₁, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ)
      hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min hεs hεJs) proj
  exact ⟨C₀, C₁, hC₀, hC₁, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_single

/-- info:
'LatticeGauge.Multiscale.constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.constrainedMinimizer_towerBlockSumAverageNormalized_mulVec_eq_of_bonds

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_pullbackGauge_normalized_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_pullbackGauge_normalized_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup

/-- info:
'LatticeGauge.Multiscale.hessianCurlDefect_pullbackGauge_normalized_of_sup_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianCurlDefect_pullbackGauge_normalized_of_sup_curved_witness
