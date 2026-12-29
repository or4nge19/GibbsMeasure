/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.GradientField
public import GibbsMeasure.Mathlib.Analysis.Analytic.QuadraticFixedPoint

/-!
# The variational equation (111) of CMP 102 and its unique solution (Proposition 6)

T. Bałaban, CMP 102 (1985), 277, Sect. E, pp. 294–296: on the configurations `A₁` of the norm (43)
the equation (111) `A₁ + 𝔊 J + 𝔊 ∇V(A₁ + H₁ B) = 0` is the fixed point equation of the
transformation (116) `A₁ ↦ -𝔊 J - 𝔊 ∇V(A₁ + H₁ B)`. The gradient `∇V(A′)` is the dual gradient
`∑_c V′(A′)(δ_l b_c) b_c` of `V′(A′)` along the colour basis (`ScaledSup.dualGradient`), in the
weighted norm `|·|_(-3)` of (97); `𝔊` is an operator from that space to the space of (43).

* `norm_neg_sub_dualGradient_fderiv_le`, `mapsTo_closedBall_neg_sub_dualGradient_fderiv`: (117)
  and (118), for every functional with the bound (98) of Proposition 4;
* `norm_dualGradient_fderiv_sub_le`: (119)–(120) for every such functional analytic on the ball;
* `Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad`: Proposition 6 at the lift
  of `H_π`, in the norm (43), with `a₄` chosen before the volume.

The host fixed point `ξ = j - K (W (ξ + p))` (`exists_analyticOnNhd_eq_sub_comp_add`) is (111) at
`j = -𝔊 J`, `K = 𝔊`, `W = δV/δA′`, `p = H₁ B` (the form of (175), (180)); (117), (118), (119)–(120)
are `norm_sub_comp_add_le`, `mapsTo_closedBall_sub_comp_add`, `norm_comp_add_sub_comp_add_le`.

Readings: the operator `𝔊` and the source `J` are quantified with the bounds that the print uses,
`‖𝔊‖ ≤ B₀` ((117), from CMP 99, Theorem 3.13) and `|J|_(-3) ≤ C₁ B₃ ε₁`; the offsets `𝔄` are those
of the last clause of Proposition 6, `‖𝔄‖ < 2 d L B₀ C₁ ε₁`, which contain `H₁ B` by (103).
-/

@[expose] public section

open Finset Matrix Metric
open scoped ComplexOrder

namespace LatticeGauge

section Generic

variable {Λ κ' A η : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype κ'] [NormedAddCommGroup A]
  [NormedSpace ℂ A] [FiniteDimensional ℂ A] [Fintype η]

/-- **The norm (117) of the transformation (116)** (T. Bałaban, CMP 102 (1985), 277, (117),
p. 295): for `‖𝔊‖ ≤ B₀` and a functional `V` with the bound (98) on the ball of radius `a`,
`‖-𝔊 J - 𝔊 ∇V(A₁ + 𝔄)‖ ≤ B₀ |J|_(-3) + B₀ C₄ ∑_k ‖e_k‖² ‖A₁ + 𝔄‖²` for `‖A₁ + 𝔄‖ < a`. -/
theorem norm_neg_sub_dualGradient_fderiv_le (S : ScaledSupData ℂ Λ κ' A) {s : Λ → ℝ}
    (hs : ∀ l, 0 < s l) (e : η → A) {V : ScaledSup S → ℂ} {a C₄ B₀ : ℝ} (hC₄ : 0 ≤ C₄)
    (hV : ∀ A' : ScaledSup S, ‖A'‖ < a → ∀ l u,
      ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤ C₄ * ‖A'‖ ^ 2 * (s l ^ 3)⁻¹ * ‖u‖)
    (𝔊 : ScaledSup (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0)
      →L[ℂ] ScaledSup S) (h𝔊 : ‖𝔊‖ ≤ B₀)
    (J : ScaledSup (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0))
    {A₁ 𝔄 : ScaledSup S} (h : ‖A₁ + 𝔄‖ < a) :
    ‖-𝔊 J - 𝔊 (ScaledSup.dualGradient S (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ))
      (fun _ ↦ le_rfl) 0 0) e (fderiv ℂ V (A₁ + 𝔄)))‖ ≤
        B₀ * ‖J‖ + B₀ * (C₄ * ∑ k, ‖e k‖ ^ 2) * ‖A₁ + 𝔄‖ ^ 2 := by
  refine (norm_sub_comp_add_le 𝔊 (-𝔊 J) (norm_dualGradient_fderiv_le S hs e hC₄ hV) h).trans ?_
  rw [norm_neg]
  exact add_le_add ((𝔊.le_opNorm J).trans (mul_le_mul_of_nonneg_right h𝔊 (norm_nonneg J)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h𝔊 (mul_nonneg hC₄
      (sum_nonneg fun k _ ↦ sq_nonneg _))) (sq_nonneg _))

/-- **The transformation (116) maps a closed ball of (115) into itself** (T. Bałaban, CMP 102
(1985), 277, (118), p. 295): for `‖𝔊‖ ≤ B₀`, a functional `V` with the bound (98) on the ball of
radius `a`, `r + b < a`, `B₀ |J|_(-3) + B₀ C₄ ∑_k ‖e_k‖² (r + b)² ≤ r` and `‖𝔄‖ ≤ b`, the map
`A₁ ↦ -𝔊 J - 𝔊 ∇V(A₁ + 𝔄)` maps the closed ball of radius `r` into itself. -/
theorem mapsTo_closedBall_neg_sub_dualGradient_fderiv (S : ScaledSupData ℂ Λ κ' A) {s : Λ → ℝ}
    (hs : ∀ l, 0 < s l) (e : η → A) {V : ScaledSup S → ℂ} {a C₄ B₀ r b : ℝ} (hC₄ : 0 ≤ C₄)
    (hV : ∀ A' : ScaledSup S, ‖A'‖ < a → ∀ l u,
      ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤ C₄ * ‖A'‖ ^ 2 * (s l ^ 3)⁻¹ * ‖u‖)
    (𝔊 : ScaledSup (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0)
      →L[ℂ] ScaledSup S) (h𝔊 : ‖𝔊‖ ≤ B₀)
    (J : ScaledSup (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0))
    (hrb : r + b < a) (hmaps : B₀ * ‖J‖ + B₀ * (C₄ * ∑ k, ‖e k‖ ^ 2) * (r + b) ^ 2 ≤ r)
    {𝔄 : ScaledSup S} (h𝔄 : ‖𝔄‖ ≤ b) :
    Set.MapsTo (fun A₁ ↦ -𝔊 J - 𝔊 (ScaledSup.dualGradient S (ScaledSupData.ofScale s hs 3
      (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0) e (fderiv ℂ V (A₁ + 𝔄))))
      (closedBall 0 r) (closedBall 0 r) := by
  have hCe : 0 ≤ C₄ * ∑ k, ‖e k‖ ^ 2 := mul_nonneg hC₄ (sum_nonneg fun k _ ↦ sq_nonneg _)
  refine mapsTo_closedBall_sub_comp_add 𝔊 (-𝔊 J) hCe (norm_dualGradient_fderiv_le S hs e hC₄ hV)
    hrb (le_trans ?_ hmaps) h𝔄
  rw [norm_neg]
  exact add_le_add ((𝔊.le_opNorm J).trans (mul_le_mul_of_nonneg_right h𝔊 (norm_nonneg J)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h𝔊 hCe) (sq_nonneg _))

/-- **The transformation (116) is Lipschitz on a ball of (115), by Cauchy's estimate**
(T. Bałaban, CMP 102 (1985), 277, (119)–(120), p. 295): for `‖𝔊‖ ≤ B₀`, a functional `V` with the
bound (98) and `V′` analytic on the ball of radius `a`, `0 < r + b`, `2 (r + b) < a`,
`‖A₁‖, ‖A₂‖ ≤ r` and `‖𝔄‖ ≤ b`,
`‖𝔊 ∇V(A₁ + 𝔄) - 𝔊 ∇V(A₂ + 𝔄)‖ ≤ 4 B₀ C₄ ∑_k ‖e_k‖² (r + b) ‖A₁ - A₂‖`. -/
theorem norm_dualGradient_fderiv_sub_le (S : ScaledSupData ℂ Λ κ' A) {s : Λ → ℝ}
    (hs : ∀ l, 0 < s l) (e : η → A) {V : ScaledSup S → ℂ} {a C₄ B₀ r b : ℝ} (hC₄ : 0 ≤ C₄)
    (hVan : AnalyticOnNhd ℂ (fderiv ℂ V) (ball 0 a))
    (hV : ∀ A' : ScaledSup S, ‖A'‖ < a → ∀ l u,
      ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤ C₄ * ‖A'‖ ^ 2 * (s l ^ 3)⁻¹ * ‖u‖)
    (𝔊 : ScaledSup (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0)
      →L[ℂ] ScaledSup S) (h𝔊 : ‖𝔊‖ ≤ B₀) (hrb0 : 0 < r + b) (hrb : 2 * (r + b) < a)
    {A₁ A₂ 𝔄 : ScaledSup S} (h₁ : ‖A₁‖ ≤ r) (h₂ : ‖A₂‖ ≤ r) (h𝔄 : ‖𝔄‖ ≤ b) :
    ‖𝔊 (ScaledSup.dualGradient S (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ))
        (fun _ ↦ le_rfl) 0 0) e (fderiv ℂ V (A₁ + 𝔄))) -
      𝔊 (ScaledSup.dualGradient S (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ))
        (fun _ ↦ le_rfl) 0 0) e (fderiv ℂ V (A₂ + 𝔄)))‖ ≤
      4 * B₀ * (C₄ * ∑ k, ‖e k‖ ^ 2) * (r + b) * ‖A₁ - A₂‖ := by
  have hCe : 0 ≤ C₄ * ∑ k, ‖e k‖ ^ 2 := mul_nonneg hC₄ (sum_nonneg fun k _ ↦ sq_nonneg _)
  have hW : AnalyticOnNhd ℂ (fun A' ↦ ScaledSup.dualGradient S (ScaledSupData.ofScale s hs 3
      (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0) e (fderiv ℂ V A')) (ball 0 a) :=
    ((ScaledSup.dualGradient S (ScaledSupData.ofScale s hs 3 (fun _ : Empty ↦ (0 : ℝ))
      (fun _ ↦ le_rfl) 0 0) e).analyticOnNhd Set.univ).comp hVan (Set.mapsTo_univ _ _)
  refine (norm_comp_add_sub_comp_add_le 𝔊 hCe hW (norm_dualGradient_fderiv_le S hs e hC₄ hV)
    hrb0 hrb h₁ h₂ h𝔄).trans ?_
  have h1 : 0 ≤ (C₄ * ∑ k, ‖e k‖ ^ 2) * (r + b) * ‖A₁ - A₂‖ :=
    mul_nonneg (mul_nonneg hCe hrb0.le) (norm_nonneg _)
  calc 4 * ‖𝔊‖ * (C₄ * ∑ k, ‖e k‖ ^ 2) * (r + b) * ‖A₁ - A₂‖ =
        4 * ‖𝔊‖ * ((C₄ * ∑ k, ‖e k‖ ^ 2) * (r + b) * ‖A₁ - A₂‖) := by ring
    _ ≤ 4 * B₀ * ((C₄ * ∑ k, ‖e k‖ ^ 2) * (r + b) * ‖A₁ - A₂‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h𝔊 (by norm_num)) h1
    _ = 4 * B₀ * (C₄ * ∑ k, ‖e k‖ ^ 2) * (r + b) * ‖A₁ - A₂‖ := by ring

end Generic

namespace Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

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
/-- **Proposition 6 of CMP 102 at the lift of `H_π`, in the norm (43)** (T. Bałaban, CMP 102 (1985),
277, Proposition 6, (115)–(121), pp. 294–296): for `L ≥ 3`, `a > 0` and `B₀, C₁, B₃ > 0` there are
`a₄ > 0` and thresholds `α_*, ϱ_*, ν_*`, chosen before the volume, such that at every background
of the class (14) at `0 ≤ α ≤ α_*`, on the space `S` of (43), for the functional `V` of (80) at
`P = Δ_π`, every `𝔊` from `|·|_(-3)` to `S` with `‖𝔊‖ ≤ B₀`, every `J` with `|J|_(-3) ≤ C₁ B₃ ε₁`
and `2 B₀ C₁ B₃ ε₁ ≤ ε₄ ≤ a₄`: for every `𝔄` with `‖𝔄‖ < 2 d L B₀ C₁ ε₁` the equation (111)
`A₁ + 𝔊 J + 𝔊 ∇V(A₁ + 𝔄) = 0` has exactly one solution `A₁(𝔄)` with `‖A₁‖ < ε₄`; it has
`‖A₁(𝔄)‖ < 3 B₀ C₁ B₃ ε₁` and is analytic in `𝔄`. Readings: those of
`exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad`, and `𝔊`, `J` quantified with their
bounds (see the module documentation). Proof: Proposition 4 at the lift, the bound (98) as the
quadratic bound of `∇V` (`norm_dualGradient_fderiv_le`), and the fixed point equation with the
constants chosen first (`exists_analyticOnNhd_eq_sub_comp_add_of_small`). -/
theorem exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {B₀ C₁ B₃ : ℝ} (hB₀ : 0 < B₀)
    (hC₁ : 0 < C₁) (hB₃ : 0 < B₃) :
    ∃ a₄ αs ϱs : ℝ, ∃ νs : ℕ, 0 < a₄ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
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
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, ‖𝔊‖ ≤ B₀ →
          ∀ (J : ScaledSup Y₃) (ε₁ ε₄ : ℝ), 0 < ε₁ → ‖J‖ ≤ C₁ * B₃ * ε₁ →
            2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
          ∃ 𝒜₁ : ScaledSup S → ScaledSup S,
            AnalyticOnNhd ℂ 𝒜₁ (Metric.ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
            ∀ 𝔄 ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
              ‖𝒜₁ 𝔄‖ < ε₄ ∧ ‖𝒜₁ 𝔄‖ < 3 * B₀ * C₁ * B₃ * ε₁ ∧
              𝒜₁ 𝔄 + 𝔊 J + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                (fderiv ℂ V (𝒜₁ 𝔄 + 𝔄))) = 0 ∧
              ∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ →
                A₁ + 𝔊 J + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = 𝒜₁ 𝔄 := by
  obtain ⟨r, a₃, αs, C₄, ϱs, νs, hr, ha₃, hαs, hC₄, H26⟩ :=
    exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad b τ htr hb (ι := ι) (κ := κ) hL ha
      proj hproj
  obtain ⟨κb, hκb⟩ : ∃ κb : ℝ, κb = 2 * Fintype.card ι * L / B₃ := ⟨_, rfl⟩
  have hκb0 : 0 ≤ κb := hκb ▸ div_nonneg (by positivity) hB₃.le
  have hCe : 0 ≤ C₄ * ∑ c, ‖(b c : A)‖ ^ 2 := mul_nonneg hC₄ (sum_nonneg fun c _ ↦ sq_nonneg _)
  have hra : 0 < min r a₃ := lt_min hr ha₃
  have hκ4 : 0 < 4 * (1 + κb) := by linarith
  have hden :
      0 < 8 * B₀ * (C₄ * ∑ c, ‖(b c : A)‖ ^ 2) * ((1 + κb) ^ 2 + (1 + κb) + κb ^ 2) + 1 := by
    positivity
  refine ⟨min (min r a₃ / (4 * (1 + κb))) (1 / (8 * B₀ * (C₄ * ∑ c, ‖(b c : A)‖ ^ 2) *
    ((1 + κb) ^ 2 + (1 + κb) + κb ^ 2) + 1)), αs, ϱs, νs,
    lt_min (div_pos hra hκ4) (one_div_pos.2 hden), hαs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ 𝔊 h𝔊 J ε₁ ε₄ hε₁ hJ h2 hε₄
  have h26 := H26 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    P hP
  have hVan : AnalyticOnNhd ℂ (fderiv ℂ V) (Metric.ball 0 (min r a₃)) :=
    h26.2.1.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hVb : ∀ A' : ScaledSup S, ‖A'‖ < min r a₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤
          C₄ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := fun A' hA' ↦
    h26.2.2 A' (hA'.trans_le (min_le_right _ _))
  have hGan : AnalyticOnNhd ℂ (fun A' ↦ ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
      (fderiv ℂ V A')) (Metric.ball 0 (min r a₃)) :=
    ((ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))).analyticOnNhd Set.univ).comp hVan
      (Set.mapsTo_univ _ _)
  have hGb := norm_dualGradient_fderiv_le S (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
    layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site)
    (fun c ↦ (b c : A)) hC₄ hVb
  have hj : ‖-𝔊 J‖ ≤ B₀ * C₁ * B₃ * ε₁ := by
    rw [norm_neg]
    calc ‖𝔊 J‖ ≤ ‖𝔊‖ * ‖J‖ := 𝔊.le_opNorm J
      _ ≤ B₀ * (C₁ * B₃ * ε₁) := mul_le_mul h𝔊 hJ (norm_nonneg _) hB₀.le
      _ = B₀ * C₁ * B₃ * ε₁ := by ring
  have hj₀ : 0 < B₀ * C₁ * B₃ * ε₁ := mul_pos (mul_pos (mul_pos hB₀ hC₁) hB₃) hε₁
  have hb₀ : 0 < 2 * (Fintype.card ι : ℝ) * L * B₀ * C₁ * ε₁ := by
    have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hd) hL0) hB₀) hC₁) hε₁
  have hbκ : 2 * (Fintype.card ι : ℝ) * L * B₀ * C₁ * ε₁ ≤ κb * (B₀ * C₁ * B₃ * ε₁) := by
    refine le_of_eq ?_
    rw [hκb, div_mul_eq_mul_div, eq_div_iff hB₃.ne']
    ring
  obtain ⟨ξ, hξan, hξ⟩ := exists_analyticOnNhd_eq_sub_comp_add_of_small 𝔊 h𝔊 hGan hGb (-𝔊 J)
    hB₀.le hCe hκb0 hj₀ hj (by linarith) hε₄ hb₀ hbκ
  refine ⟨ξ, hξan, fun 𝔄 h𝔄 ↦ ?_⟩
  obtain ⟨h1, h3, h4, h5⟩ := hξ 𝔄 h𝔄
  refine ⟨h1, h3.trans_eq (by ring), Eq.trans ?_ (sub_eq_zero.2 h4), fun A₁ hA₁ hA ↦
    h5 A₁ hA₁ ((eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hA)).trans ?_)⟩
  · abel
  · abel

end Regime

end Multiscale

end LatticeGauge

/-- info: 'LatticeGauge.norm_neg_sub_dualGradient_fderiv_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_neg_sub_dualGradient_fderiv_le

/-- info: 'LatticeGauge.mapsTo_closedBall_neg_sub_dualGradient_fderiv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mapsTo_closedBall_neg_sub_dualGradient_fderiv

/-- info: 'LatticeGauge.norm_dualGradient_fderiv_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_dualGradient_fderiv_sub_le

/-- info: 'LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad
