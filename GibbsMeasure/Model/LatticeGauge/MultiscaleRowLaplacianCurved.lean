/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedMinimizerLaplacian
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovarianceCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows

/-!
# The covariant Laplace bound of the operator of the `1`-forms at the print's averages

T. Bałaban, CMP 99 (1985), 389, (3.42), p. 397, fourth entry: the covariant Laplace operator
applied to the propagator decays away from the support of the source, with no scale factor. The
class theorem `IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows` gives it, with the
value and covariant gradient bounds, for the operator `G⁻¹(Q) + E` of a class of rows `Q` and a
Hermitian local part `E` in the sup form. Here it is instantiated at the print's objects, as
`exists_pointwise_inv_hessianCurlDefect_sub_le` instantiates the value and gradient bounds: the
frame family of the print's average in the adjoint representation, the rows the print's averages
on the bonds of the levels and `E = Δ' - Ξ`.

* `exists_laplacian_inv_hessianCurlDefect_sub_le` (REDUCTION to the bound of the multiplier of
  `Ξ`): the value, covariant gradient and Hodge-Laplace bounds of `(G⁻¹(Qb) + Δ' - Ξ)⁻¹` on a
  source in one cell, with the constants and the rate chosen before the plaquette constant and the
  multiplier;
* `exists_laplacian_inv_hessianCurlDefect_le`: the three bounds for `T = G⁻¹(Qb) + Δ'` (the print's
  `G₀` of p. 421 read on the bonds) for a uniformly averaging frame and rows in the class, from the
  class theorem at `E = Δ'`; at the print's averages (an example) every premise is discharged at
  small plaquettes;
* `laplacian_inv_hessianCurlDefect_sub_curved_witness`: the hypotheses of the first hold jointly
  at a curved background with a nonzero real multiplier, and its conclusion holds there.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15); `Δ_U` of
the fourth entry is read as the Hodge Laplacian `Δ₁(U) = ½ Cᴴ C + D Dᴴ` of the `1`-forms. The
print has the fourth entry for the operator of the `1`-forms of its earlier sections, called `G₀`
on p. 421, and excludes it for `G`, `G₁` (pp. 422–423, Theorem 3.12).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.15), p. 393, (3.42), p. 397, (3.111), p. 417, (3.130)–(3.137),
  pp. 421–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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
/-- Said first: a REDUCTION to the bound of the multiplier of `Ξ`, which is a premise
(`B_φ ≤ B_*`): in the print the multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136) (T. Bałaban,
CMP 99 (1985), 389), bounded there from (3.36) and (3.133). The print's averages (3.15) at the
contour family are read as the carrier's tower block-sum averages (a READING of `Q_j(U)`); all links
of the torus stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette
bound in the place of (3.35); `L ≥ 3`; `Δ_U` is read as the Hodge Laplacian `Δ₁(U)`. NO PRINTED
COUNTERPART for the operator with `Δ' - Ξ`: the print has the fourth entry of (3.42) (p. 397) for
the operator of the `1`-forms of its earlier sections (`G₀`, p. 421) and excludes it for `G`, `G₁`
(Theorem 3.12, p. 423); here the three bounds are those of
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows` at `E = Δ' - Ξ`.

**The value, covariant gradient and Hodge-Laplace bounds of `(G⁻¹(Qb) + Δ' - Ξ)⁻¹` at the print's
averages and small plaquettes**: for `L ≥ 3` and `a > 0` there are `C, C₄ ≥ 0`, a rate `δ₀ > 0`,
`B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`,
`τ`, bound before the volume, the depth, the geometry, the separation, the background and the
multiplier, such that, with the data and the hypotheses of
`exists_pointwise_inv_hessianCurlDefect_sub_le`, `T = G⁻¹(Qb) + (Δ' - Ξ)` is invertible and, for
every datum `f` supported in the cell of a corner `c` with `‖f‖ ≤ M₀`,
`‖(T⁻¹ f)(x)‖ ≤ C M₀ ℓ(x)² e^{-δ₀ D(r(x), c)}`, the covariant differences of `T⁻¹ f` are at most
`C M₀ ℓ(x) e^{-δ₀ D(r(x), c)}` and `‖(Δ₁(U) T⁻¹ f)(x, ν)‖ ≤ C₄ M₀ e^{-δ₀ D(r(x), c)}`, with
`Δ₁(U) = ½ Cᴴ C + D Dᴴ` at the adjoint field `Ad W`. Proof: that of
`exists_pointwise_inv_hessianCurlDefect_sub_le`, with the class theorem
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows` in the place of
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows` (the same hypotheses); the constant
`F₄` of its third bound is affine in the constant `e = c_H ε + C_Ξ B_φ` of `Δ' - Ξ` with a
nonnegative slope, and is taken at the largest `ε` and `B_φ` of the regime. -/
theorem exists_laplacian_inv_hessianCurlDefect_sub_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C C₄ δ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₄ ∧ 0 < δ₀ ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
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
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
          torusDiffMatrix (fun l ↦ 𝒜 (W l)) * (torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ) *ᵥ
          fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C₄ * M₀ * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, -,
    hεK, H⟩ := hΦ.exists_laplacian_inv_add_le_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ one_pos
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min εK α₁) (min α₂ ε₃) := lt_min (lt_min hεK hα₁) (lt_min hα₂ hε₃)
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min (min εK α₁) (min α₂ ε₃))
    (e₀ := cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (ν / 2)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (half_pos hν))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀ := ⟨_, rfl⟩
  have he₀0 : 0 ≤ e₀ := by
    rw [he₀]
    exact add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)
  refine ⟨2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))),
    1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e₀) *
        Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
          2 * Fintype.card ι)) *
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
          (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
            (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
                √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                  Fintype.card ι)) *
                (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                  Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
                    Fintype.card ι))) +
              c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
              (c_K * layerSumConst (Fintype.card ι) L ν) *
              (c_g * L * layerSumConst (Fintype.card ι) L ν) *
              layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))),
    μ / 4, by positivity, by positivity, by positivity, min B₀ B₄,
    min (min (min εK α₁) (min α₂ ε₃)) ε₄,
    max (max ϱK ϱν) (max (max ϱ₂ ϱ₃)
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (1 + 16 * Fintype.card ι * Real.log L / μ))),
    max (max ν₁ ν₂) (max ν₀ (12 * L + 16 * Fintype.card ι + 16)), lt_min hB₀ hB₄,
    lt_min hεs hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, ⟨hϱ₂, hϱ₃⟩, hϱR, hϱμ⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₀, hN₃⟩ := hN
  have hε' : ε ≤ min (min εK α₁) (min α₂ ε₃) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hBφB₀ : Bφ ≤ B₀ := hBφ.trans (min_le_left _ _)
  have hBφB₄ : Bφ ≤ B₄ := hBφ.trans (min_le_right _ _)
  have hεK' : ε ≤ εK := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ := hε'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hε' hcH) (mul_le_mul_of_nonneg_left hBφB₀ hCΞ)
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hsep contourFamily isContourChoice_contourFamily
    W ε hε0 hεK' hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν hνl hνK hrl hrc Qb q₂ KQ
    hKQ Hc.1 Hc.2.1 Hc.2.2.1 (hessianCurlDefect b τ htr hb W - Ξ) (cH * ε + CΞ * Bφ) he0 He.1
    He.2 (HQ ε Bφ hε0 hεε₃ hBφ0 hBφB₀) t ht0.le ht1 htν (HB ε _ hε0 hε' he0 he1) μ hμ hμt
    (by linarith) (by linarith) hθμ hcondμ (HS ε Bφ hε0 hεε₄ hBφ0 hBφB₄)
  have aux : ∀ x F M s e : ℝ, x * (F * M) * s * e = x * F * M * s * e := fun _ _ _ _ _ ↦ by
    ring
  have he₁ : cH * ε + CΞ * Bφ ≤ e₀ := he1.trans_eq he₀.symm
  intro T
  refine ⟨key.1, fun c hc f hf M₀ hM₀ x ν' ↦ ?_⟩
  have hk := key.2 c hc f hf M₀ hM₀ x ν'
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (x, ν'))
  refine ⟨hk.1.trans_eq (aux _ _ _ _ _), fun μ' ↦ (hk.2.1 μ').trans_eq (aux _ _ _ _ _),
    hk.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₁ (by positivity))
          (Nat.cast_nonneg _)) (Real.exp_pos _).le) (by positivity)) _) hM0)
      (Real.exp_pos _).le)⟩

/-- **The value, covariant gradient and Hodge-Laplace bounds of `(G⁻¹(Qb) + Δ')⁻¹` for a uniformly
averaging frame and rows in the class, on a source in one cell** (`T = G⁻¹(Qb) + Δ'` on the bonds,
whose inverse is the print's `G₀` of T. Bałaban, CMP 99 (1985), 389, p. 421, read on the bonds;
`Δ_U` read as the Hodge Laplacian `Δ₁(U)`; the print's (3.42), entries 1, 2 and 4, p. 397): for `Φ`
uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, `R ≥ 2` and `K_Q ≥ 0` there are `C, C₄ ≥ 0`, a rate
`δ₀ > 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the volume, the depth, the geometry,
the separation, the background and the rows, such that for every order, contour choice and `Qb` in
`IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and `K_Q`: `T` is invertible and, for every
datum `f` supported in the cell of a corner `c` with `‖f‖ ≤ M`,
`‖(T⁻¹ f)(x)‖ ≤ C M ℓ(x)² e^{-δ₀ D(r(x), c)}`, the covariant differences of `T⁻¹ f` are at most
`C M ℓ(x) e^{-δ₀ D(r(x), c)}` and `‖(Δ₁(U) T⁻¹ f)(x, ν)‖ ≤ C₄ M e^{-δ₀ D(r(x), c)}`. Proof:
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows` at `E = Δ'`, Hermitian with the sup
form of `norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`, the rows at the
parameter of `exists_pos_rowsBudget_smallness`. -/
theorem exists_laplacian_inv_hessianCurlDefect_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C C₄ δ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₄ ∧ 0 < δ₀ ∧ ∃ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ q : ℝ, |q| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ Ms : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ Ms) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * Ms * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * Ms * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
          torusDiffMatrix (fun l ↦ 𝒜 (W l)) * (torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ) *ᵥ
          fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C₄ * Ms * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, -,
    hεK, H⟩ := hΦ.exists_laplacian_inv_add_le_of_rows hγ hε₁ hC₀ hCad hρ hL ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, hcH0⟩ : ∃ cH : ℝ, cH = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have hcH : 0 ≤ cH := by
    rw [hcH0]
    positivity
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    one_pos
  have hεs : 0 < min εK ε₃ := lt_min hεK hε₃
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min εK ε₃) (e₀ := cH * min εK ε₃)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (mul_nonneg hcH hεs.le) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (ν / 2)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (half_pos hν))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = cH * min εK ε₃ := ⟨_, rfl⟩
  have he₀0 : 0 ≤ e₀ := by
    rw [he₀]
    exact mul_nonneg hcH hεs.le
  refine ⟨2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * (((R : ℝ) + 1) * L + Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))),
    1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * (((R : ℝ) + 1) * L + Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
      Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * e₀) *
        Real.exp (μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι)) *
        (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * (((R : ℝ) + 1) * L + Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))),
    μ / 4, by positivity, by positivity, by positivity, min (min εK ε₃) ε₄,
    max (max ϱK ϱν) (max (4 * (L : ℝ))
      (max (2 * ((R : ℝ) + 1) * L) (1 + 16 * Fintype.card ι * Real.log L / μ))),
    q₂, max (max ν₀ M₀) (12 * L + 16 * Fintype.card ι + 16), lt_min hεs hε₄, hq₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hεs' hW q hq Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, hϱ4, hϱR, hϱμ⟩ := hϱ
  obtain ⟨⟨hN₀, hM₀⟩, hN₃⟩ := hN
  have hε' : ε ≤ min εK ε₃ := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK' : ε ≤ εK := hε'.trans (min_le_left _ _)
  have hεε₃ : ε ≤ ε₃ := hε'.trans (min_le_right _ _)
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hM₀L : M₀ ≤ L * N := hM₀.trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hr := hQb.mono (q' := q₂) (hq.trans (le_abs_self q₂))
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hSup : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        cH * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v y.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := (R : ℝ)) hε0 (by omega) hgeom.nested hsep hϱ4 hR2 hW v x).trans_eq
      (by rw [hcH0]; ring)
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have he0 : 0 ≤ cH * ε := mul_nonneg hcH hε0
  have he1 : cH * ε ≤ cH * min εK ε₃ := mul_le_mul_of_nonneg_left hε' hcH
  have key := H N K k Ω o hgeom hkK hM₀L hV.2.2.1 hN₀ ho ho' ϱ hϱK hsep F hF
    W ε hε0 hεK' hW R hϱR ν hν hrc ν hν hνl hνK hrl hrc Qb q₂ KQ hKQ hr.read hr.near hr.entry
    (hessianCurlDefect b τ htr hb W) (cH * ε) he0 (isHermitian_hessianCurlDefect b τ htr hb W) hSup
    (by simpa only [zero_mul, add_zero] using HQ ε 0 hε0 hεε₃ le_rfl hB₀.le) t ht0.le ht1 htν
    (HB ε _ hε0 hε' he0 he1) μ hμ hμt (by linarith) (by linarith) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hεε₄ le_rfl hB₄.le)
  have aux : ∀ x X M s e : ℝ, x * (X * M) * s * e = x * X * M * s * e := fun _ _ _ _ _ ↦ by
    ring
  have he₁ : cH * ε ≤ e₀ := he1.trans_eq he₀.symm
  intro T
  refine ⟨key.1, fun c hc f hf Ms hMs x ν' ↦ ?_⟩
  have hk := key.2 c hc f hf Ms hMs x ν'
  have hM0 : 0 ≤ Ms := (norm_nonneg _).trans (hMs (x, ν'))
  refine ⟨hk.1.trans_eq (aux _ _ _ _ _), fun μ' ↦ (hk.2.1 μ').trans_eq (aux _ _ _ _ _),
    hk.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₁ (by positivity))
          (Nat.cast_nonneg _)) (Real.exp_pos _).le) (by positivity)) _) hM0)
      (Real.exp_pos _).le)⟩

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_laplacian_inv_hessianCurlDefect_le`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C C₄ δ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₄ ∧ 0 < δ₀ ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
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
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
          torusDiffMatrix (fun l ↦ 𝒜 (W l)) * (torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ) *ᵥ
          fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C₄ * M₀ * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨C, C₄, δ₀, hC₀', hC₄, hδ₀, H⟩ := exists_laplacian_inv_hessianCurlDefect_le b τ htr hb
      (by omega) ha hΦ hγ
    hε₁ hC (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨εs, ϱs, q₀, νs, hεs, hq₀, H'⟩ := H
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, C₄, δ₀, hC₀', hC₄, hδ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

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

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as in
`gaugeComplementHessian_premises_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`.

**The hypotheses of `exists_laplacian_inv_hessianCurlDefect_sub_le` hold together at a curved
background with a nonzero real multiplier, and its conclusion holds there**: for `L ≥ 3`,
directions `μ₀ < ν₀` and `a > 0`, with the theorem's `C`, `C₄` and rate `δ₀ > 0`, there are a
base `N + 1`, a geometry `Ω` whose domains are the whole torus, a background `W` of `2 × 2`
unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, and a real multiplier `φ`
that vanishes nowhere, such that `T = G⁻¹(Qb) + (Δ' - Ξ)` at the print's averages `Qb` and the
second jets `Ξ` of `φ` is invertible and `T⁻¹` has the value, covariant gradient and Hodge-Laplace
bounds `C M₀ ℓ(x)² e^{-δ₀ D}`, `C M₀ ℓ(x) e^{-δ₀ D}` and `C₄ M₀ e^{-δ₀ D}`. The theorem is applied
at `N = ν_*`, `ϱ = ϱ_*`, `ε = ε_*` and `B_φ = B_*`.

Exercises: (i) premise satisfiability of the reduction, jointly, at one curved background with a
nonzero multiplier at the bound `B_*`; the regime-dependent hypotheses of the class theorem (the
separation, the rate and counting conditions at `ν` and `μ`, the volume, the smallness of `ε`, of
the comparison parameter, of `e` and of the bootstrap, the budget at `t`) are compiled implications
inside the theorem; (iii) non-degeneracy: the curvature and the nonvanishing of the multiplier are
stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0` or `Δ' ≠ 0` at this background. -/
theorem laplacian_inv_hessianCurlDefect_sub_curved_witness
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ C C₄ δ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₄ ∧ 0 < δ₀ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, star (φm c i) = φm c i) ∧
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
      let T := multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L (N + 1) 1)), layerCorner L 1 Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L 1 Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L 1 Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
                (layerCorner L 1 Ω x) c)) ∧
      (∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L 1 Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
          torusDiffMatrix (fun l ↦ 𝒜 (W l)) * (torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ) *ᵥ
          fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C₄ * M₀ * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
            (layerCorner L 1 Ω x) c))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C, C₄, δ₀, hX, hX₄, hY, Bs, εs, ϱs, νs, hBs, hεs, H⟩ :=
    exists_laplacian_inv_hessianCurlDefect_sub_le b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨C, C₄, δ₀, hX, hX₄, hY, νs, Ω, W, φm, hcurv, hφ0, hφr, ?_⟩
  intro Qb Ξ
  exact H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl hW
    Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_laplacian_inv_hessianCurlDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_laplacian_inv_hessianCurlDefect_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_laplacian_inv_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_laplacian_inv_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.laplacian_inv_hessianCurlDefect_sub_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.laplacian_inv_hessianCurlDefect_sub_curved_witness
