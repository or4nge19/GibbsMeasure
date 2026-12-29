/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectSecondJetValue

/-!
# The constrained Green operator and the Ward correction at `Δ_a - Δ^{(2)}`

T. Bałaban, CMP 99 (1985), 389. With `Ξ` the matrix of the second jets of the averages at a small
real multiplier (the print's `Δ^{(2)}` of (3.134), (3.136)) and `T₁ = G⁻¹(Qb) + Δ' - Ξ`, this file
bounds, on the whole torus at CMP 109's average (0.4) and uniformly in the multiplier, the
constrained Green operator
`G̃₁ = (1 - H₁ Qb) T₁⁻¹` and the correction `(A - G̃₁ 𝒲₁) t` on the solutions of `t = s + Θ₁ t`,
`𝒲₁ = (H - Ξ) D G′⁻¹ R`, `Θ₁ = 𝒲₁ᴴ A - 𝒲₁ᴴ G̃₁ 𝒲₁` (the two terms of the columns of the print's
`H₁` of (3.129) through `G₀ = T₁⁻¹`).

* `exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow`: `G̃₁ : X_p → X_{p+2}`.
* `exists_norm_wardCorrection_hessianCurlDefect_sub_le`: the values of `A t` and `G̃₁ 𝒲₁ t`.
* `norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow_curved_witness`: the first at a
  curved background with a nonvanishing real multiplier.

Readings: all links of the torus in the place of a Dirichlet domain (p. 417); the plaquette bound
in the place of (3.35); the averages are those of CMP 109 (0.4) in the place of `Q_j(U)` of (3.15)
(CMP 109, p. 253) and `Ξ` reads `C^{(2)}_j` of (3.136);
the multiplier is any real one with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, `B_φ ≤ B_*`.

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

/-- The smallness of the contraction at `H - Ξ`: the bound
`C₁ x + C₂ x² X + C₅ e' (1 + x X + e' X)`, `e' = Y C y`, is at most `1 / 2` for small `x, y ≥ 0`. -/
theorem exists_pos_forall_add_mul_sq_mul_add_le_half {C₁ C₂ C₅ X Y C : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hC₅ : 0 ≤ C₅) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C) :
    ∃ e₁ e₂ : ℝ, 0 < e₁ ∧ 0 < e₂ ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ e₁ → 0 ≤ y → y ≤ e₂ →
      C₁ * x + C₂ * x ^ 2 * X + C₅ * (Y * (C * y)) * (1 + x * X + Y * (C * y) * X) ≤ 1 / 2 := by
  refine ⟨min 1 (1 / (4 * (C₁ + C₂ * X + 1))),
    1 / (4 * ((Y * C + 1) * (C₅ * (1 + 2 * X) + 1))), lt_min one_pos (by positivity),
    by positivity, fun x y hx0 hx hy0 hy ↦ ?_⟩
  have hx1 : x ≤ 1 := hx.trans (min_le_left _ _)
  have hxa : x * (4 * (C₁ + C₂ * X + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hx.trans (min_le_right _ _))
  have hyb : y * (4 * ((Y * C + 1) * (C₅ * (1 + 2 * X) + 1))) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 hy
  have hay : Y * (C * y) ≤ (Y * C + 1) * y := by
    rw [show Y * (C * y) = Y * C * y by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hy0
  have ha1 : Y * (C * y) ≤ 1 :=
    calc Y * (C * y) ≤ (Y * C + 1) * y := hay
      _ ≤ (Y * C + 1) * y * (4 * (C₅ * (1 + 2 * X) + 1)) :=
          le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg hC₅ hX])
      _ = y * (4 * ((Y * C + 1) * (C₅ * (1 + 2 * X) + 1))) := by ring
      _ ≤ 1 := hyb
  have h1 : 1 + x * X + Y * (C * y) * X ≤ 1 + 2 * X := by
    have h2 := mul_le_mul_of_nonneg_right hx1 hX
    have h3 := mul_le_mul_of_nonneg_right ha1 hX
    linarith
  have hb : C₅ * (Y * (C * y)) * (1 + x * X + Y * (C * y) * X) ≤ 1 / 4 :=
    calc C₅ * (Y * (C * y)) * (1 + x * X + Y * (C * y) * X)
        ≤ C₅ * (Y * (C * y)) * (1 + 2 * X) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Y * (C * y) * (C₅ * (1 + 2 * X)) := by ring
      _ ≤ (Y * C + 1) * y * (C₅ * (1 + 2 * X) + 1) :=
          mul_le_mul hay (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)
      _ = y * (4 * ((Y * C + 1) * (C₅ * (1 + 2 * X) + 1))) / 4 := by ring
      _ ≤ 1 / 4 := div_le_div_of_nonneg_right hyb (by norm_num)
  have h2 : C₂ * x ^ 2 * X ≤ C₂ * x * X :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one hx0 hx1 two_ne_zero) hC₂) hX
  have hc : C₁ * x + C₂ * x ^ 2 * X ≤ 1 / 4 :=
    calc C₁ * x + C₂ * x ^ 2 * X ≤ C₁ * x + C₂ * x * X + x := by linarith
      _ = x * (4 * (C₁ + C₂ * X + 1)) / 4 := by ring
      _ ≤ 1 / 4 := div_le_div_of_nonneg_right hxa (by norm_num)
  linarith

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
/-- **`G̃₁ = (1 - H₁ Qb) T₁⁻¹ : X_p → X_{p+2}` on the whole torus**, `T₁ = G⁻¹(Qb) + Δ' - Ξ`,
`|p| ≤ 3`: for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are
`C ≥ 0`, `B_* > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry,
the separation, the background and the multiplier, with
`‖(G̃₁ f)(x, ν)‖ ≤ C L^{|p|} B ℓ(x)^{p+2} e^{-(μ/256) D(r(x), c)}` for every source with
`‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`, `r₁ ≥ μ / 256`, at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, and every real multiplier with `B_φ ≤ B_*`. -/
theorem exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < Bs ∧ 0 < εs ∧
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
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ‖euclideanField (fun b' ↦ (((1 - constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
          (Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          Qb.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ f)
          ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
        C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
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
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, K₀', c_g', c_K', lam', lamK', ϱK', εK',
    hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, hϱK1, hεK, hK₀', hcg', hcK', hlam', hlamK', -, hεK',
    H⟩ := hΦ.exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁', hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ hqr
  obtain ⟨KQ, _CΞ', hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεc : 0 < min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) :=
    lt_min (lt_min (lt_min hεK hεK') hα₁) (lt_min hα₂ (lt_min hε₃ hε₅))
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4))
    (ε₀ := min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)))
    (e₀ := cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    hP (by positivity) (by positivity) (by positivity) hκν
  have hR := HR _ hεc.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCad ha
    hq₂.le (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2)
      (4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity))),
    fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκμ16 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 2)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * L + 2 * Fintype.card ι))
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := Real.rpow_nonneg (Nat.cast_nonneg L) _
  obtain ⟨X₀, hX₀d⟩ : ∃ X₀ : ℝ, X₀ = 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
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
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) := ⟨_, rfl⟩
  have hX₀ : 0 ≤ X₀ := by
    rw [hX₀d]
    positivity
  have hQ₀ : 0 ≤ KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      Fintype.card ι)) := mul_nonneg hKQ (Real.exp_pos _).le
  have hY₀ : 0 ≤ Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^
      Fintype.card ι * KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) :
        ℝ) + 1) * L + Fintype.card ι)) := by
    positivity
  have h2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ16
  have hκμ32 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 4 / 2)
  have h4 : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hκμ32
  have h64 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 64)
  refine ⟨(X₀ + X₀ * layerSumConst (Fintype.card ι) L (μ / 8) *
      (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      (Fintype.card ι * (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) ^ Fintype.card ι *
        KQ * (L : ℝ) ^ 2 * Real.exp (μ / 4 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) *
          L + Fintype.card ι))) * X₀ * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (μ / 8 / 4 / 2))) *
      layerSumConst (Fintype.card ι) L (μ / 8 / 64),
    min B₀ B₄, min (min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅))) ε₄,
    max (max (max ϱK ϱK') (max ϱν (max ϱ₂ ϱ₃)))
      (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
          (2 * Fintype.card ι * ((L : ℝ) + 2) + 3))
        (max (max (4 * Fintype.card ι * (L : ℝ)) (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L))
          (max (max (1 + 4 * Fintype.card ι * Real.log L / (t / 2))
              (1 + 16 * Fintype.card ι * Real.log L / μ))
            (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))
                (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2)))
              (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
                  min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
                (max (1 + 2 * 8 * Real.log L / (μ / 4))
                  (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
                    (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
                      (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64)))))))))),
    max (max ν₀ ν₁') (max ν₂ (12 * L + 16 * Fintype.card ι + 16)), ?_, lt_min hB₀ hB₄,
    lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs' hW Qb hQb φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ
    p hp c f B r₁ hr₁ hf x ν₁ ↦ ?_⟩
  · have hcs2 : 0 ≤ 2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
      mul_nonneg (mul_nonneg (by norm_num) hcs.le) hLp
    exact mul_nonneg (add_nonneg hX₀ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hX₀ hκμ8) hQ₀) hcs2)
        (sq_nonneg _)) h2) hY₀) hX₀) (sq_nonneg _)) h4)) h64
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱK'⟩, hϱν, hϱ₂, hϱ₃⟩, ⟨hϱR, hϱA⟩, ⟨hϱA₂, hϱA₃⟩, ⟨hϱ', hϱμ⟩, ⟨hϱ8, hϱH⟩,
    hϱS, hϱ8θ, ⟨hϱG, hϱGc⟩, hϱ3, hϱ64⟩ := hϱ
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := hN
  have hϱ1 : 1 < ϱ := hϱK1.trans_le hϱK
  have hε' : ε ≤ min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK1 : ε ≤ εK := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hεK2 : ε ≤ εK' := hε'.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hεα₁ : ε ≤ α₁ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ :=
    hε'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  have hBφB₀ : Bφ ≤ B₀ := hBφs.trans (min_le_left _ _)
  have hBφB₄ : Bφ ≤ B₄ := hBφs.trans (min_le_right _ _)
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ (by norm_num)) hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hθG' : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱG).trans_eq
      (by ring)
  have hcG' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos (div_pos hμ (by norm_num)) (by norm_num)) (by norm_num)) hϱGc
  have h3θ' : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos (div_pos hμ (by norm_num))
      (by norm_num)) hϱ1 hϱ3).trans_eq (by ring)
  have h64' := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ (by norm_num)) (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min (min εK εK') α₁) (min α₂ (min ε₃ ε₅)) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hε' hcH) (mul_le_mul_of_nonneg_left hBφB₀ hCΞ)
  have key := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hV.2.2.2 hϱK' (by linarith only [hϱA]) hϱA₂ hϱA₃
    hsep contourFamily isContourChoice_contourFamily W ε hε0 hεK1 hεK2 hW
    (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν (hνl.trans (min_le_left _ _))
    (hνK.trans (min_le_left _ _)) hrl (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hrc Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W - Ξ) (cH * ε + CΞ * Bφ) he0 He.1 He.2
    ((HQ ε Bφ hε0 hεε₃ hBφ0 hBφB₀).trans (min_le_left _ _))
    ((HQ ε Bφ hε0 hεε₃ hBφ0 hBφB₀).trans (min_le_right _ _)) t ht0.le ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε _ hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε _ hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε Bφ hε0 hεε₄ hBφ0 hBφB₄) hcond8 _ _ rfl rfl hHc.1 (t / 2) (half_pos ht0)
    (by linarith only []) hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (hcH8.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_min le_rfl hμ8C) (by norm_num)) (by norm_num))
      (by linarith only [hϱ1])))
    (by rw [hrH]; exact hθG') (by rw [hrH]; exact hcG') (by rw [hrH]; exact h3θ')
    (by rw [hrH]; exact h64')
  have hB0 : 0 ≤ B := by
    have h1 := (norm_nonneg _).trans (hf x ν₁)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h1 (Real.exp_pos _))
      (zpow_pos (layerScale_pos (k := k) (Ω := Ω) (by omega) x) _)
  subst hX₀d
  exact le_of_le_of_constrainedGreen_rate_eq (layerSumConst (Fintype.card ι) L) hrH hHc.2.2
    hX₀ hκμ8 hQ₀ hLp (sq_nonneg _) h2 hY₀ h4 (pow_nonneg (Nat.cast_nonneg L) _) h64 hB0
    (zpow_nonneg (layerScale_pos (k := k) (Ω := Ω) (by omega) x).le _)
    (key.2 p hp c f B r₁ ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans hr₁)
      hf x ν₁).2.1

open scoped Matrix.Norms.L2Operator in
/-- **The correction `(A - G̃₁ 𝒲₁) t` on the whole torus, at every power `p` of the scale**: for
`L ≥ 3`, `a > 0` and every integer `p` with `|p - 1| ≤ 3` there is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are `C₃, C₄, C₅ ≥ 0`, `B_* > 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound
before the volume, the depth, the geometry, the separation, the background and the multiplier,
such that at every background with `‖W(∂P) - 1‖ ≤ ε ℓ(P)⁻²`, `ε ≤ ε_*`, current at most
`ε_J ℓ⁻³`, `ε_J ≤ ε_J*`, and real multiplier with `B_φ ≤ B_*`, every solution of `t = s + Θ₁ t`
with `‖s(y)‖ ≤ A' ℓ(y)^p e^{-(μ/256) D(y, c₀)}` has
`‖(A t)(x, ν)‖ ≤ C₃ A' ℓ(x)^{p+1} e^{-(μ/256) D(x, c₀)}` and
`‖(G̃₁ 𝒲₁ t)(x, ν)‖ ≤ (C₄ ε_J + C₅ B_φ) A' ℓ(x)^{p+1} e^{-(μ/256) D(x, c₀)}`. Proof:
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub` at `p`,
`R = 2 (d + 1) L`, with the bound of `G̃₁` of
`exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow` at `p - 1` and `Ξ` Hermitian
in the sup form by conclusions (5), (6) of `exists_towerLevelLineSum_rows_of_plaquette`. -/
theorem exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₃ C₄ C₅ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 < Bs ∧ 0 < εs ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ) *
                            torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ)
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
            C₃ * A' * layerScale L k Ω x ^ (p + 1) * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
          ‖euclideanField (fun l' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                  (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                  (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
            fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                    ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            (C₄ * εJ + C₅ * Bφ) * A' * layerScale L k Ω x ^ (p + 1) *
              Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_sub_sub b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha
    (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (Nat.cast_nonneg _) p).elim
    fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun C₅ h ↦
      h.elim fun lam₀ h ↦ h.elim fun ϱ₀ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₀ h4 ↦ ?_
  have hC₁ := h4.1
  have hC₂ := h4.2.1
  have hC₃ := h4.2.2.1
  have hC₄ := h4.2.2.2.1
  have hC₅ := h4.2.2.2.2.1
  have hlam₀ := h4.2.2.2.2.2.1
  have hε₂ := h4.2.2.2.2.2.2.1
  have H4 := h4.2.2.2.2.2.2.2
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  obtain ⟨μ₃, hμ₃, H3⟩ :=
    exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow b τ htr hb
      (ι := ι) (κ := κ) hL ha
  refine ⟨min μ₃ (256 * lam₀), lt_min hμ₃ (by positivity), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C, Bs₃, εs₃, ϱs₃, νs₃, hC0, hBs₃, hεs₃, H3'⟩ :=
    H3 μ hμ (hμ₀.trans (min_le_left _ _))
  have hμl : μ / 8 / 32 ≤ lam₀ := by linarith only [hμ₀.trans (min_le_right _ _)]
  have hCG : 0 ≤ C * (L : ℝ) ^ (p - 1).natAbs :=
    mul_nonneg hC0 (pow_nonneg (Nat.cast_nonneg L) _)
  have hX : 0 ≤ Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ (p - 1).natAbs) := mul_nonneg (Real.exp_pos _).le hCG
  obtain ⟨eJ, eB, heJ, heB, HJ⟩ := exists_pos_forall_add_mul_sq_mul_add_le_half hC₁ hC₂ hC₅ hX
    (Real.exp_pos (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))).le hCΞ
  refine ⟨2 * C₃, 2 * Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ (p - 1).natAbs) * C₄,
    2 * Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (C * (L : ℝ) ^ (p - 1).natAbs) * C₅ *
      Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) * CΞ,
    min Bs₃ eB, min ε₂ (min εs₃ α₁), eJ, max ϱ₀ (max ϱs₃ ϱ₂), max ν₀ (max νs₃ ν₁),
    mul_nonneg (by norm_num) hC₃,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCG) hC₄,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.exp_pos _).le) hCG) hC₅) (Real.exp_pos _).le) hCΞ,
    lt_min hBs₃ heB, lt_min hε₂ (lt_min hεs₃ hα₁), heJ,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb φm Bφ hBφ0 hBφs
      hφ hφr Ξ hΞ c₀ u s A' hu hs x ν ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hϱ)
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right
      (hεs.trans ((min_le_right _ _).trans (min_le_right _ _))) (sq_nonneg _))
  subst hΞ
  have Hc := H7q N K k Ω hgeom hkK ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) ϱ
    ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)) hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  have key := H4 N K k Ω hgeom hkK (Nat.zero_le _) ((le_max_left _ _).trans hN) hsep₀
    univ.toList (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ hJ c₀ _
    (C * (L : ℝ) ^ (p - 1).natAbs) (μ / 8 / 32) hCG
    (div_nonneg (div_nonneg hμ.le (by norm_num)) (by norm_num)) hμl
    (fun f B r₁ hr₁ hf x' ν' ↦ H3' N K k Ω hgeom hkK
      ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) ϱ
      ((le_max_left _ _).trans ((le_max_right _ _).trans hϱ)) hsep W ε hε0
      (hεs.trans ((min_le_right _ _).trans (min_le_left _ _))) hW Qb hQb φm Bφ hBφ0
      (hBφs.trans (min_le_left _ _)) hφ hφr _ rfl (p - 1) hp c₀ f B r₁ hr₁ hf
      x' ν')
    _ (CΞ * Bφ) (Hc.2.2.2.2.2 φm hφr) (mul_nonneg hCΞ hBφ0) (Hc.2.2.2.2.1 φm Bφ hBφ0 hφ)
    (HJ εJ Bφ hεJ hεJs hBφ0 (hBφs.trans (min_le_right _ _))) u s A' hu hs
  have hk := key.2 x ν
  refine ⟨hk.1.trans_eq ?_, hk.2.trans_eq ?_⟩
  · ring
  · rw [show p - 1 + 2 = p + 1 by ring]
    ring

open scoped Matrix.Norms.L2Operator in
/-- **The correction `(A - G̃₁ 𝒲₁) t` on the whole torus**: for `L ≥ 3` and `a > 0` there is
`μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C₃, C₄, C₅ ≥ 0`, `B_* > 0`, `ε_* > 0`,
`ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the
background and the multiplier, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`ε ≤ ε_*`, current at most `ε_J ℓ⁻³`, `ε_J ≤ ε_J*`, and real multiplier with `B_φ ≤ B_*`, every
solution of `t = s + Θ₁ t` with `‖s(y)‖ ≤ A' ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}` has
`‖(A t)(x, ν)‖ ≤ C₃ A' e^{-(μ/256) D(x, c₀)}` and
`‖(G̃₁ 𝒲₁ t)(x, ν)‖ ≤ (C₄ ε_J + C₅ B_φ) A' e^{-(μ/256) D(x, c₀)}`: the case `p = -1` of
`exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow`. -/
theorem exists_norm_wardCorrection_hessianCurlDefect_sub_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₃ C₄ C₅ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 < Bs ∧ 0 < εs ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ) *
                            torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                (((torusHessianMatrix b τᵣ W - Ξ)
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
            C₃ * A' * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
          ‖euclideanField (fun l' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                  (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                  (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                  (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
            fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                  (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦ u y.1)
                    ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
            (C₄ * εJ + C₅ * Bφ) * A' * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨μ₀, hμ₀, H⟩ := exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj (-1) (by decide)
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ₀ ↦ ?_⟩
  obtain ⟨C₃, C₄, C₅, Bs, εs, εJs, ϱs, νs, hC₃, hC₄, hC₅, hBs, hεs, hεJs, H'⟩ := H μ hμ hμμ₀
  refine ⟨C₃, C₄, C₅, Bs, εs, εJs, ϱs, νs, hC₃, hC₄, hC₅, hBs, hεs, hεJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεε hW εJ hεJ hεJε hJ Qb hQb φm Bφ hBφ0 hBφs
      hφ hφr Ξ hΞ c₀ u s A' hu hs x ν ↦ ?_⟩
  have hk := H' N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεε hW εJ hεJ hεJε hJ Qb hQb φm Bφ hBφ0
    hBφs hφ hφr Ξ hΞ c₀ u s A' hu hs x ν
  refine ⟨hk.1.trans_eq ?_, hk.2.trans_eq ?_⟩ <;>
    rw [show ((-1 : ℤ) + 1) = 0 by norm_num, zpow_zero, mul_one]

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

/-- **The hypotheses of `exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow` hold
together at a curved background with a nonvanishing real multiplier, and its conclusion holds
there**, at `2 × 2` complex matrices, depth `K = k = 1`, the data of
`towerLevelLineSum_rows_of_plaquette_witness` at the theorem's `ε_*` and `B_*`, the rate `μ = μ₀`.

Exercises: (i) premise satisfiability, jointly; the regime-dependent hypotheses are compiled
implications inside the theorem; (iii) the curvature, a coarse bond and the nonvanishing multiplier
are stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0`, a lower bound of `G̃₁ f`. -/
theorem norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow_curved_witness
    [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∃ (N : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧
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
      ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L (N + 1) 1))
        (f : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → ℂ) (B r₁ : ℝ),
        r₀ / 8 / 32 ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L (N + 1) 1)) (ν₂ : ι),
          ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
            B * layerScale L 1 Ω z ^ p *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω z) c))) →
        ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν₁ : ι),
        ‖euclideanField (fun b' ↦ (((1 - constrainedMinimizer
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
            (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω
                (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ f)
            ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L 1 Ω x ^ (p + 2) *
            Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x) c))) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨r₀, hr₀, H⟩ :=
    exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨C, Bs, εs, ϱs, νs, hC, hBs, hεs, H'⟩ := H r₀ hr₀ le_rfl
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, hne, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν νs hεs hBs
  refine ⟨r₀, C, hr₀, hC, νs, Ω, W, φm, hcurv, hne, hφ0, hφr, ?_⟩
  intro Qb Ξ p hp c f B r₁ hr₁ hf x ν₁
  exact H' (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W εs hεs.le le_rfl
    hW Qb rfl φm Bs hBs.le le_rfl hφ hφr Ξ rfl p hp c f B r₁ hr₁ hf x ν₁

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_pos_forall_add_mul_sq_mul_add_le_half'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_forall_add_mul_sq_mul_add_le_half

/-- info:
'LatticeGauge.Multiscale.exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_sub_le

/-- info:
'LatticeGauge.Multiscale.norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_constrainedGreen_mulVec_hessianCurlDefect_sub_le_zpow_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_wardCorrection_hessianCurlDefect_sub_le_zpow
