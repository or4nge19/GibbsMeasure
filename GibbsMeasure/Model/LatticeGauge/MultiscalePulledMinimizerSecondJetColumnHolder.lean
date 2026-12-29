/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumnHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleMinimizerSecondJetHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradientSecondJet

/-!
# The transported Hölder bound of the cut covariant differences of `G̃₁` and of `G̃₁ 𝒲₁ u`

T. Bałaban, CMP 99 (1985), 389. The columns of the print's `H₁` ((3.129)) are the density kernel
of `T₁ = Δ_a - Δ^{(2)}` plus the correction `A u - G̃₁ 𝒲₁ u`, `G̃₁ = (1 - H Qb) T₁⁻¹`, on a
solution of `u = s₁ + Θ₁ u`. This file gives the transported Hölder norm (3.40) (p. 397) of the
cut covariant differences of `G̃₁ f` and of the term `G̃₁ 𝒲₁ u`, in the weights of the third entry
of (3.133) (p. 422), with one constant for all `0 ≤ β ≤ β₀ < 1`.

* `exists_norm_pathHolonomy_grad_constrainedGreen_sub_cell_le_of_le`: on a
  source in one cell;
* `exists_norm_pathHolonomy_grad_constrainedGreen_sub_le_zpow_of_le`: on a
  source in `X_p`;
* `exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le`: the term `G̃₁ 𝒲₁ u`
  on the solutions of `u = s₁ + Θ₁ u`, from the value of `s₁` alone; its joint witness is in
  `MultiscalePulledMinimizerSecondJetColumnHolderWitness`.

Readings as in `MultiscalePulledMinimizerSecondJetValue`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40)–(3.43), pp. 397–398, (3.111)–(3.138), pp. 417–423.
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
/-- **The transported Hölder bound of the cut covariant differences of `G̃₁ f`,
`G̃₁ = (1 - H Qb) T₁⁻¹`, `T₁ = Δ_a - Δ^{(2)}`, on a source in one cell, with one constant for all
`0 ≤ β ≤ β₀ < 1`, uniformly in the multiplier** (the twin at `H - Ξ` of
`exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le`):
`‖P_w (ζ D_{μ'} (G̃₁ f)_ν)(x_w) - (ζ D_{μ'} (G̃₁ f)_ν)(x)‖ ≤
C(β₀) (Z_β + Z) ℓ(y)^{1-β} |w|^β M₀ e^{-λ D(y, c)}`. Proof:
`norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells` at `G = T₁⁻¹` with
`exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le`,
`exists_laplacian_inv_hessianCurlDefect_sub_le` and
`exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le`. -/
theorem exists_norm_pathHolonomy_grad_constrainedGreen_sub_cell_le_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam ∧ 0 < Bs ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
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
                fun s ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
                  ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := by
  refine (exists_norm_pathHolonomy_covariantDiff_inv_hessianCurlDefect_sub_le_of_le b τ htr hb
    (ι := ι) (κ := κ) hL ha R).elim fun Cf₁ h ↦ h.elim fun δ₁ h ↦ h.elim fun Bs₁ h ↦
      h.elim fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H1 ↦ ?_
  refine (exists_laplacian_inv_hessianCurlDefect_sub_le b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun C₂ h ↦ h.elim fun _ h ↦ h.elim fun δ₂ h2 ↦ ?_
  refine h2.2.2.2.elim fun Bs₂ h ↦ h.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H2 ↦ ?_
  refine (exists_norm_pathHolonomy_grad_constrainedMinimizer_mul_sub_le_of_le b τ htr hb
    (ι := ι) (κ := κ) hL ha R).elim fun Cf₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun Bs₃ h ↦
      h.elim fun εs₃ h ↦ h.elim fun ϱs₃ h ↦ h.elim fun νs₃ H3 ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    one_pos).elim fun KQ h ↦ h.elim fun _ h7 ↦ ?_
  refine (h7.2.2 1 one_pos).elim fun α₇ h ↦ h.elim fun ϱ₇ h ↦ h.elim fun ν₇ H7 ↦ ?_
  have hδ₁ := H1.1
  have hC₂ := h2.1
  have hδ₂ := h2.2.2.1
  have hlam₃ := H3.1
  have hKQ := h7.1
  have hσ : 0 < min (min lam₃ δ₂) δ₁ := lt_min (lt_min hlam₃ hδ₂) hδ₁
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hXd : 0 ≤ 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlg) hσ.le
  have hX1 : 0 ≤ 8 * Real.log L / min (min lam₃ δ₂) δ₁ :=
    div_nonneg (mul_nonneg (by norm_num) hlg) hσ.le
  have hAQ : 0 ≤ Fintype.card ι * (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) ^
      Fintype.card ι * KQ * (L : ℝ) ^ 2 *
      Real.exp (δ₂ * (((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L + Fintype.card ι)) := by
    positivity
  have hK : 0 ≤ 2 * (Fintype.card ι : ℝ) *
      layerSumConst (Fintype.card ι) L (min (min lam₃ δ₂) δ₁ / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (layerSumConst_nonneg _ _ _)
  refine ⟨fun β ↦ Cf₁ β * Real.exp (min (min lam₃ δ₂) δ₁ / 4 * Fintype.card ι) +
      Cf₃ β * (Fintype.card ι * (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) ^
        Fintype.card ι * KQ * (L : ℝ) ^ 2 *
        Real.exp (δ₂ * (((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L +
          Fintype.card ι))) * C₂ * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min (min lam₃ δ₂) δ₁ / 2)),
    min (min lam₃ δ₂) δ₁ / 4, min (min Bs₁ Bs₂) Bs₃, min (min εs₁ εs₂) (min εs₃ α₇),
    max (max (max ϱs₁ ϱs₂) (max ϱs₃ ϱ₇))
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ +
          8 * Real.log L / min (min lam₃ δ₂) δ₁)),
    max (max νs₁ νs₂) (max νs₃ ν₇), div_pos hσ (by norm_num),
    lt_min (lt_min H1.2.1 H2.1) H3.2.1,
    lt_min (lt_min H1.2.2.1 H2.2.1) (lt_min H3.2.2.1 H7.1), fun β hβ0 hβ1 ↦
      add_nonneg (mul_nonneg (H1.2.2.2.1 β hβ0 hβ1) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (H3.2.2.2.1 β hβ0 hβ1) hAQ) hC₂)
          (sq_nonneg _)) hK),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  intro T c hc f hf M₀ hM β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hB₁ : Bφ ≤ Bs₁ := hBφ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hB₂ : Bφ ≤ Bs₂ := hBφ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hB₃ : Bφ ≤ Bs₃ := hBφ.trans (min_le_right _ _)
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hϱ₁ : ϱs₁ ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱs₂ ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱ₃ : ϱs₃ ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱ₇ : ϱ₇ ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱR : 2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱr : 2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ +
      8 * Real.log L / min (min lam₃ δ₂) δ₁ ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hN₁ : νs₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂ : νs₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN₃ : νs₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₇ : ν₇ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hε₁ : ε ≤ εs₁ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε ≤ εs₂ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₃ : ε ≤ εs₃ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₇ : ε ≤ α₇ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ1 : 1 < ϱ := by linarith only [hϱr, hXd, hX1]
  have hpos1 : (0 : ℝ) < ϱ - 1 := by linarith only [hϱ1]
  have h8a : 8 * Real.log L / min (min lam₃ δ₂) δ₁ ≤ ϱ - 1 := by linarith only [hϱr, hXd]
  have h8d : 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ ≤ ϱ - 1 := by
    linarith only [hϱr, hX1]
  have hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min (min lam₃ δ₂) δ₁ := by
    rw [← mul_div_assoc, div_le_iff₀ hpos1]
    exact (div_le_iff₀' hσ).1 h8a
  have hcond : 2 * Fintype.card ι * Real.log L ≤ min (min lam₃ δ₂) δ₁ / 2 / 2 * (ϱ - 1) := by
    have h := (div_le_iff₀' hσ).1 h8d
    calc 2 * (Fintype.card ι : ℝ) * Real.log L = 8 * Fintype.card ι * Real.log L / 4 := by ring
      _ ≤ min (min lam₃ δ₂) δ₁ * (ϱ - 1) / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = min (min lam₃ δ₂) δ₁ / 2 / 2 * (ϱ - 1) := by ring
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₇ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hε₇ (sq_nonneg _))
  have Hc := H7.2 N K k Ω hgeom hkK hN₇ ϱ hϱ₇ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have HT1 := (H1.2.2.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW Qb hQb φm Bφ hBφ0 hB₁
    hφ hφr Ξ hΞ).2 c hc f hf M₀ hM β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have HT2 := (H2.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW Qb hQb φm Bφ hBφ0 hB₂ hφ
    hφr Ξ hΞ).2 c hc f hf M₀ hM
  have HT3 := H3.2.2.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb φm Bφ hBφ0 hB₃
    hφ hφr Ξ hΞ
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  exact norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells hgeom hϱ1 hsep hϱR
    (fun l ↦ 𝒜 (W l)) T⁻¹ Qb hKQ Hc.1 Hc.2.2.1
    (constrainedMinimizer T⁻¹ (Qb.submatrix id Subtype.val)) ζ ν μ' x w y c f (β := β) hC₂
    (H1.2.2.2.1 β₀ hβ₀0 hβ₀1) (H3.2.2.2.1 β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ) hM₀
    (fun z ν' ↦ (HT2 z ν').1) HT1
    (fun u g hg ↦ HT3 u g hg β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w) hσ
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _) hθ hcond

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder bound of the cut covariant differences of `G̃₁ s` at a source `s` of
`X_p`, with one constant for all `0 ≤ β ≤ β₀ < 1`, uniformly in the multiplier** (the twin at
`H - Ξ` of `exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le`):
`≤ C(β₀) (Z_β + Z) ℓ(y)^{1-β} |w|^β A' ℓ(y)^p e^{-λ D(y, c₀)}` for
`‖s(z)‖ ≤ A' ℓ(z)^p e^{-λ D(z, c₀)}` and `0 ≤ λ ≤ λ₀`. Proof: the cell form
`exists_norm_pathHolonomy_grad_constrainedGreen_sub_cell_le_of_le` summed
over the cells (`norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow`). -/
theorem exists_norm_pathHolonomy_grad_constrainedGreen_sub_le_zpow_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < Bs ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r q ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨q.1.1, q.1.2⟩, q.2) :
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
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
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
                fun q ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ s)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ s)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlg0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  refine (exists_norm_pathHolonomy_grad_constrainedGreen_sub_cell_le_of_le b
    τ htr hb (ι := ι) (κ := κ) hL ha R).elim fun Cf₁ h ↦ h.elim fun δ₀ h ↦ h.elim fun Bs h ↦
      h.elim fun εs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  have hδ₀ := H.1
  have ha₁ : 0 ≤ 2 * (p.natAbs : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hlg0) hδ₀.le
  have ha₂ : 0 ≤ 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hlg0) hδ₀.le
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = Fintype.card ι * (Cf₁ β *
      (L : ℝ) ^ p.natAbs * Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4)) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, δ₀ / 4, Bs, εs,
    max ϱs (2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀), νs, div_pos hδ₀ (by norm_num), H.2.1,
    H.2.2.1, fun β hβ0 hβ1 ↦ ?_, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb φm Bφ
      hBφ0 hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (H.2.2.2.1 β hβ0 hβ1)
      (pow_nonneg hL0 _)) (Real.exp_pos _).le) (layerSumConst_nonneg _ _ _))
  intro T lam hlam0 hlam c₀ s A' hs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hϱs : ϱs ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : 2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2, ha₁, ha₂]
  have HT := H.2.2.2.2 N K k Ω hgeom hkK hN ϱ hϱs hsep W ε hε0 hε hW Qb hQb φm Bφ hBφ0 hBφ hφ
    hφr Ξ hΞ
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  have hA' : 0 ≤ A' := by
    have h0 := (norm_nonneg _).trans (hs 0 (Classical.arbitrary ι))
    have h1 : 0 < layerScale L k Ω 0 ^ p := zpow_pos (layerScale_pos hgeom.one_le 0) p
    exact (mul_nonneg_iff_of_pos_right h1).1
      ((mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0)
  let V : ((((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ) :=
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ι → ZMod (towerSize L N K) ↦ (z, μ')) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).mulVecLin ∘ₗ
          LinearMap.funLeft ℂ ℂ (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩ :
              BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) ∘ₗ
            ((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹).mulVecLin ∘ₗ
              LinearMap.funLeft ℂ ℂ
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
                  ((ι → ZMod (towerSize L N K)) × ι) × κ)
  have hK : 0 ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β :=
    mul_nonneg (mul_nonneg (mul_nonneg (H.2.2.2.1 β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ))
      (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcell : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
      (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) → (∀ q, ‖euclideanField f q‖ ≤ m₀) →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              V f (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • V f x‖ ≤
          Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) *
            m₀ := by
    intro c hc f m₀ hf hm
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm (0, Classical.arbitrary ι))
    have Hc := HT c hc (fun b ↦ f b.1) (fun i hi ↦ hf i.1 hi) m₀ (fun q ↦ hm q) β₀ β hβ0
      hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
    have hconv : Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) ≤
        Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (infLayerDist_cellSites_le hc y)
        hδ₀.le))
    calc _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := Hc
      _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
          Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) :=
        mul_le_mul_of_nonneg_left hconv (mul_nonneg hK hm0)
      _ = _ := by ring
  have hsum : 2 * (Fintype.card ι : ℝ) * Real.log L ≤ δ₀ / 4 / 2 * (ϱ - 1) := by
    have h1 : 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by
      linarith only [hϱ2, ha₁]
    have e : δ₀ / 4 / 2 * (16 * (Fintype.card ι : ℝ) * Real.log L / δ₀) =
        2 * (Fintype.card ι : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 (by linarith only [hδ₀])
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ₀ - lam - δ₀ / 4) * (ϱ - 1) := by
    have h1 : 2 * (p.natAbs : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith only [hϱ2, ha₂]
    have e : δ₀ / 2 * (2 * (p.natAbs : ℝ) * Real.log L / δ₀) =
        (p.natAbs : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact (mul_le_mul_of_nonneg_left h1 (by linarith only [hδ₀])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hlam]) (by linarith only [hϱ1]))
  have key := norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow hgeom hsep hϱ1 V
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
      (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ζ x
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) y hK hcell p hlam0
    (b := δ₀ / 4) (div_pos hδ₀ (by norm_num)) hrate hsum c₀
    (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) hA' hs
  refine key.trans ?_
  have hex : Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hlam]) hd)
  have hY : 0 ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
      (w.length : ℝ) ^ β * (L : ℝ) ^ p.natAbs *
      layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) :=
    mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
      (pow_nonneg hL0 _)) (layerSumConst_nonneg _ _ _)) hA') (zpow_nonneg hℓ.le p))
      (Real.exp_pos _).le)
  rw [hCf β₀]
  calc _ = (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hex hY
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder bound of the cut covariant differences of the term `G̃₁ 𝒲₁ u` of the
correction on the solutions of `u = s + Θ₁ u`, with one constant for all `0 ≤ β ≤ β₀ < 1`** (the
Hölder form of the second conjunct of `exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le`,
read from the value of `s` alone):
`‖P_w (ζ D_{μ'} (G̃₁ 𝒲₁ u)_ν)(x_w) - (ζ D_{μ'} (G̃₁ 𝒲₁ u)_ν)(x)‖ ≤
(C₄(β₀) ε_J + C₅(β₀) B_φ) (Z_β + Z) ℓ(y)^{1-β} |w|^β A' ℓ(y)⁻² e^{-(μ/256) D(y, c₀)}`. Proof: the
value of `u` (`exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub`),
`𝒲₁ u = 𝒲 u - Ξ (A u)` by `exists_norm_gaugeDefect_zpow_le_of_plaquette` and the sup form of `Ξ`
on the value of `A u` (`exists_norm_wardCorrection_hessianCurlDefect_sub_le`), as the source of
`exists_norm_pathHolonomy_grad_constrainedGreen_sub_le_zpow_of_le` at
`p = -2`. -/
theorem exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le [Nonempty ι]
    [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₄ C₅ : ℝ → ℝ, ∃ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ,
      (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ C₄ β ∧ 0 ≤ C₅ β) ∧ 0 < Bs ∧ 0 < εs ∧ 0 < εJs ∧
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
        ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
        ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
          0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
          (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
          (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
            layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
        ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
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
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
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
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          (C₄ β₀ * εJ + C₅ β₀ * Bφ) * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
            (w.length : ℝ) ^ β * (A' * layerScale L k Ω y ^ (-2 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  refine (exists_norm_pathHolonomy_sub_le_of_eq_add_hessianCurlDefect_sub b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj (β₀ := 1 / 2) (by norm_num)).elim fun μ₁ h₁ ↦ ?_
  refine (exists_norm_wardCorrection_hessianCurlDefect_sub_le b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₂ h₂ ↦ ?_
  obtain ⟨Cf, lamg, Bs₃, εs₃, ϱs₃, νs₃, hlamg, hBs₃, hεs₃, hCf, H₃⟩ :=
    exists_norm_pathHolonomy_grad_constrainedGreen_sub_le_zpow_of_le b τ
      htr hb (ι := ι) (κ := κ) hL ha R ((-1 : ℤ) - 1)
  obtain ⟨Cw, lamw, ϱw, εw, νw, hCw, hlamw, hεw, Hw⟩ :=
    exists_norm_gaugeDefect_zpow_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL2 ha proj hproj
      (-1)
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₇, ν₇, hα₁, H7q⟩ := H7 1 one_pos
  refine ⟨min (min μ₁ μ₂) (256 * min lamg lamw), lt_min (lt_min h₁.1 h₂.1)
    (mul_pos (by norm_num) (lt_min hlamg hlamw)), fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₁.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun C₆ h ↦ h.elim fun C₇ h ↦ h.elim fun Bs₁ h ↦ h.elim fun εs₁ h ↦ h.elim fun εJs₁ h ↦
      h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun C₃ h ↦ h.elim fun _C₄ h ↦ h.elim fun _C₅ h ↦ h.elim fun Bs₂ h ↦ h.elim fun εs₂ h ↦
      h.elim fun εJs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  have hBs₁ := H₁.2.2.1
  have hεs₁ := H₁.2.2.2.1
  have hεJs₁ := H₁.2.2.2.2.1
  have hC₃ := H₂.1
  have hBs₂ := H₂.2.2.2.1
  have hεs₂ := H₂.2.2.2.2.1
  have hεJs₂ := H₂.2.2.2.2.2.1
  have hr : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hrl : μ / 8 / 32 ≤ min lamg lamw := by
    linarith only [hμ₀.trans (min_le_right _ _)]
  have hX : 0 ≤ (L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) := by positivity
  refine ⟨fun β ↦ 2 * Cw * Cf β, fun β ↦ (L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) * CΞ * C₃ * Cf β,
    min Bs₁ (min Bs₂ Bs₃), min (min εs₁ εs₂) (min εs₃ (min εw α₁)), min εJs₁ εJs₂,
    max (max ϱs₁ ϱs₂) (max ϱs₃ (max ϱw (max ϱ₇
      (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)))),
    max (max νs₁ νs₂) (max νs₃ (max νw ν₇)),
    fun β hβ0 hβ1 ↦ ⟨mul_nonneg (mul_nonneg zero_le_two hCw) (hCf β hβ0 hβ1),
      mul_nonneg (mul_nonneg (mul_nonneg hX hCΞ) hC₃) (hCf β hβ0 hβ1)⟩,
    lt_min hBs₁ (lt_min hBs₂ hBs₃), lt_min (lt_min hεs₁ hεs₂) (lt_min hεs₃ (lt_min hεw hα₁)),
    lt_min hεJs₁ hεJs₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb φm Bφ hBφ0 hBφs
      hφ hφr Ξ hΞ c₀ u s A' hu hs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hBφs hεJs
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃, hϱw, hϱ₇, hϱR⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hNw, hN₇⟩ := hN
  obtain ⟨⟨hε₁, hε₂⟩, hε₃, hεw', hα⟩ := hεs
  obtain ⟨hB₁, hB₂, hB₃⟩ := hBφs
  obtain ⟨hJ₁, hJ₂⟩ := hεJs
  have hsepw : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱw * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱw (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  have hA' : 0 ≤ A' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ((hs c₀).trans_eq
    (mul_assoc _ _ _))) (mul_pos (zpow_pos (layerScale_pos hL0 c₀) _) (Real.exp_pos _))
  have Hc := H7q N K k Ω hgeom hkK hN₇ ϱ hϱ₇ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  have key₁ := H₁.2.2.2.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hJ₁ hJ Qb hQb
    φm Bφ hBφ0 hB₁ hφ hφr Ξ hΞ c₀ u s A' hu hs
  have H₂' := H₂.2.2.2.2.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ hJ₂ hJ Qb hQb
    φm Bφ hBφ0 hB₂ hφ hφr Ξ hΞ c₀ u s A' hu hs
  have hWu := Hw N K k Ω hgeom hkK hNw hsepw W ε hε0 hεw' hW εJ hεJ hJ (μ / 8 / 32) hr
    (hrl.trans (min_le_right _ _)) c₀ u (2 * A') key₁.1
  have h5 := fun l : (ι → ZMod (towerSize L N K)) × ι ↦
    norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (Nat.cast_nonneg _) hϱR
      (mul_nonneg hCΞ hBφ0) Ξ (by rw [hΞ]; exact Hc.2.2.2.2.1 φm Bφ hBφ0 hφ) 0 hr c₀ _
      (mul_nonneg hC₃ hA') (fun y ↦ (H₂' y.1 y.2).1.trans_eq (by rw [zpow_zero, mul_one])) l
  have hsplit : ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ)
      (l : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (((torusHessianMatrix b τᵣ W - Ξ) *
        torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ g) l‖ ≤
      ‖euclideanField ((torusHessianMatrix b τᵣ W *
        torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ g) l‖ +
      ‖euclideanField (Ξ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ g)) l‖ := fun g l ↦ by
    rw [Matrix.sub_mul, sub_mulVec, mulVec_mulVec]
    have e1 : ∀ a b : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        euclideanField (a - b) l = euclideanField a l - euclideanField b l := fun a b ↦ by
      ext i
      simp [euclideanField]
    rw [e1]
    exact norm_sub_le _ _
  have hG := H₃ N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb φm Bφ hBφ0 hB₃ hφ hφr Ξ hΞ
    (μ / 8 / 32) hr (hrl.trans (min_le_left _ _)) c₀
    (fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
      (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
              fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
    (Cw * εJ * (2 * A') + (L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) *
      (CΞ * Bφ) * (C₃ * A'))
    (fun z ν₂ ↦ (hsplit _ (z, ν₂)).trans ((add_le_add (hWu z ν₂) ((h5 (z, ν₂)).trans_eq
      (by rw [show (0 : ℤ) - 2 = -1 - 1 by norm_num]))).trans_eq (by ring)))
    β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  refine hG.trans_eq ?_
  rw [show ((-1 : ℤ) - 1) = -2 by norm_num]
  ring

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedGreen_sub_cell_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedGreen_sub_cell_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedGreen_sub_le_zpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedGreen_sub_le_zpow_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le
