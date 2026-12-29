/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetColumnHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurrentMultiplierSecondJetWitness

/-!
# The joint witness of the transported Hölder bound of `G̃₁ 𝒲₁ u`

* `exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero`: below given thresholds, a
  current-carrying curved background with a nonvanishing real multiplier of the class at which
  `(H - Ξ) P ≠ 0` for every multiplier of the class;
* `pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_current_witness`: the hypotheses of
  `exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le` on the background together
  there, with its conclusion.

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

/-- **A current-carrying curved background below given thresholds at which the pulled form does
not reduce to `H - Ξ`**: for `ε_*, ε_J*, B_* > 0` and `ν_*` there are a base `N + 1 ≥ ν_*`, a
background on the torus of depth `1` with the uniform geometry, `0 < ε ≤ ε_*` and `0 < ε_J ≤ ε_J*`
bounding its
plaquettes and its current, curvature and a nonvanishing current along `μ₀`, a nonvanishing real
multiplier of class `0 < B₀ ≤ B_*`, and `(H - Ξ) P ≠ 0` for every real multiplier of the class. -/
theorem exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {εs εJs Bs : ℝ} (hεs : 0 < εs) (hεJs : 0 < εJs) (hBs : 0 < Bs) (νs : ℕ) :
    ∃ (N : ℕ)
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ B₀ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun _ ↦ univ
      νs ≤ N + 1 ∧ 0 < ε ∧ ε ≤ εs ∧ 0 < εJ ∧ εJ ≤ εJs ∧ 0 < B₀ ∧ B₀ ≤ Bs ∧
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
        (torusHessianMatrix b τᵣ W - Ξ) * P ≠ 0) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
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
  refine ⟨max νs ν₀', W, ε, 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε, min B₁ Bs, ?_⟩
  intro Ω
  refine ⟨(le_max_left _ _).trans (Nat.le_succ _), hεt, hεs₁, mul_pos hc0 hεt, hεJm, hB,
    min_le_right _ _, hW, hcur, hcurv, hJ, ⟨fun c _ ↦
    ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ), fun c _ ↦ ?_, fun c _ ↦ ?_, fun c _ ↦ ?_⟩, ?_⟩
  · have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hω' : 0 < ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 :=
      div_pos (pow_pos (pow_pos hLr _) _) (pow_pos (pow_pos hLr _) _)
    exact Complex.ofReal_ne_zero.2 (mul_pos hB hω').ne'
  · exact Complex.conj_ofReal _
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_nonneg (mul_nonneg hB.le (hω c))).le
  refine fun φm Bφ hBφ0 hBφ hφ hφr hFP ↦ HB Bφ φm (hBφ.trans (min_le_left _ _)) hφ ?_
  have h1 := congrArg (fun M ↦ (M *ᵥ v) p) hFP
  simp only [zero_mulVec, Pi.zero_apply] at h1
  rw [← mulVec_mulVec] at h1
  exact h1

/-- **The joint witness of the Hölder bound of the term `G̃₁ 𝒲₁ u` at a current-carrying curved
background**: the hypotheses of `exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le`
on the background hold together at one datum (`2 × 2` matrices, depth `K = k = 1`, the uniform
geometry, the background of `exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero`,
the theorem at its rate `μ₀`), with `ε > 0` and `ε_J > 0`, and its conclusion holds there for
every solution and every cutoff; for every real multiplier of the class, `(H - Ξ) P ≠ 0`.

Exercises: (i) premise satisfiability, jointly; (iii) the
curvature, `ε_J > 0`, the current nonzero at every link along `μ₀`, a nonzero real multiplier of
the class and `(H - Ξ) P ≠ 0` (the source operator `𝒲₁ G′⁻¹ R` of the term) for every multiplier
of the class are stated in the same example. Not (ii). NOT shown: a nonzero solution `u`;
`Ξ ≠ 0`; a lower bound. -/
theorem pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) :
    ∃ r₀ : ℝ, ∃ C₄ C₅ : ℝ → ℝ, 0 < r₀ ∧ ∃ (N : ℕ)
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
        ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (u s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ)
            (A' : ℝ),
          u = s + (fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
            ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
                z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                    ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                            (((torusHessianMatrix b τᵣ W - Ξ)
                                * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                    (W l)) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l))
                                        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N +
                                            1) 1
                                            contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((multiscaleLandauProjection univ L 1
                  Ω
                  (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1)
                      1
                      contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
              ⟨w, mem_univ _⟩ -
            ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c
                z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a) *ᵥ fun y ↦
                    ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦
                        gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                            (((torusHessianMatrix b τᵣ W - Ξ) *
                              torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
              fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜
                  (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                      contourFamily 1
                      Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                (Qb.submatrix id
                  (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _))
                      * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                          (N + 1) 1))) κ → _)))
                              * (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                                  (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                                      contourFamily 1 Ω W c z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
                fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
                  (((torusHessianMatrix b τᵣ W - Ξ)
                      * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜
                          (W l)) (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1
                              contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L (N
                                  + 1)
                                  1)) × κ ↦
                    ((multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1
                        Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)
                            *ᵥ fun
                            y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
          (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L 1 Ω y ^ (-1 : ℤ) *
            Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
          ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
          ∀ (y : ι → ZMod (towerSize L (N + 1) 1))
            (ζ : (ι → ZMod (towerSize L (N + 1) 1)) → ℂ) (Z Zβ : ℝ),
            0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
            (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 1 Ω y) →
            (∀ z z', torusDist z z' ≤ layerScale L 1 Ω y →
              layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
          ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) (fun l ↦ 𝒜 (W l)) x
              w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w) •
                euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s' ↦ (((1 - constrainedMinimizer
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
                  (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
                fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
                  (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                    ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
                      (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
                      (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω
                          (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ
                          fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩)
                  (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w, μ')) -
            ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s' ↦ (((1 - constrainedMinimizer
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
                  (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
                fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦
                  (((torusHessianMatrix b τᵣ W - Ξ) * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                    ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
                      (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    fun q : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
                      (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l))
                        (cellKernelMatrix L 1 Ω
                          (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ
                          fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
                ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
            (C₄ β₀ * εJ + C₅ β₀ * Bφ) * (Zβ + Z) * layerScale L 1 Ω y ^ (1 - β) *
              (w.length : ℝ) ^ β * (A' * layerScale L 1 Ω y ^ (-2 : ℤ) *
                Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀)))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  obtain ⟨r₀, hr₀, H4⟩ := exists_norm_pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_le b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj R
  obtain ⟨C₄, C₅, Bs, εs, εJs, ϱs, νs, -, hBs, hεs, hεJs, H⟩ := H4 r₀ hr₀ le_rfl
  obtain ⟨N, W, ε, εJ, B₀, hνN, hε, hεε, hεJ, hεJε, hB₀, hB₀B, hW, hcur, hcurv, hJ, hφ₀, hP⟩ :=
    exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero b τ htr hb hL hμν ha proj
      hproj hεs hεJs hBs νs
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨_, towerSize_eq 1⟩
  exact ⟨r₀, C₄, C₅, hr₀, N, W, ε, εJ, B₀,
    ⟨hε, hεJ, hB₀, hW, hcur, hcurv, hJ, hφ₀, fun φm Bφ hBφ0 hBφ hφ hφr ↦
    ⟨hP φm Bφ hBφ0 hBφ hφ hφr, H (N + 1) 1 1 (fun _ ↦ univ) hgeom le_rfl hνN ϱs le_rfl
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W ε hε.le hεε hW εJ hεJ.le hεJε hcur
      _ rfl φm Bφ hBφ0 (hBφ.trans hB₀B) hφ hφr _ rfl⟩⟩⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_grad_constrainedGreen_gaugeDefect_sub_current_witness
