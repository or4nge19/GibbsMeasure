/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LinearizingMapSquareSum
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordQuadraticLevelBond
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.KernelSquareSum
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChartCovariant

/-!
# (K1) at the lift of the constrained minimiser, uniformly

The bound `N₁(D y) ≤ C₁ n₂(y)` of the linearising map `D` of the retained chart at the lift `H` of
the constrained minimiser of the pulled form, on the space of the configuration norm (43), with
`C₁` and the radius chosen before the volume, the depth, the domains and the background.

* `exists_pos_le_and_mul_add_mul_sq_le_and_mul_sq_le_one`: a radius for the regime;
* `Multiscale.exists_sum_zpow_mul_norm_linearizingMap_le`: (K1) at the spec objects.
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- **A radius for the regime of (K1)**: for `r, ρ, L > 0` and `η, C₂, K ≥ 0` some `0 < t ≤ r`
has `L (t + 4 η C₂ t²) ≤ ρ` and `K C₂ t² ≤ 1`. -/
theorem exists_pos_le_and_mul_add_mul_sq_le_and_mul_sq_le_one {r ρ L η C₂ K : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (hL : 0 < L) (hη : 0 ≤ η) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ L * (t + η * (4 * C₂ * t ^ 2)) ≤ ρ ∧ K * C₂ * t ^ 2 ≤ 1 := by
  have hA : 0 < L * (1 + 4 * η * C₂) := by positivity
  have hB : 0 < K * C₂ + 1 := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ,
      t = min r (min 1 (min (ρ / (L * (1 + 4 * η * C₂))) (1 / (K * C₂ + 1)))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min hr (lt_min one_pos (lt_min (div_pos hρ hA) (div_pos one_pos hB)))
  have htr : t ≤ r := by
    rw [ht]
    exact min_le_left _ _
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htρ : t ≤ ρ / (L * (1 + 4 * η * C₂)) := by
    rw [ht]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htK : t ≤ 1 / (K * C₂ + 1) := by
    rw [ht]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht2 : t ^ 2 ≤ t := pow_le_of_le_one ht0.le ht1 two_ne_zero
  refine ⟨t, ht0, htr, ?_, ?_⟩
  · have h1 : t * (L * (1 + 4 * η * C₂)) ≤ ρ := (le_div_iff₀ hA).1 htρ
    have h2 : η * (4 * C₂ * t ^ 2) ≤ η * (4 * C₂ * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2 (by positivity)) hη
    have h3 : L * (t + η * (4 * C₂ * t ^ 2)) ≤ L * (t + η * (4 * C₂ * t)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hL.le
    have h4 : L * (t + η * (4 * C₂ * t)) = t * (L * (1 + 4 * η * C₂)) := by ring
    linarith
  · have h1 : t * (K * C₂ + 1) ≤ 1 := (le_div_iff₀ hB).1 htK
    have h2 : K * C₂ * t ^ 2 ≤ K * C₂ * t := mul_le_mul_of_nonneg_left ht2 (mul_nonneg hK hC₂)
    linarith

end LatticeGauge

open Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

section Spec

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {κ : Type*} [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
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
/-- **(K1) at the lift of the constrained minimiser, with the constants before the volume**, the
`l²` bound of the linearising map that the global minimality of T. Bałaban, CMP 102 (1985), 277,
p. 299 needs (the print states a local minimum; (44), (49), (55), Proposition 3): for `L ≥ 3` and
`a > 0` there are `C₁ ≥ 0`, `r₅ > 0`, `α₅ > 0`, `ϱ₅` and `ν₅`, depending on `d`, `L`, `a` and the
colour algebra with `b`, `τ`, `proj`, such that at the objects of
`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`, for a background in the
regular set of `0 ≤ α ≤ α₅`, `D = linearizingMap (Φ - Φ′(0)) H` satisfies
`∑_p s_p^{d-4} ‖D(y)_p‖ ≤ C₁ ∑_l ℓ(l)⁻² ‖y_l‖²` for `‖y‖ < r₅`, `s_p = L^{K-j(p)}`, with
`C₁ = 4 C_q 2d / (1 - L⁻²)`. Proof: `sum_zpow_mul_norm_le_of_fixedPoint`, with (49) from (48) and
`Φ′(0) H = 1` (the block-sum clause and
`exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer`), the rows by
`exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond` and the kernel sum
by `sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay` at the kernel clause of the spec. -/
theorem exists_sum_zpow_mul_norm_linearizingMap_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₁ r₅ α₅ ϱ₅ : ℝ, ∃ ν₅ : ℕ, 0 ≤ C₁ ∧ 0 < r₅ ∧ 0 < α₅ ∧
    ∀ (N K Mc : ℕ) [NeZero N], ν₅ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₅ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₅ →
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
        ∀ y : ScaledSup S, ‖y‖ < r₅ →
          ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
              ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖Dl y p.1 p.2‖ ≤
            C₁ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun y l‖ ^ 2 := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLr1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun C₂ h ↦ h.elim fun _C h ↦ h.elim fun r h ↦
        h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs HC ↦ ?_
  obtain ⟨hμ, hB₀, hB₁, hη₀, hη₁, hC₂, -, hr, hεs, hεJs, HC⟩ := HC
  obtain ⟨α₃, hα₃, Cq, hCq, ρ₂, hρ₂, ν₃, H3⟩ :=
    exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond (ι := ι)
      (A := A) hL2
  obtain ⟨αa, hαa, ρa, hρa, _Ma, _hMa, νa, HA⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL2
  obtain ⟨αf, hαf, νf, ϱf, HF⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL2
  -- the constants
  have hδ₀ : 0 < μ / 8 / 32 := div_pos (div_pos hμ (by norm_num)) (by norm_num)
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = B₀ + B₁ * εJs := ⟨_, rfl⟩
  have hBb0 : 0 ≤ Bb := by
    rw [hBb]
    exact add_nonneg hB₀ (mul_nonneg hB₁ hεJs.le)
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = Bb ^ 2 * (L * (2 * Fintype.card ι *
      (L * (1 + 2 / (μ / 8 / 32 / 2)) * layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 4)))) *
        (Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 2) *
          layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2)) := ⟨_, rfl⟩
  have hCH0 : 0 ≤ CH := by
    rw [hCH]
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2 / 4)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2)
    have h3 : 0 ≤ 1 + 2 / (μ / 8 / 32 / 2) :=
      add_nonneg zero_le_one (div_nonneg zero_le_two (div_pos hδ₀ two_pos).le)
    exact mul_nonneg (mul_nonneg (sq_nonneg Bb) (mul_nonneg hL0.le (mul_nonneg
      (mul_nonneg zero_le_two hd0) (mul_nonneg (mul_nonneg hL0.le h3) h1))))
      (mul_nonneg (mul_nonneg hd0 (pow_nonneg hL0.le _)) h2)
  have hQ : 0 ≤ Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2)) := by
    have hi : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLr1
    have hi0 : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
    exact mul_nonneg hCq
      (div_nonneg (mul_nonneg zero_le_two hd0) (sub_nonneg.2 (pow_le_one₀ hi0 hi)))
  have hη : 0 ≤ η₀ + η₁ * εJs := add_nonneg hη₀ (mul_nonneg hη₁ hεJs.le)
  have hK : 0 ≤ 16 * (Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2))) * CH :=
    mul_nonneg (mul_nonneg (by norm_num) hQ) hCH0
  obtain ⟨r₅, hr₅, hr₅r, hrL, hrK⟩ :=
    exists_pos_le_and_mul_add_mul_sq_le_and_mul_sq_le_one hr hρ₂ hL0 hη hC₂ hK
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) :=
    mul_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
      (add_pos_of_pos_of_nonneg one_pos hd0)
  refine ⟨4 * (Cq * (2 * Fintype.card ι / (1 - ((L : ℝ)⁻¹) ^ 2))), r₅,
    min (min εs (min 1 (εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι))))) (min α₃ (min αa αf)),
    max (max ϱs ϱf) (max (2 * (Fintype.card ι + 1) * L)
      (2 + 64 * ((Fintype.card ι : ℝ) + 2) * Real.log L / (μ / 8 / 32))),
    max (max νs ν₃) (max νa νf), mul_nonneg (by norm_num) hQ, hr₅,
    lt_min (lt_min hεs (lt_min one_pos (div_pos hεJs hd1))) (lt_min hα₃ (lt_min hαa hαf)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hSc ↦ ?_⟩
  intro Φ Dl y₀ hy₀
  -- the regime
  have hαs : α ≤ εs := hαα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαone : α ≤ 1 :=
    hαα.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαJ : α ≤ εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα3 : α ≤ α₃ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαa' : α ≤ αa :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαf' : α ≤ αf :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hϱs : ϱs ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱf : ϱf ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : 2 + 64 * ((Fintype.card ι : ℝ) + 2) * Real.log L / (μ / 8 / 32) ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hϱd : ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (by linarith : ((Fintype.card ι : ℝ) + 2) ≤
      2 * ((Fintype.card ι : ℝ) + 1)) hL0.le).trans hϱ2
  have hϱL : (L : ℝ) ≤ ϱ :=
    (le_mul_of_one_le_left hL0.le (by linarith : (1 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1))).trans
      hϱ2
  have hNs : νs ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNq : ν₃ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNa : νa ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNf : νf ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  -- the background: plaquettes and current (as in
  -- `exists_re_pos_sub_fderiv_weightedWilsonActionC_secondJet_of_rows`)
  have hCπ0 : 0 < ‖proj‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) :=
    mul_nonneg hCπ0.le (mul_nonneg hα (add_nonneg zero_le_one (mul_nonneg hd0 hα)))
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJs := by
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd0
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) ≤ εJs := (le_div_iff₀ hd1).1 hαJ
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) := mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) := by ring
      _ ≤ εJs := h2
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun i ↦ (Pi.single i 1 : ι → ZMod (towerSize L N K))) hα proj (C := ‖proj‖ + 1)
    (le_add_of_nonneg_right zero_le_one) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun i ↦ (Pi.single i 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  have hsp := HC N K Mc hNs ϱ Ω hΩ hϱs W α hα hαs hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ H₀ hH₀ S hSc
  -- the premises of `sum_zpow_mul_norm_le_of_fixedPoint`
  have hS : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦ by
    rw [hSc]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  have hηH : ‖retainedLift S b (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJs :=
    hsp.2.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJc hη₁))
  have hd : DifferentiableAt ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 :=
    ((HA N K Mc hNa ϱ Ω hΩ hϱ2 W α hα hαa' hWp _ S hS).1 0
      (Metric.mem_ball_self hρa)).differentiableAt
  have hFh : ∀ w, fderiv ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
        (retainedLift S b (retainedBonds L N K Ω) H₀ w) = w := fun w ↦
    (HF N K Mc hNf ϱ Ω hΩ hϱf W α hα hαf' hWp _ S
      (retainedLift S b (retainedBonds L N K Ω) H₀ w)).trans
      (funext fun j ↦ funext fun c ↦ hsp.1 w j c)
  have h48 := hsp.2.2.2.2.2.1
  have h55 : ∀ y : ScaledSup S, ‖y‖ < r₅ → ‖Dl y‖ ≤ 4 * C₂ * ‖y‖ ^ 2 := fun y hy ↦
    (h48 y (mem_ball_zero_iff.2 (hy.trans_le hr₅r))).2.1
  have hfix : ∀ y : ScaledSup S, ‖y‖ < r₅ → Dl y =
      structureNewCoordC contourFamily W (retainedBonds L N K Ω)
          (ScaledSup.toFun (y - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl y))) -
        fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
            (y - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl y)) := fun y hy ↦ by
    have h1 : structureNewCoordC contourFamily W (retainedBonds L N K Ω)
        (ScaledSup.toFun (y - retainedLift S b (retainedBonds L N K Ω) H₀ (Dl y))) =
        fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 y :=
      (h48 y (mem_ball_zero_iff.2 (hy.trans_le hr₅r))).1
    rw [map_sub, hFh, h1, sub_sub_cancel]
  have hBk : B₀ + B₁ * ((‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) ≤ Bb := by
    rw [hBb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hJc hB₁)
  have hrate := rates_of_two_add_mul_log_div_le (Fintype.card ι) hL1 hδ₀ hϱ3
  have HN4 := fun X ↦ sum_inv_layerScale_sq_mul_norm_sq_toFun_le_of_decay hΩ hrate.1 S
    (retainedLift S b (retainedBonds L N K Ω) H₀) (δ₀ := μ / 8 / 32) hBb0
    (fun p w l ↦ (hsp.2.2.2.1 p w l).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le)
        (inv_nonneg.2 (pow_nonneg hL0.le _))) (norm_nonneg w)))
    (ν := μ / 8 / 32 / 2) (b := μ / 8 / 32) hrate.2.1 hrate.2.2.1 hrate.2.2.2.1
    hrate.2.2.2.2.1 hrate.2.2.2.2.2.1 hrate.2.2.2.2.2.2.1 hrate.2.2.2.2.2.2.2 X
  exact sum_zpow_mul_norm_le_of_fixedPoint hL2 hΩ hϱL W hS
    (retainedLift S b (retainedBonds L N K Ω) H₀) Dl hCq hCH0 hC₂ hr₅ hηH hrL hrK
    (fun {_} hj {_} {_} hb' Z hZ ↦ H3 N K hNq (k := K) (Ω := Ω) (ϱ := ϱ)
      (fun j _ hj ↦ hΩ.antitone j hj) hϱd (fun j _ hj ↦ hΩ.separated j hj) W α hα hα3 hWp hj
      hb' Z hZ)
    (fun X ↦ by rw [hCH]; exact HN4 X) hd h55 hfix y₀ hy₀

end Spec

end LatticeGauge.Multiscale

namespace LatticeGauge

/-! ### Axiom guards -/

/-- info: 'LatticeGauge.exists_pos_le_and_mul_add_mul_sq_le_and_mul_sq_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_pos_le_and_mul_add_mul_sq_le_and_mul_sq_le_one

/-- info: 'LatticeGauge.Multiscale.exists_sum_zpow_mul_norm_linearizingMap_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Multiscale.exists_sum_zpow_mul_norm_linearizingMap_le

end LatticeGauge
