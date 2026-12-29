/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDirichletPrint

/-!
# The inverse line covariance of a domain at the print's objects, uniformly

T. Bałaban, CMP 99 (1985), 389, (3.132), p. 422, on `Ω₀ = S`, at the carrier's reading: the rows
are the tower block-sum averages (0.4) of CMP 109 (1987), the averaging of the cells is the gauge
average of the contour family, and `E = H_P - ½ Cᴴ C - Ξ` with `P` the plaquettes of `S`.

* `blockNorm_inv_lineCovariance_on_gaugeAverage_le`: the bound at one geometry, from the torus
  coercivity, the decay of `(H_P - Ξ + D R Dᴴ + Q_Sᴴ W Q_S)↾S⁻¹`, the plaquette bounds and the
  form of `Ξ`, for rows in `IsLevelBondRowsOn S`;
* `exists_blockNorm_inv_lineCovariance_on_gaugeAverage_le`: the bound uniformly, the constants
  chosen before the geometry, the background, the domain and the multiplier.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The smallness constants of the inverse line covariance of a domain**: below given bounds
`α₀`, `B₀` there are `α, B_* > 0` such that `δ₁ < 1/2` at `κ₀ = C_ρ α` and
`2 C (8 (d - 1) L² α + L √m C_Ξ B_φ) ≤ 1` for every `0 ≤ B_φ ≤ B_*`. -/
theorem exists_pos_le_and_sqrt_lt_and_two_mul_le (d m L : ℕ) {Cρ C CΞ α₀ B₀ : ℝ} (hCρ : 0 ≤ Cρ)
    (hC : 0 < C) (hCΞ : 0 ≤ CΞ) (hα₀ : 0 < α₀) (hB₀ : 0 < B₀) :
    ∃ α Bs : ℝ, 0 < α ∧ 0 < Bs ∧ α ≤ α₀ ∧ Bs ≤ B₀ ∧
      √(((d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3 * (Cρ * α)) *
          (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) *
          (14 * d * (L : ℝ) ^ 3 * (Cρ * α)))) < 1 / 2 ∧
      ∀ Bφ : ℝ, 0 ≤ Bφ → Bφ ≤ Bs →
        2 * (C * (8 * ((d - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * α + L * √(m : ℝ) * (CΞ * Bφ))) ≤ 1 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3) *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) *
      (14 * d * (L : ℝ) ^ 3) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = L * √(m : ℝ) * CΞ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 16 * C * d * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 4 * (X + Y + 1) * (Cρ + 1) * (2 * D + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hXP : 4 * X * Cρ ≤ P := by
    rw [hP]
    calc 4 * X * Cρ = 4 * X * Cρ * 1 := (mul_one _).symm
      _ ≤ 4 * (X + Y + 1) * (Cρ + 1) * (2 * D + 1) := by gcongr <;> linarith
  have hYP : 4 * Y * Cρ ≤ P := by
    rw [hP]
    calc 4 * Y * Cρ = 4 * Y * Cρ * 1 := (mul_one _).symm
      _ ≤ 4 * (X + Y + 1) * (Cρ + 1) * (2 * D + 1) := by gcongr <;> linarith
  have hDP : 2 * D ≤ P := by
    rw [hP]
    calc 2 * D = 1 * 1 * 1 * (2 * D) := by ring
      _ ≤ 4 * (X + Y + 1) * (Cρ + 1) * (2 * D + 1) := by gcongr <;> linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min α₀ (1 / P) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact lt_min hα₀ (by positivity)
  have hαP : α * P ≤ 1 := by
    rw [hα]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hP0.le).trans_eq
      (one_div_mul_cancel hP0.ne')
  have hXk : X * (Cρ * α) ≤ 1 / 4 := by
    linarith [mul_le_mul_of_nonneg_right hXP hα0.le]
  have hYk : Y * (Cρ * α) ≤ 1 / 4 := by
    linarith [mul_le_mul_of_nonneg_right hYP hα0.le]
  have hDk : D * α ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hDP hα0.le]
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℝ, Bs = min B₀ (1 / (2 * (2 * C * g + 1))) := ⟨_, rfl⟩
  have hBs0 : 0 < Bs := by rw [hBs]; exact lt_min hB₀ (by positivity)
  have hαle : α ≤ α₀ := by rw [hα]; exact min_le_left _ _
  have hBsle : Bs ≤ B₀ := by rw [hBs]; exact min_le_left _ _
  have hBs2 : Bs ≤ 1 / (2 * (2 * C * g + 1)) := by rw [hBs]; exact min_le_right _ _
  refine ⟨α, Bs, hα0, hBs0, hαle, hBsle, ?_, fun Bφ hBφ hBφs ↦ ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]
    have key : X * (Cρ * α) * (Y * (Cρ * α)) < (1 / 2) ^ 2 :=
      calc X * (Cρ * α) * (Y * (Cρ * α)) ≤ 1 / 4 * (1 / 4) :=
            mul_le_mul hXk hYk (by positivity) (by norm_num)
        _ < (1 / 2) ^ 2 := by norm_num
    convert key using 1
    rw [hX, hY]
    ring
  · have hd1 : ((d - 1 : ℕ) : ℝ) ≤ d := Nat.cast_le.2 (Nat.sub_le _ _)
    have hCLα : 0 ≤ C * (L : ℝ) ^ 2 * α := by positivity
    have h1 : 2 * C * (8 * ((d - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * α) ≤ D * α := by
      rw [hD]
      linarith [mul_le_mul_of_nonneg_left hd1 hCLα]
    have h2 : 2 * C * (L * √(m : ℝ) * (CΞ * Bφ)) ≤ 1 / 2 := by
      have e : 2 * C * (L * √(m : ℝ) * (CΞ * Bφ)) = 2 * C * g * Bφ := by rw [hg]; ring
      rw [e]
      calc 2 * C * g * Bφ ≤ 2 * C * g * (1 / (2 * (2 * C * g + 1))) :=
            mul_le_mul_of_nonneg_left (hBφs.trans hBs2) (by positivity)
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
    linarith

/-- **The separation radius of the inverse line covariance of a domain**: one `Z` such that every
`ϱ ≥ Z` satisfies the radius conditions of the rows class, of the form of `Ξ` and of the
summation over the cells at the rates `1` and `t / 2`. -/
theorem exists_forall_le_lineCovariance_radius (d L : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ Z : ℝ, ∀ ϱ : ℝ, Z ≤ ϱ →
      1 ≤ ϱ ∧ 4 * (L : ℝ) ≤ ϱ ∧ ((d : ℝ) + 2) * L ≤ ϱ ∧ 2 * ((d : ℝ) + 2) * L ≤ ϱ ∧
        2 * (2 * ((d : ℝ) + 1) * L) * L ≤ ϱ ∧ 2 * d * ((L : ℝ) + 2) + 2 < ϱ ∧
        4 * d * (L : ℝ) ≤ ϱ ∧ 2 * (d * (6 * (L : ℝ) + 1)) * L ≤ ϱ ∧
        2 * (((2 * (d + 1) * L : ℕ) : ℝ) + 1) * L ≤ ϱ ∧
        2 * d * Real.log L ≤ 1 / 2 * (ϱ - 1) ∧ 2 * d * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
  refine ⟨2 * d * ((L : ℝ) + 2) + 3 + 4 * d * L + 2 * (d * (6 * (L : ℝ) + 1)) * L +
      2 * (((2 * (d + 1) * L : ℕ) : ℝ) + 1) * L + 2 * ((d : ℝ) + 2) * L +
      2 * (2 * ((d : ℝ) + 1) * L) * L + 4 * L + 8 * d * L * (1 / t), fun ϱ hϱ ↦ ?_⟩
  have z1 : (0 : ℝ) ≤ 2 * d * ((L : ℝ) + 2) := by positivity
  have z2 : (0 : ℝ) ≤ 4 * d * L := by positivity
  have z3 : (0 : ℝ) ≤ 2 * (d * (6 * (L : ℝ) + 1)) * L := by positivity
  have z4 : (0 : ℝ) ≤ 2 * (((2 * (d + 1) * L : ℕ) : ℝ) + 1) * L := by positivity
  have z5 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 2) * L := by positivity
  have z6 : (0 : ℝ) ≤ 2 * (2 * ((d : ℝ) + 1) * L) * L := by positivity
  have z7 : (0 : ℝ) ≤ 4 * L := by positivity
  have z8 : (0 : ℝ) ≤ 8 * d * L * (1 / t) := by positivity
  have z9 : (0 : ℝ) ≤ ((d : ℝ) + 2) * L := by positivity
  have hlog : (d : ℝ) * Real.log L ≤ d * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg L)) (Nat.cast_nonneg d)
  have h8 : 8 * d * L * (1 / t) ≤ ϱ - 1 := by linarith
  have h9 : t / 2 / 2 * (8 * d * L * (1 / t)) = 2 * d * L * (t * (1 / t)) := by ring
  rw [mul_one_div_cancel ht.ne', mul_one] at h9
  have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ t / 2 / 2)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **The decay constants of the inverse line covariance of a domain are positive**: the energy
constant `c`, the bound `y₀` of the normalised rows and `a₀ = K₀ κ_{ν'}` give a positive rate
`min (ν' / 2) (e ν' / (4 c y₀² a₀))` when `0 ≤ δ₁, δ₂ < 1/2`. -/
theorem exists_lineCovariance_constants_pos (d L R : ℕ) (hL : 1 ≤ L) (κ₀ : ℝ)
    {δ₁ δ₂ a q σ ν' K₀ : ℝ} (ha : 0 < a) (hδ₁ : δ₁ < 1 / 2) (hδ₁0 : 0 ≤ δ₁) (hδ₂ : δ₂ < 1 / 2)
    (hδ₂0 : 0 ≤ δ₂) (hσ : 0 < σ) (hν' : 0 < ν') (hK₀ : 0 < K₀) :
    ∃ c y₀ a₀ : ℝ, 0 < c ∧ 0 < min (ν' / 2) (Real.exp 1 * ν' / (4 * c * (y₀ ^ 2 * a₀))) ∧
      c = 2 * (((2 + d) * (2 * (8 * (d * (2 * 73 ^ 2 * 16 ^ (d - 1) + 1152 * 16 ^ (d - 2))) *
                  (1 + 2 * 6 ^ d * 12 ^ d) +
                d * (14 * d * (L : ℝ) ^ 3 * κ₀) ^ 2 * (2 * 6 ^ d * (1 + 2 * 6 ^ d)) *
                  (12 ^ d * (1 + 12 ^ d)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) ∧
      y₀ = √(2 * (1 + q ^ 2 * (L : ℝ) ^ 2)) * Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + d)) *
        ((1 + 2 * d) * layerSumConst d L σ) ∧
      a₀ = K₀ * layerSumConst d L ν' := by
  have hδ : 0 < 1 - (δ₁ + δ₂) := by linarith
  have hσ' := layerSumConst_pos d L hL hσ
  have hν'' := layerSumConst_pos d L hL hν'
  refine ⟨_, _, _, ?_, ?_, rfl, rfl, rfl⟩
  · positivity
  · positivity

section Domain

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

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W => fun l ↦ 𝒜 (W l)

open scoped Matrix.Norms.L2Operator in
/-- **The inverse line covariance of a domain at the print's objects, at one geometry**
(REDUCTION of the (3.132) bound of T. Bałaban, CMP 99 (1985), 389, p. 422, on `Ω₀ = S` to the
coercivity `hT` of the torus operator, the decay `hdecS` of `(H_P - Ξ + D R Dᴴ + Q_Sᴴ W Q_S)↾S⁻¹`,
the plaquette bounds of `U` on `P` and of its colour field, and the form bound `e` of `Ξ`): for
tower rows `Q_S` in `IsLevelBondRowsOn S`, the blocks of `Ĉ⁻¹`,
`Ĉ = W^{1/2} Q_S (G_S⁻¹ + E↾S)⁻¹ Q_Sᴴ W^{1/2}`, `E = H_P - ½ Cᴴ C - Ξ`, between the bonds `c₁`,
`c₂` of `S` are at most `2 c e^{-t' D(r(c₁), r(c₂))}` with the constants of
`IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le` at `β = 8 (d - 1) L² κ₁ + e`. -/
theorem blockNorm_inv_lineCovariance_on_gaugeAverage_le [Nonempty ι] {L N K k : ℕ} [NeZero L]
    [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {S : Finset (ι → ZMod (towerSize L N K))} (hS : Ω 1 ⊆ S)
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hcell : IsCellAverage L k Ω (𝒰 U) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) a γ)
    (hK : ∀ S' : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S' → x ∈ S') →
      IsUnit (cornerGreenSq S' L k Ω (𝒰 U) (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) a))
    (QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQS : QS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    {R : ℕ} {q₂ KQ : ℝ}
    (hQ : IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) a R q₂ KQ QS)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (hΞh : Ξ.IsHermitian) {C : ℝ} (hC : 0 < C)
    (hT : ∀ w : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖w i‖ ^ 2 ≤
        C * RCLike.re (star w ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜))
            QT a +
          (torusHessianMatrixOn b τᵣ P U - ((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix
            Subtype.val Subtype.val) *ᵥ w)))
    {κ₁ ϱ e : ℝ} (hκ₁ : 0 ≤ κ₁) (he : 0 ≤ e)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ) (hϱ₄ : 4 * (L : ℝ) ≤ ϱ)
    (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (hΞ : ∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, ‖star w ⬝ᵥ (Ξ *ᵥ w)‖ ≤
      e * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∑ i, ‖w ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 U) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hn : 12 * L ^ (k + 1) + 2 ≤ towerSize L N K) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (hq₂ : 0 ≤ q₂)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))))
    (hδ₂ : δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))))
    (hδ : δ₁ + δ₂ < 1)
    (hCβ : 2 * (C * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ + e)) ≤ 1)
    {K₀ t : ℝ} (hK₀ : 0 ≤ K₀)
    (hdecS : ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          ((torusHessianMatrixOn b τᵣ P U - Ξ +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            QSᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QS).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *
          diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)))
    {ν' : ℝ} (hν' : 0 < ν') (hν't : 2 * ν' ≤ t)
    (hcond' : 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1)) {c y₀ a₀ : ℝ}
    (hc : c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2))
    (hy₀ : y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ))
    (ha₀ : a₀ = K₀ * layerSumConst (Fintype.card ι) L ν') (c₁ c₂ : LevelBond S L k Ω) :
    blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (QS.submatrix id (Subtype.val : BondOn S κ → _) *
          (multiscaleOneFormOperator S L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) QS a +
            (torusHessianMatrixOn b τᵣ P U - ((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix
              Subtype.val Subtype.val)⁻¹ *
          (QS.submatrix id (Subtype.val : BondOn S κ → _))ᴴ) *
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
      2 * c * Real.exp (-(min (ν' / 2) (Real.exp 1 * ν' / (4 * c * (y₀ ^ 2 * a₀))) *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
            else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
              (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
          (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
            else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
              (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have pkg := sum_le_re_and_re_le_and_blockNorm_le_of_gaugeAverage b τ htr hb hgeom hS hsepS U
    ha hγ hcell hK QS hQS QT hQT P Ξ hT hκ₁ hgeom.one_le hgeom.nested hsep hϱ₄ hW hΞ hdecS
  have hβ : 0 ≤ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ + e := by positivity
  exact hQ.blockNorm_inv_lineCovariance_on_add_le ho ho' hgeom hS hϱ hϱ₂ hϱ₃ hsep hκ₀ hU hn ha
    hR hσ hcond hq₂ hδ₁ hδ₂ hδ ((isHermitian_torusHessianMatrixOn_sub_curl b τ htr hb U P).sub hΞh)
    hC pkg.1 hβ hCβ pkg.2.1 hK₀ pkg.2.2 hν' hν't hcond' hc hy₀ ha₀ c₁ c₂

open scoped Matrix.Norms.L2Operator in
/-- **The inverse line covariance of a domain at the print's objects, uniformly** (the (3.132)
bound of T. Bałaban, CMP 99 (1985), 389, p. 422, on `Ω₀ = S`, at the carrier's reading: the rows
are the tower block-sum averages (0.4) of CMP 109 (1987), the averaging of the cells is the gauge
average of the contour family, `E = H_P - ½ Cᴴ C - Ξ`): there are `c, t > 0`, `α > 0`, `B_* > 0`,
`ϱ₀` and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `ϱ`, `o`, `W`, `S` and the multiplier, such that
the blocks of `Ĉ⁻¹`, `Ĉ = W^{1/2} Q_S (G_S⁻¹ + E↾S)⁻¹ Q_Sᴴ W^{1/2}`, between the bonds `c₁`, `c₂`
of `S` are at most `2 c e^{-t D(r(c₁), r(c₂))}`. Weaker than the print in three hypotheses: the
plaquettes are bounded on the whole torus (the print asks it on `Ω₀` only), `L ≥ 3` and `N ≥ ν₀`. -/
theorem exists_blockNorm_inv_lineCovariance_on_gaugeAverage_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ cK tK : ℝ, 0 < cK ∧ 0 < tK ∧ ∃ α Bs ϱ₀ : ℝ, ∃ ν₀ : ℕ, 0 < α ∧ 0 < Bs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
    ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
    ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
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
    ∀ c₁ c₂ : LevelBond S L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond S L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          (QS.submatrix id (Subtype.val : BondOn S κ → _) *
            (multiscaleOneFormOperator S L k Ω (𝒰 W)
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) QS a +
              (torusHessianMatrixOn b τᵣ
                  (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                    ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                      l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W -
                ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
                  covariantCurlMatrix (Pi.single · 1) (𝒰 W)) - Ξ).submatrix
                Subtype.val Subtype.val)⁻¹ *
            (QS.submatrix id (Subtype.val : BondOn S κ → _))ᴴ) *
          diagonal (fun r : LevelBond S L k Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
        2 * cK * Real.exp (-(tK * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
            else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
              (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L N K)))
          (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
            else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
              (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL1 : 1 ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  refine (exists_isLevelBondRowsOn_towerLevelLineSum_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    ha).elim fun KQ hM ↦ ?_
  refine (exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_sub_of_mem b τ htr hb
    (ι := ι) (κ := κ) hL ha).elim fun C h ↦ h.elim fun Bs₁ h ↦ h.elim fun ϱ₁ h ↦
      h.elim fun ε₁ h ↦ h.elim fun ν₁ h63 ↦ ?_
  refine (exists_isUnit_and_blockNorm_inv_torusHessianMatrixOn_add_sub_le_of_mem b τ htr hb
    (ι := ι) (κ := κ) hL ha).elim fun K₀ h4 ↦ h4.elim fun t₀ h4 ↦ h4.2.2.elim fun Bs₂ h ↦
      h.elim fun ϱ₂ h ↦ h.elim fun ε₂ h ↦ h.elim fun ν₂ h404 ↦ ?_
  refine (exists_norm_star_dotProduct_towerNewCoordHessian_mulVec_le b (ι := ι) (κ := κ)
    hL2).elim fun α₅ h5 ↦ h5.2.elim fun CΞ hX ↦ hX.2.elim fun ν₅ HX ↦ ?_
  refine (exists_isHermitian_towerNewCoordHessian_of_near (ι := ι) b hL2).elim
    fun α₆ h6 ↦ h6.2.elim fun ν₆ H6 ↦ ?_
  refine (exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
    (ι := ι) 𝒜 hCad0 (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) hL2 ha).elim fun γ hA ↦
    hA.elim fun _CK hA ↦ hA.elim fun ϱa hA ↦ hA.elim fun εa hA ↦ ?_
  refine (exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 2)
    (√(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1 *
      Real.exp (1 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
      ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
        (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))))).elim fun q hq ↦ ?_
  refine (hM.2 q hq.1).elim fun α₁ h ↦ h.elim fun ϱ₃ h ↦ h.elim fun ν₃ hMq ↦ ?_
  refine (exists_pos_le_and_sqrt_lt_and_two_mul_le (Fintype.card ι) (Fintype.card κ) L hCad0
    h63.1 hX.1 (lt_min hMq.1 (lt_min h63.2.2.1 (lt_min h404.2.1 (lt_min hA.2.2.1
      (lt_min h5.1 h6.1))))) (lt_min h63.2.1 h404.1)).elim fun α h ↦ h.elim fun Bs hα ↦ ?_
  refine (exists_forall_le_lineCovariance_radius (Fintype.card ι) L h4.2.1).elim fun Z hZ ↦ ?_
  refine (exists_lineCovariance_constants_pos (Fintype.card ι) L (2 * (Fintype.card ι + 1) * L)
    hL1 (4 * (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * α) (q := q) (σ := 1)
    (ν' := t₀ / 2) ha hα.2.2.2.2.1 (Real.sqrt_nonneg _) ((mul_comm q _).trans_lt hq.2)
    (mul_nonneg hq.1.le (Real.sqrt_nonneg _)) one_pos (half_pos h4.2.1) h4.1).elim
    fun c h ↦ h.elim fun y₀ h ↦ h.elim fun a₀ hc ↦ ?_
  have hαle := hα.2.2.1
  have hα1 : α ≤ α₁ := hαle.trans (min_le_left _ _)
  have hα2 : α ≤ ε₁ := hαle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α ≤ ε₂ :=
    hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα4 : α ≤ εa := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hα5 : α ≤ α₅ := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hα6 : α ≤ α₆ := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hBs1 : Bs ≤ Bs₁ := hα.2.2.2.1.trans (min_le_left _ _)
  have hBs2 : Bs ≤ Bs₂ := hα.2.2.2.1.trans (min_le_right _ _)
  refine ⟨c, min (t₀ / 2 / 2) (Real.exp 1 * (t₀ / 2) / (4 * c * (y₀ ^ 2 * a₀))), hc.1, hc.2.1, α,
    Bs, max ϱ₁ (max ϱ₂ (max ϱ₃ (max ϱa Z))),
    max ν₁ (max ν₂ (max ν₃ (max ν₅ (max ν₆ (12 * L + 16 * Fintype.card ι + 16))))), hα.1, hα.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W hW S hS hSsep QS hQS φm Bφ hBφ hBφs hφ hreal
      Ξ hΞ c₁ c₂ ↦ ?_⟩
  subst hΞ
  have hN1 : ν₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : ν₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : ν₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN))
  have hN5 : ν₅ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN6 : ν₆ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have hN12 : 12 * L + 16 * Fintype.card ι + 16 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN))))
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ3 : ϱ₃ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hϱ))
  have hϱa : ϱa ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)))
  have hϱZ : Z ≤ ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)))
  have hR := hZ ϱ hϱZ
  have r1 := hR.2.2.2.2.2
  have hNs := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hWle : ∀ β : ℝ, α ≤ β → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        β / layerScale L k Ω p.site ^ 2 := fun β hβ p ↦
    (hW p).trans (div_le_div_of_nonneg_right hβ (sq_nonneg _))
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j h1 h2 x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱa (pow_nonneg (Nat.cast_nonneg L) j)).trans_lt
        (hsep j h1 h2 x hx y hy)
  have hQ := hMq.2 N K k Ω hgeom hkK hN3 ϱ hϱ3 hsep o ho ho' W (hWle α₁ hα1) S hS QS hQS
  have hT := fun v ↦ h63.2.2.2 N K hNs.1 hNs.2.1 hN1 k Ω o hkK hgeom hNs.2.2.1 ho ho' ϱ hϱ1 hsep
    contourFamily isContourChoice_contourFamily W S hS hSsep (fun p _ ↦ hWle ε₁ hα2 p) _ rfl
    φm Bφ hBφ (hBφs.trans hBs1) hφ hreal _ rfl v
  have hD := (h404.2.2 N K hNs.1 hNs.2.1 hN2 k Ω o hkK hgeom hNs.2.2.1 ho ho' ϱ hϱ2 hsep
    contourFamily isContourChoice_contourFamily W S hS hSsep (fun p _ ↦ hWle ε₂ hα3 p) QS hQS
    φm Bφ hBφ (hBφs.trans hBs2) hφ hreal _ rfl).2
  have hHa := hA.2.2.2 N K k Ω hgeom hkK hsepa o ho ho' contourFamily
    isContourChoice_contourFamily W α hα.1.le hα4 hW
  have hXi := fun w ↦ HX N K hN5 hkK hgeom.nested hR.2.2.2.1 hR.2.2.2.2.1 hsep W α hα.1.le hα5
    (le_refl _) (fun p _ ↦ hW p) φm Bφ hBφ hφ hreal w
  have hH := H6 N K hN6 hkK hgeom.nested hR.2.2.1 hsep W α hα.1.le hα6 (le_refl _)
    (fun p _ ↦ hW p) φm hreal
  have hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 W) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        4 * (∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * α / layerScale L k Ω p.site ^ 2 :=
    fun p ↦ norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb hW p
  exact blockNorm_inv_lineCovariance_on_gaugeAverage_le b τ htr hb hgeom ho ho' hS
    (fun x hx y hy ↦ Nat.one_lt_cast.1 (hR.1.trans_lt (hSsep x hx y hy))) W ha.le hA.1 hHa.2.1
    (fun S' hS' ↦ (hHa.2.2 S' hS').1) QS hQS _ rfl hQ _ _ hH h63.1 hT hα.1.le
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg L) (Real.sqrt_nonneg _)) (mul_nonneg hX.1 hBφ))
    hsep r1.1 r1.2.1 r1.2.2.1 hR.2.1 r1.2.2.2.1 (fun p _ ↦ hW p) hXi (mul_nonneg hCad0 hα.1.le)
    hU hNs.2.2.2 one_pos r1.2.2.2.2.1 hq.1.le rfl rfl
    ((add_lt_add hα.2.2.2.2.1 ((mul_comm q _).trans_lt hq.2)).trans_le (by norm_num))
    (hα.2.2.2.2.2 Bφ hBφ hBφs) h4.1.le hD (half_pos h4.2.1) (by linarith only)
    r1.2.2.2.2.2 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 c₁ c₂

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_pos_le_and_sqrt_lt_and_two_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pos_le_and_sqrt_lt_and_two_mul_le

/-- info:
'LatticeGauge.Multiscale.exists_forall_le_lineCovariance_radius'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_forall_le_lineCovariance_radius

/-- info:
'LatticeGauge.Multiscale.exists_lineCovariance_constants_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_lineCovariance_constants_pos

/-- info:
'LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_on_gaugeAverage_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_inv_lineCovariance_on_gaugeAverage_le

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_gaugeAverage_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_gaugeAverage_le
