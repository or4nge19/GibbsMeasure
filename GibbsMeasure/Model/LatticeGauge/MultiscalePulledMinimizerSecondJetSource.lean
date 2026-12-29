/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumn
public import GibbsMeasure.Model.LatticeGauge.MultiscaleMinimizerSecondJet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameDivergenceValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupFormValue

/-!
# The source of the correction at `Δ_a - Δ^{(2)}`

T. Bałaban, CMP 99 (1985), 389. With `Ξ` the matrix of the second jets of the averages at a small
real multiplier (the print's `Δ^{(2)}` of (3.134), (3.136)), `T₁ = G⁻¹(Qb) + Δ' - Ξ` and
`H₁m = H(T₁⁻¹) diag(L^{j})`, this file bounds the columns `𝒲₁ᴴ H₁m e_c` of the source of the
correction of the columns of the print's `H₁` ((3.129)), `𝒲₁ = (H - Ξ) D G′⁻¹ R`.

* `exists_norm_conjTranspose_constrainedMinimizer_sub_le_of_plaquette`,
  `exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_sub_le`: the part `R G′ (H D)ᴴ`
  on `H₁m e_c`, as a reduction to the numeric regime and with that regime discharged.
* `norm_euclideanField_landau_conjTranspose_sub_mul_mulVec_le`: the split at `H - Ξ`.
* `exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le`:
  `‖(𝒲₁ᴴ H₁m e_c)(z)‖ ≤ (C_B ε_J + C_B′ B_φ) m_c^{-d} ℓ(z)⁻¹ e^{-(μ/256) D(z, a_c)}`.

Readings as in `MultiscalePulledMinimizerSecondJetValue`.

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

omit [DecidableEq κ] in
/-- **The source at `H - Ξ` splits**: for a Hermitian `Ξ`, a bound `B₁` of `R G′ (H D)ᴴ h` and a
bound `B₂` of `R G′ Dᴴ (Ξ h)` at `z` give the bound `B₁ + B₂` of `R G′ ((H - Ξ) D)ᴴ h` at `z`. -/
theorem norm_euclideanField_landau_conjTranspose_sub_mul_mulVec_le {n : ℕ} [NeZero n]
    (Rl : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Gi : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (h : ((ι → ZMod n) × ι) × κ → ℂ) (hΞ : Ξ.IsHermitian) (z : ι → ZMod n) {B₁ B₂ : ℝ}
    (h₁ : ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) z‖ ≤ B₁)
    (h₂ : ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (Rl *ᵥ fun y ↦ (Gi *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ h))) y.1) ⟨w, mem_univ _⟩) z‖ ≤ B₂) :
    ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
      (Rl *ᵥ fun y ↦ (Gi *ᵥ (((Hs - Ξ) * D)ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) z‖ ≤ B₁ + B₂ := by
  have hc : ((Hs - Ξ) * D)ᴴ *ᵥ h = (Hs * D)ᴴ *ᵥ h - Dᴴ *ᵥ (Ξ *ᵥ h) := by
    rw [Matrix.sub_mul, conjTranspose_sub, sub_mulVec, conjTranspose_mul Ξ D, hΞ.eq,
      mulVec_mulVec]
  have hR : ∀ A B : (ι → ZMod n) × κ → ℂ, (Rl *ᵥ fun y ↦ (A - B) y.1) =
      (Rl *ᵥ fun y ↦ A y.1) - (Rl *ᵥ fun y ↦ B y.1) := fun A B ↦
    mulVec_sub Rl (fun y ↦ A y.1) (fun y ↦ B y.1)
  have he : (fun w : (ι → ZMod n) × κ ↦
      (Rl *ᵥ fun y ↦ (Gi *ᵥ (((Hs - Ξ) * D)ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) =
      (fun w : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ h)) y.1) ⟨w, mem_univ _⟩) -
        fun w : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ (Gi *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ h))) y.1) ⟨w, mem_univ _⟩ := by
    rw [hc, mulVec_sub, hR]
    rfl
  rw [he, euclideanField_sub]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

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
/-- **The columns `R G′ (H D)ᴴ H₁m e_c` at `T₁ = G⁻¹(Qb) + Δ' - Ξ`**, a REDUCTION to the numeric
regime of `IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le` at
`E = Δ' - Ξ`, `e = c_H ε + C_Ξ B_φ` (discharged in
`exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_sub_le`): the bound of
`exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le_of_plaquette` for every real
multiplier of class `B_φ`. -/
theorem exists_norm_conjTranspose_constrainedMinimizer_sub_le_of_plaquette
    [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Cρ KQ cH CΞ : ℝ, 0 ≤ Cρ ∧ 0 ≤ KQ ∧ 0 ≤ cH ∧ 0 ≤ CΞ ∧
    ∃ K₃ c_p₃ δ₃ c_g₃ c_K₃ lam₃ lamK₃ K₃' c_g₃' c_K₃' lam₃' lamK₃' CW lamW : ℝ,
    0 < K₃ ∧ 0 ≤ c_p₃ ∧ 0 < δ₃ ∧ 0 ≤ c_g₃ ∧ 0 ≤ c_K₃ ∧ 0 < lam₃ ∧ 0 < lamK₃ ∧ 0 < K₃' ∧
    0 ≤ c_g₃' ∧ 0 ≤ c_K₃' ∧ 0 < lam₃' ∧ 0 < lamK₃' ∧ 0 ≤ CW ∧ 0 < lamW ∧
    ∀ q₂ : ℝ, 0 < q₂ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam₃ → 4 * ν ≤ lamK₃ → 4 * ν ≤ lam₃' → 4 * ν ≤ lamK₃' →
      Real.log L / (ϱ - 1) ≤ ν → 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε + CΞ * Bφ) ≤ (4 * K₃)⁻¹ →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * (cH * ε + CΞ * Bφ) ≤ (4 * K₃')⁻¹ →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K₃ * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε + CΞ * Bφ) *
                Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₃)⁻¹ / 4 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
              (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K₃' * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * (cH * ε + CΞ * Bφ) *
                Real.exp (2 * ν * (((2 * (Fintype.card ι + 1)
                  * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₃')⁻¹ / 4 →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ₃ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * (cH * ε + CΞ * Bφ)) *
            Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2
                * Fintype.card ι))) ≤ 1 / 2 →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) →
      ∀ δ₁ δ₂ : ℝ, δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)))) →
      δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
        Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) → δ₁ + δ₂ < 1 →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      ∀ cC y₀ a₃ : ℝ,
      cC = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * (Cρ * ε)) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2) →
      y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (((t / 2) + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
            + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) →
      a₃ = 2 * (4 * K₃') * Real.exp (2 * Fintype.card ι * t) *
        layerSumConst (Fintype.card ι) L (t / 2) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2) →
      2 * Fintype.card ι * Real.log L ≤
        min (μ / 8)
          (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2 * a₃))) / 2) / 2 / 2
              * (ϱ - 1) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      let F₃ : ℝ := 1 + √(Fintype.card ι) * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let r₃ : ℝ := min (μ / 8) (min ((t / 2) / 2) (Real.exp 1 * (t / 2) / (4 * cC * (y₀ ^ 2
          * a₃))) / 2)
      let KH : ℝ := 2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * F₃ *
          layerSumConst (Fintype.card ι) L (μ / 8) *
          (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
              + Fintype.card ι))) *
          (2 * cC * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (r₃ / 2))
      r₃ / 32 ≤ lamW →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ lam : ℝ, lam ≤ r₃ / 32 → ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                (Qb.submatrix id
                  (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          CW * εJ * (KH * Real.exp (r₃ / 4 * Fintype.card ι) *
            (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) * layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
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
  refine (hΦ.exists_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hCad hρ hL2
    ha).elim fun K₃ h ↦ h.elim fun c_p₃ h ↦ h.elim fun δ₃ h ↦ h.elim fun c_g₃ h ↦
      h.elim fun c_K₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun lamK₃ h ↦ h.elim fun ϱK h ↦
      h.elim fun εK h ↦ h.elim fun ν₀ h ↦ h.elim fun K₃' h ↦ h.elim fun c_g₃' h ↦
      h.elim fun c_K₃' h ↦ h.elim fun lam₃' h ↦ h.elim fun lamK₃' h ↦ h.elim fun ϱK' h ↦
      h.elim fun εK' h ↦ h.elim fun CW h ↦ h.elim fun lamW h ↦ h.elim fun ϱW h ↦
      h.elim fun εW h ↦ h.elim fun νW hTc ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL ha).elim
    fun KQ h ↦ h.elim fun _CΞ hQc ↦ ?_
  obtain ⟨cH, CΞ, hcH, hCΞ, αE, ϱE, νE, hαE, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hKQ := hQc.1
  have H7 := hQc.2.2
  refine ⟨4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖, KQ, cH, CΞ, hCad, hKQ, hcH, hCΞ,
    K₃, c_p₃, δ₃, c_g₃, c_K₃, lam₃, lamK₃, K₃', c_g₃', c_K₃', lam₃', lamK₃', CW, lamW,
    hTc.1, hTc.2.1, hTc.2.2.1, hTc.2.2.2.1, hTc.2.2.2.2.1, hTc.2.2.2.2.2.1, hTc.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hϱK := hTc.2.2.2.2.2.2.2.1
  have hεK := hTc.2.2.2.2.2.2.2.2.1
  have hϱK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεK' := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hεW := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have HW := hTc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro q₂ hq₂
  refine (H7 q₂ hq₂).elim fun α₁ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ h7 ↦ ?_
  have hα₁ := h7.1
  have H7q := h7.2
  refine ⟨min (min (min εK εK') αE) (min εW α₁),
    max (max (max (max ϱK ϱK') ϱE) (max ϱW ϱ₂)) (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * (L : ℝ)) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)))),
    max (max (max ν₀ νW) νE) (max ν₂ (12 * L + 16 * Fintype.card ι + 16)),
    lt_min (lt_min (lt_min hεK hεK') hαE) (lt_min hεW hα₁), ?_⟩
  intro N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW φm Bφ hBφ0 hφ hφr Ξ hΞ
    ν hν hνl hνK hνl' hνK' hθ hcondν hβe hβe'
    t ht ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ hcond' cC y₀
    a₃ hc hy₀ ha₃ hθC hθH hcondH εJ hεJ hJ F₃ r₃ KH hrW Qb hQb lam hlam c₁ z
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs
  obtain ⟨⟨⟨⟨hϱK1, hϱK'1⟩, hϱE⟩, ⟨hϱW1, hϱ₂1⟩⟩, hϱA5, hϱA₂, hϱA₃, hϱR⟩ := hϱ
  obtain ⟨⟨⟨hN₀, hNW⟩, hNE⟩, ⟨hN₂, hN12⟩⟩ := hN
  obtain ⟨⟨⟨hεK1, hεK'1⟩, hεE⟩, ⟨hεW1, hα₁1⟩⟩ := hεs
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN12
  have hϱA : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ := by linarith only [hϱA5]
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα₁1 (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₂1 hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have He := HE N K k Ω hgeom hkK hNE ϱ hϱE hsep W ε hε0 hεE hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  have he : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have hW' := HW N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 hN₀ (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK1 hV.2.2.2 hϱK'1 hϱA hϱA₂ hϱA₃ hsep contourFamily
    isContourChoice_contourFamily W ε hε0 hεK1 hεK'1 hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν
    hcondν ν hν hνl hνK hθ hνl' hνK' hcondν Qb q₂ KQ hq₂.le hKQ Hc.1 Hc.2.1 Hc.2.2.1
    (hessianCurlDefect b τ htr hb W - Ξ) _ he He.1 He.2 hβe
    hβe' t ht.le ht1 htν hbud hbud' μ hμ hμt hμδ hμν hθμ hcondμ hsmall hcond8 δ₁ δ₂ hδ₁ hδ₂ hδ
    (t / 2) (half_pos ht) (le_of_eq (by ring)) hcond' cC y₀ a₃ hc hy₀ ha₃ hθC hθH hcondH hNW
    hϱW1 hεW1 εJ hεJ hJ hrW
  have hg : ∀ r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ, (Pi.single c₁
      1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) r' ≠ 0 → r'.1 =
          c₁.1 := by
    intro r' hr'
    by_contra hne
    exact hr' (Pi.single_eq_of_ne (fun h ↦ hne (congrArg Prod.fst h)) 1)
  have h1 := hW' c₁.1 (Pi.single c₁ 1) hg z
  have hs : √(∑ r', ‖(Pi.single c₁ 1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k
      Ω × κ → ℂ) r'‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c₁ fun r' hr' ↦ by simp [Pi.single_eq_of_ne hr']]
    simp
  have hX := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
  rw [hs, mul_one] at hX
  refine h1.trans (le_of_eq_of_le (by rw [hs, mul_one])
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hlam
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))) hX))

open scoped Matrix.Norms.L2Operator in
/-- **The columns `R G′ (H D)ᴴ H₁m e_c` on the whole torus, at every small rate**: for `L ≥ 3`
and `a > 0` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C_B ≥ 0`, `B_* > 0`,
`ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the
background and the multiplier, with
`‖(R G′ (H D)ᴴ H₁m e_c)(z)‖ ≤ C_B ε_J m_c^{-d} ℓ(z)⁻¹ e^{-(μ/256) D(z, a_c)}` at every background
with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `ε ≤ ε_*`, current at most `ε_J ℓ⁻³` and real multiplier with
`B_φ ≤ B_*`. -/
theorem exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_sub_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ CB Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ CB ∧ 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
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
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                (Qb.submatrix id
                  (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          CB * εJ * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1n : 1 ≤ L := by omega
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_conjTranspose_constrainedMinimizer_sub_le_of_plaquette b τ htr
    hb (ι := ι) hL ha proj hproj).elim fun Cρ h ↦ h.elim fun KQ h ↦ h.elim fun cH h ↦
      h.elim fun CΞ hX ↦ ?_
  have hCρ := hX.1
  have hKQ := hX.2.1
  have hcH := hX.2.2.1
  have hCΞ := hX.2.2.2.1
  refine hX.2.2.2.2.elim fun K₃ h ↦ h.elim fun c_p₃ h ↦ h.elim fun δ₃ h ↦ h.elim fun c_g₃ h ↦
    h.elim fun c_K₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun lamK₃ h ↦ h.elim fun K₃' h ↦
    h.elim fun c_g₃' h ↦ h.elim fun c_K₃' h ↦ h.elim fun lam₃' h ↦ h.elim fun lamK₃' h ↦
    h.elim fun CW h ↦ h.elim fun lamW hY ↦ ?_
  have hK₃ := hY.1
  have hcp := hY.2.1
  have hδ₃ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₃' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hCW := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlamW := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₃)⁻¹ (4 * K₃')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L hL1n hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃ * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K₃' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₃)⁻¹ / 4) ((4 * K₃')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅ + CΞ * B₀) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g₃ * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K₃ * layerSumConst (Fintype.card ι) L ν) +
        (c_g₃' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K₃' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (add_nonneg (mul_nonneg hcH hεc.le) (mul_nonneg hCΞ hB₀.le)) (by positivity)
    hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L hL1n (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : ℝ, a₃ = 2 * (4 * K₃') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₃0 : 0 < a₃ := by
    rw [ha₃]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₃ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ₃ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃)))) (256 * lamW)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ₃ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμW : μ ≤ 256 * lamW := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκμ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hPn : 0 ≤ 2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
        layerSumConst (Fintype.card ι) L (μ / 8) *
        (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι))) := by positivity
  have hLp : 0 ≤ (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    Real.rpow_nonneg (Nat.cast_nonneg L) _
  have hdd : 0 ≤ 2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2) :=
    mul_nonneg (by positivity) (layerSumConst_nonneg _ _ _)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH hCΞ
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨CW * (2 * c_p₃ * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₃)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p₃ * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K₃ * layerSumConst (Fintype.card ι) L ν) *
            (c_g₃ * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
        layerSumConst (Fintype.card ι) L (μ / 8) *
        (KQ * Real.exp (μ / 8 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι))) * (2 * cs * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * (Fintype.card ι : ℝ) * layerSumConst (Fintype.card ι) L (μ / 8 / 2)) *
      Real.exp (μ / 8 / 4 * Fintype.card ι)), min B₀ B₄, min (min (min εP ε₃) ε₅) ε₄,
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₃))))
          (1 + 2 * 8 * Real.log L / (μ / 4)))),
    νP, mul_nonneg hCW (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hPn
      (mul_nonneg (mul_nonneg two_pos.le hcs.le) hLp)) (sq_nonneg _)) hdd) (Real.exp_pos _).le),
    lt_min hB₀ hB₄, lt_min hεc hε₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hJ Qb hQb φm Bφ hBφ0 hBφs hφ
      hφr Ξ hΞ c₁ z ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans (min_le_right _ _)
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₃))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have hBφB₀ : Bφ ≤ B₀ := hBφs.trans (min_le_left _ _)
  have hBφB₄ : Bφ ≤ B₄ := hBφs.trans (min_le_right _ _)
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εP ε₃) ε₅ + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hε' hcH) (mul_le_mul_of_nonneg_left hBφB₀ hCΞ)
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep W ε hε0 hεP' hW φm Bφ hBφ0 hφ hφr Ξ hΞ
    ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    ((HQ ε Bφ hε0 hε₃' hBφ0 hBφB₀).trans (min_le_left _ _))
    ((HQ ε Bφ hε0 hε₃' hBφ0 hBφB₀).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε + CΞ * Bφ) hε0 hε' he0 he1))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε + CΞ * Bφ) hε0 hε' he0 he1))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (HS ε Bφ hε0 hε₄' hBφ0 hBφB₄) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₃ rfl hy₀ ha₃
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) εJ hεJ0 hJ (by rw [hrH]; linarith only [hμW]) Qb hQb
    (μ / 8 / 32) (le_of_eq (by rw [hrH])) c₁ z
  exact le_mul_mul_of_rate_eq_of_le (layerSumConst (Fintype.card ι) L) hrH hHc.2.2 hCW hεJ0 hPn
    hLp (sq_nonneg _) hdd (inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _))
    (zpow_nonneg (layerScale_pos hL1n _).le _) (Real.exp_pos _).le key

open scoped Matrix.Norms.L2Operator in
/-- **The source `𝒲₁ᴴ H₁m e_c` on the whole torus, at every small rate**: for `L ≥ 3` and
`a > 0` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C_B, C_B′ ≥ 0`, `B_* > 0`,
`ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the
background and the multiplier, with
`‖(𝒲₁ᴴ H₁m e_c)(z)‖ ≤ (C_B ε_J + C_B′ B_φ) m_c^{-d} ℓ(z)⁻¹ e^{-(μ/256) D(z, a_c)}`,
`𝒲₁ᴴ = R G′ ((H - Ξ) D)ᴴ`, under the hypotheses of
`exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_sub_le`. Proof: that bound for
`R G′ (H D)ᴴ`, and for `R G′ Dᴴ Ξ` the value of `H₁m e_c`
(`exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le`), `Ξ : X_0 → C_Ξ B_φ X_{-2}`
(`norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup` with conclusions (5), (6) of
`exists_towerLevelLineSum_rows_of_plaquette`) and `R G′ D* : X_{-2} → Y_{-1}`
(`IsUniformAveragingFrame.exists_norm_landau_inv_conjTranspose_zpow_le`). -/
theorem exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le
    [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ CB CB' Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ CB ∧ 0 ≤ CB' ∧ 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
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
      ∀ (c₁ : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
          k Ω × κ) (z : ι → ZMod (towerSize L N K)),
        ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          (((torusHessianMatrix b τᵣ W - Ξ)
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ fun b' ↦
            ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
                    z 𝒜)) Qb a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
                (Qb.submatrix id
                  (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                  (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
                Pi.single c₁ 1) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
          (CB * εJ + CB' * Bφ) * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω z ^ (-1 : ℤ) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
              (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
                else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL2 : 2 ≤ L := by omega
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Ca, lama, ϱa, εa, νa, hCa, hlama, hεa, Ha⟩ :=
    hΦ.exists_norm_landau_inv_conjTranspose_zpow_le hγ hε₀ hC hCad hρ hL2 ha (-2)
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  obtain ⟨lam₁, C, hlam₁, hC₁, Bs₁, εs₁, ϱs₁, νs₁, hBs₁, hεs₁, H1⟩ :=
    exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  obtain ⟨μ₂, hμ₂, H2⟩ := exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_sub_le
    b τ htr hb (ι := ι) hL ha proj hproj
  refine ⟨min μ₂ (min (256 * lam₁) (256 * lama)),
    lt_min hμ₂ (lt_min (by positivity) (by positivity)), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨CB, Bs₂, εs₂, ϱs₂, νs₂, hCB, hBs₂, hεs₂, H2'⟩ := H2 μ hμ (hμ₀.trans (min_le_left _ _))
  have hr0 : 0 ≤ μ / 8 / 32 := by positivity
  have hr₁ : μ / 8 / 32 ≤ lam₁ := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hra : μ / 8 / 32 ≤ lama := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  refine ⟨CB, Ca * (Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) * CΞ *
      (C * Real.exp (μ / 8 / 32 * Fintype.card ι))), min Bs₂ Bs₁,
    min (min εs₂ εs₁) (min εa α₁),
    max (max ϱs₂ ϱs₁) (max ϱa (max ϱ₂ (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L))),
    max (max νs₂ νs₁) (max νa ν₁), hCB,
    mul_nonneg hCa (mul_nonneg (mul_nonneg (Real.exp_pos _).le hCΞ)
      (mul_nonneg hC₁ (Real.exp_pos _).le)),
    lt_min hBs₂ hBs₁, lt_min (lt_min hεs₂ hεs₁) (lt_min hεa hα₁),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hJ Qb hQb φm Bφ hBφ0 hBφs hφ
      hφr Ξ hΞ c₁ z ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hBφs
  obtain ⟨⟨hϱs₂, hϱs₁⟩, hϱa, hϱ₂, hϱR⟩ := hϱ
  obtain ⟨⟨hN₂, hN₁⟩, hNa, hN₇⟩ := hN
  obtain ⟨⟨hε₂, hε₁⟩, hεa', hα⟩ := hεs
  obtain ⟨hB₂, hB₁⟩ := hBφs
  have key2 := H2' N K k Ω hgeom hkK hN₂ ϱ hϱs₂ hsep W ε hε0 hε₂ hW εJ hεJ0 hJ Qb hQb φm Bφ hBφ0
    hB₂ hφ hφr Ξ hΞ c₁ z
  have hs1 : √(∑ r, ‖(Pi.single c₁ 1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
      k Ω × κ → ℂ) r‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c₁ fun r hr ↦ by
        rw [Pi.single_eq_of_ne hr, norm_zero, zero_pow two_ne_zero],
      Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one]
  have H1' := H1 N K k Ω hgeom hkK hN₁ ϱ hϱs₁ hsep W ε hε0 hε₁ hW Qb hQb φm Bφ hBφ0 hB₁ hφ hφr Ξ
    hΞ c₁.1 (Pi.single c₁ 1) (fun r hr ↦ Classical.byContradiction fun h ↦
      hr (Pi.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)) 1))
  have hm : 0 ≤ (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  have hA0 : 0 ≤ C * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (μ / 8 / 32 * Fintype.card ι) := mul_nonneg (mul_nonneg hC₁ hm) (Real.exp_pos _).le
  have hv : ∀ y : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (fun b' ↦
        ((constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c
              z 𝒜)) Qb a +
          (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹
            (Qb.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c₁ 1)
          ⟨b', Or.inl (mem_univ _)⟩) y‖ ≤
        C * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (μ / 8 / 32 * Fintype.card ι) * layerScale L k Ω y.1 ^ (0 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1
            (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
              else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
                (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))))) := fun y ↦ by
    refine ((H1' y.1 y.2).trans_eq (by rw [hs1, mul_one])).trans ?_
    refine (mul_le_mul_of_nonneg_left (exp_neg_mul_layerDist_layerCorner_le hgeom hr0 hr₁ y.1 _)
      (mul_nonneg hC₁ hm)).trans_eq ?_
    rw [zpow_zero]
    ring
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱa (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  subst hΞ
  have Hc := H7q N K k Ω hgeom hkK hN₇ ϱ hϱ₂ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  have hJ2 := fun l ↦ norm_euclideanField_mulVec_le_zpow_of_mulVec_le_iSup hgeom hsep
    (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (Nat.cast_nonneg _) hϱR
    (mul_nonneg hCΞ hBφ0) _ (Hc.2.2.2.2.1 φm Bφ hBφ0 hφ) 0 hr0 _ _ hA0 hv l
  have hD := Ha N K k Ω hgeom hkK (Nat.zero_le _) hNa hsepa univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε0 hεa'
    hW (μ / 8 / 32) hr0 hra
    (if layer k Ω c₁.1.1.1.2 = c₁.1.1.1.1 then c₁.1.1.1.2
      else c₁.1.1.1.2 + (L ^ (c₁.1.1.1.1 : ℕ)) •
        (Pi.single c₁.1.1.2 1 : ι → ZMod (towerSize L N K))) _
    ((L : ℝ) ^ (0 : ℤ).natAbs *
      Real.exp (μ / 8 / 32 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L)) * (CΞ * Bφ) *
      (C * (((L : ℝ) ^ (c₁.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (μ / 8 / 32 * Fintype.card ι)))
    (fun l ↦ (hJ2 l).trans_eq (by rw [show (0 : ℤ) - 2 = -2 by norm_num])) z
  refine (norm_euclideanField_landau_conjTranspose_sub_mul_mulVec_le _ _ _ _ _ _
    (Hc.2.2.2.2.2 φm hφr) z key2 hD).trans (le_of_eq ?_)
  rw [show ((-2 : ℤ) + 1) = -1 by norm_num, show (0 : ℤ).natAbs = 0 from rfl, pow_zero]
  ring

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_landau_conjTranspose_sub_mul_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_landau_conjTranspose_sub_mul_mulVec_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_conjTranspose_constrainedMinimizer_sub_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_conjTranspose_constrainedMinimizer_sub_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_sub_le

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_rate_norm_gaugeDefect_sub_conjTranspose_constrainedMinimizer_sub_le
