/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsChartRegime
public import GibbsMeasure.Model.LatticeGauge.RetainedLevelBondRange

/-!
# The configuration `A₁′ - H D(A₁′)` of Proposition 6 satisfies (19)–(21)

T. Bałaban, CMP 102 (1985), 277, (19)–(21), (47), (115), (128)–(140), p. 299: the transformation
(47) applied to the critical configuration `A₁′` of Proposition 6 gives
`A₁′ - H D(A₁′) = (1 / iη) log U₁` with the conditions (19)–(21) at `ε₂ = O(1) C₁ B₃ ε₁`. Here at
the rows, a reduction to (128) for the two bounds of (19) in the norm `|·|_{(-3)}`.

## Main results

* `exists_linearizingMap_sub_regime_of_critical_of_datum`: (19)–(21) for `A′ - H D(A′)` at the
  scale `ε₁` of Proposition 6, from the Landau condition, the bounds of `A′` and `B`, and (128).
* `exists_linearizingMap_sub_regime_lift_of_rows`: the same at the critical configuration
  `A₁′ = 𝒜₁ (H₁ B) + H₁ B` of Proposition 6, with (20) in the datum `v`.
* `exists_linearizingMap_sub_regime_lift_of_rows_curved_witness`: at a curved background with a
  nonzero datum, the rows (20) of `A₁′ - H D(A₁′)` are nonzero.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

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

include htr hb in
/-- **(19)–(21) for `A′ - H D(A′)` at the scale `ε₁` of Proposition 6** (T. Bałaban, CMP 102
(1985), 277, (19)–(21), (47), (115), (128)–(140), p. 299): a REDUCTION to (128). With the constant
`E` chosen before the volume, in the setting of
`exists_norm_covariantLaplacian_le_of_critical_of_scale` (the Landau condition,
`‖A′‖ < (3 B₀ C₁ B₃ + 2 d L B₀ C₁) ε₁`, `|B| < 2 d L C₁ ε₁`), with `P = 1 + 3 B₀ + 2 d L (B₀ + 1)`
and `Q = 1 + C₁ + C₁ B₃`, the field `A₀ = A′ - H D(A′)` has `‖A₀‖ < E P Q ε₁` (the first two
bounds of (19) in the norm (43)), `L^{d (K - j)} v(Φ(A₀)) = Qb v(A′)` on the retained rows
((20)), `R D⋆ v(A₀) = 0` ((21)), and, given (128), `|D⋆D A₀|`, `|Δ_{U₀} A₀| ≤ E P Q ε₁ ℓ⁻³` (the
last two bounds of (19)). -/
theorem exists_linearizingMap_sub_regime_of_critical_of_datum [Nonempty ι]
    [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ r₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 < αs ∧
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
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2
        let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                (T (B - H (Dl B)))) A'
            (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
          (torusHessianMatrix b τᵣ W *ᵥ x) r
        Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 →
        ∀ B₀ C₁ B₃ ε₁ Bv : ℝ, 0 ≤ B₀ → 0 ≤ C₁ → 0 ≤ B₃ → α ≤ ε₁ →
        ‖A'‖ < 3 * B₀ * C₁ * B₃ * ε₁ + 2 * Fintype.card ι * L * B₀ * C₁ * ε₁ →
        (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
          (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖(Qb *ᵥ x) c‖ ≤ Bv) →
        Bv < 2 * Fintype.card ι * L * C₁ * ε₁ →
        ∀ A₀ : ScaledSup S, A₀ = A' - H (Dl A') →
        ‖A₀‖ < E * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε₁ ∧
        (∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) *
              b.ofSelfAdjoint.repr (Φ A₀ q.1.1 q.1.2) q.2 =
            (Qb *ᵥ x) (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) ∧
        Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
        ((∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb) *ᵥ x + f) = 0) →
          (∀ (y : ι → ZMod (towerSize L N K)) (ν : ι),
            ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
              E * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε₁ *
                (layerScale L K Ω y ^ 3)⁻¹) ∧
          ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
            ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun A₀ ⟨s.1, ν⟩) s.2) z‖ ≤
              E * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε₁ *
                (layerScale L K Ω z ^ 3)⁻¹) := by
  obtain ⟨C₉, hC₉, r₁, αs₁, ϱs₁, νs₁, hr₁, hαs₁, HU⟩ :=
    exists_norm_covariantLaplacian_le_of_critical_of_scale b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  obtain ⟨Kv, Ch, Kc, Kl, hKv, hCh, hKc, hKl, r₂, αs₂, ϱs₂, νs₂, hr₂, hαs₂, HA⟩ :=
    exists_linearizingMap_sub_rows_of_landau b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  have hr0 : 0 ≤ min r₁ r₂ := (lt_min hr₁ hr₂).le
  have hKvr := mul_nonneg hKv hr0
  have hKcr := mul_nonneg hKc hr0
  have hKlr := mul_nonneg hKl hr0
  have hE1 : 1 + Kv * min r₁ r₂ ≤
      1 + Kv * min r₁ r₂ + C₉ + Ch + Kc * min r₁ r₂ + Kl * min r₁ r₂ := by
    linarith only [hC₉, hCh, hKcr, hKlr]
  have hE2 : C₉ + Ch + Kc * min r₁ r₂ ≤
      1 + Kv * min r₁ r₂ + C₉ + Ch + Kc * min r₁ r₂ + Kl * min r₁ r₂ := by
    linarith only [hKvr, hKlr]
  have hE3 : C₉ + Kl * min r₁ r₂ ≤
      1 + Kv * min r₁ r₂ + C₉ + Ch + Kc * min r₁ r₂ + Kl * min r₁ r₂ := by
    linarith only [hKvr, hKcr, hCh]
  have hE0 : 0 ≤ 1 + Kv * min r₁ r₂ + C₉ + Ch + Kc * min r₁ r₂ + Kl * min r₁ r₂ := by
    linarith only [hC₉, hCh, hKvr, hKcr, hKlr]
  refine ⟨1 + Kv * min r₁ r₂ + C₉ + Ch + Kc * min r₁ r₂ + Kl * min r₁ r₂, hE0, min r₁ r₂,
    min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, lt_min hr₁ hr₂, lt_min hαs₁ hαs₂,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl T H A' hA' x f hLan B₀ C₁ B₃ ε₁ Bv hB₀ hC₁ hB₃ hαε hA'ε hv hBv A₀ hA₀
  have hA1 : ‖A'‖ < r₁ := hA'.trans_le (min_le_left _ _)
  have hA2 : ‖A'‖ < r₂ := hA'.trans_le (min_le_right _ _)
  have hrr : ‖A'‖ ≤ min r₁ r₂ := hA'.le
  have ha := HA N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
    (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS A' hA2 hLan
    A₀ hA₀
  have hε₁ : 0 ≤ ε₁ := hα.trans hαε
  have hY := mul_add_mul_le_mul_mul_mul_of_nonneg hB₀ hC₁ hB₃ hε₁
    (Nat.cast_nonneg (Fintype.card ι)) (Nat.cast_nonneg L)
  have hnY : ‖A'‖ ≤ (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε₁ :=
    hA'ε.le.trans hY
  refine ⟨lt_mul_mul_mul_of_le_add_mul_sq ha.1 (norm_nonneg _) hrr hA'ε hY hKv hE1, ha.2.1,
    ha.2.2.1, fun hfx ↦ ?_⟩
  have hu := HU N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS A' hA1 hLan hfx
    B₀ C₁ B₃ ε₁ Bv hB₀ hC₁ hB₃ hαε hA'ε.le hv hBv
  refine ⟨fun y ν ↦ ?_, fun z ν ↦ ?_⟩
  · exact le_mul_mul_mul_inv_pow_three_of_le_add_add
      (layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) y) (ha.2.2.2.1 y ν)
      (hu y ν) (norm_nonneg _) hrr hnY hCh hKc hE2
  · exact le_mul_mul_mul_inv_pow_three_of_le_add
      (layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) z) (ha.2.2.2.2 z ν)
      (hu z ν) (norm_nonneg _) hrr hnY hKl hE3

include htr hb in
/-- **The configuration `A₁′ - H D(A₁′)` of Proposition 6 satisfies (19)–(21)** (T. Bałaban,
CMP 102 (1985), 277, (19)–(21), (47), (111), (115)–(140), Proposition 6, p. 299): a REDUCTION to
(128) for the two bounds of (19) in `|·|_{(-3)}`. As
`exists_norm_covariantLaplacian_le_lift_of_rows` (its readings), for `ε₁ ≤ a₁`: the critical
configuration `A₁′ = 𝒜₁ (H₁ B) + H₁ B` has `Qb x = v` and `R D⋆ x = 0`, `x = v(A₁′)`, and
`A₀ = A₁′ - H D(A₁′)` has `‖A₀‖ < E (1 + C₁ + C₁ B₃) ε₁` (the first two bounds of (19) in the
norm (43)), `L^{d (K - j)} v(Φ(A₀)) = v` on the retained rows ((20) in the normalisation of
`Qb`), `R D⋆ v(A₀) = 0` ((21)) and, if `x` solves (128), `|D⋆D A₀|`,
`|Δ_{U₀} A₀| ≤ E (1 + C₁ + C₁ B₃) ε₁ ℓ⁻³` (the last two bounds of (19)); `E (1 + C₁ + C₁ B₃) ε₁`
is the print's `ε₂ = O(1) C₁ B₃ ε₁` for `C₁, B₃ ≥ 1`. -/
theorem exists_linearizingMap_sub_regime_lift_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ CJ E : ℝ, 0 < B₀ ∧ 0 ≤ CJ ∧ 0 ≤ E ∧ ∀ C₁ B₃ : ℝ, 0 < C₁ → 0 < B₃ →
    CJ ≤ C₁ * B₃ →
    ∃ a₄ a₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < a₄ ∧ 0 < a₁ ∧ 0 < αs ∧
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
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → α ≤ ε₁ → ε₁ ≤ a₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
            ∃ 𝒜₁ : ScaledSup S → ScaledSup S,
              AnalyticOnNhd ℂ 𝒜₁ (Metric.ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
              (∀ 𝔄 ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
                ‖𝒜₁ 𝔄‖ < ε₄ ∧ ‖𝒜₁ 𝔄‖ < 3 * B₀ * C₁ * B₃ * ε₁ ∧
                𝒜₁ 𝔄 + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    (fderiv ℂ V (𝒜₁ 𝔄 + 𝔄))) = 0 ∧
                ∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ →
                  A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃
                      (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = 𝒜₁ 𝔄) ∧
              ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ)
                (Bv : ℝ), (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
                Bv < 2 * Fintype.card ι * L * C₁ * ε₁ →
                ∃ HB : ScaledSup S, ((G HB = (v, 0) ∧ ∀ δ, G δ = 0 → β δ HB = 0) ∧
                  ∀ HB' : ScaledSup S, (G HB' = (v, 0) ∧ ∀ δ, G δ = 0 → β δ HB' = 0) → HB' = HB) ∧
                  HB ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁) ∧
                  (let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
                    b.ofSelfAdjoint.repr (ScaledSup.toFun (𝒜₁ HB + HB) ⟨r.1.1, r.1.2⟩) r.2
                  let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
                    fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
                        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                          (T (B - H (Dl B)))) (𝒜₁ HB + HB)
                      (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
                    (torusHessianMatrix b τᵣ W *ᵥ x) r
                  Qb *ᵥ x = v ∧ Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 ∧
                  ∀ A₀ : ScaledSup S, A₀ = 𝒜₁ HB + HB - H (Dl (𝒜₁ HB + HB)) →
                    ‖A₀‖ < E * (1 + C₁ + C₁ * B₃) * ε₁ ∧
                    (∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
                      (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) *
                          b.ofSelfAdjoint.repr (Φ A₀ q.1.1 q.1.2) q.2 =
                        v (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) ∧
                    Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                      b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
                    ((∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W +
                        D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ x + f) = 0) →
                      (∀ (y : ι → ZMod (towerSize L N K)) (ν : ι),
                        ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
                          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
                          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                            (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
                          E * (1 + C₁ + C₁ * B₃) * ε₁ * (layerScale L K Ω y ^ 3)⁻¹) ∧
                      ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
                        ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
                          torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
                            (ScaledSup.toFun A₀ ⟨s.1, ν⟩) s.2) z‖ ≤
                          E * (1 + C₁ + C₁ * B₃) * ε₁ * (layerScale L K Ω z ^ 3)⁻¹)) := by
  obtain ⟨B₀, CJ, _C₃, hB₀, hCJ, -, H10⟩ := exists_norm_covariantLaplacian_le_lift_of_rows b τ htr
    hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨E₀, hE₀, r₀, αs₇, ϱs₇, νs₇, hr₀, hαs₇, HV⟩ :=
    exists_linearizingMap_sub_regime_of_critical_of_datum b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  have hEP : 0 ≤ E₀ * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)) := by positivity
  refine ⟨B₀, CJ, E₀ * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)), hB₀, hCJ, hEP,
    fun C₁ B₃ hC₁ hB₃ hCJ₁ ↦ ?_⟩
  obtain ⟨a₄, a₁, αs, ϱs, νs, ha₄, ha₁, hαs, H10b⟩ := H10 C₁ B₃ hC₁ hB₃ hCJ₁
  have hden : 0 < 3 * B₀ * C₁ * B₃ + 2 * Fintype.card ι * L * B₀ * C₁ := by positivity
  refine ⟨a₄, min a₁ (r₀ / (3 * B₀ * C₁ * B₃ + 2 * Fintype.card ι * L * B₀ * C₁)),
    min αs αs₇, max ϱs ϱs₇, max νs νs₇, ha₄, lt_min ha₁ (div_pos hr₀ hden), lt_min hαs hαs₇,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V β G hGdef Y₃ 𝔊 h𝔊K h𝔊 ε₁ ε₄ hε₁ hαε hε₁a hε₄ hε₄'
  obtain ⟨𝒜₁, han, hsol, hlift⟩ := H10b N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    ((le_max_left _ _).trans hϱ) W α hα (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D
    hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef 𝔊 h𝔊K h𝔊 ε₁ ε₄ hε₁ hαε (hε₁a.trans (min_le_left _ _))
    hε₄ hε₄'
  refine ⟨𝒜₁, han, hsol, fun v Bv hv hBv ↦ ?_⟩
  obtain ⟨HB, hHB, hball, hx⟩ := hlift v Bv hv hBv
  refine ⟨HB, hHB, hball, ?_⟩
  intro x f
  have hs := hsol HB hball
  have hlt : ‖𝒜₁ HB + HB‖ <
      3 * B₀ * C₁ * B₃ * ε₁ + 2 * Fintype.card ι * L * B₀ * C₁ * ε₁ :=
    (norm_add_le _ _).trans_lt (add_lt_add hs.2.1 (mem_ball_zero_iff.1 hball))
  have hA' : ‖𝒜₁ HB + HB‖ < r₀ :=
    hlt.trans_le ((le_of_eq (by ring)).trans
      ((le_div_iff₀ hden).1 (hε₁a.trans (min_le_right _ _))))
  have hQx : Qb *ᵥ x = v := hx.1
  have hLan : Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 := hx.2.1
  have hv' : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
      (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖(Qb *ᵥ x) c‖ ≤ Bv := fun c ↦ by
    rw [hQx]
    exact hv c
  have hV := HV N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
    (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS (𝒜₁ HB + HB)
    hA' hLan B₀ C₁ B₃ ε₁ Bv hB₀.le hC₁.le hB₃.le hαε hlt hv' hBv
  refine ⟨hQx, hLan, fun A₀ hA₀ ↦ ?_⟩
  have hw := hV A₀ hA₀
  exact ⟨hw.1, fun q ↦ (hw.2.1 q).trans (congrFun hQx _), hw.2.2.1, hw.2.2.2⟩

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The rows (20) of `A₁′ - H D(A₁′)` are active at a curved background**: for `L ≥ 3` and
`μ₀ < ν₀` there are a depth-one torus, `α > 0` and a constant field `W` of `2 × 2` unitaries whose
`(μ₀, ν₀)` plaquette is nowhere `1`, in the class (14) at `α` on the domains `Ω = univ`, such that
for the objects of `exists_linearizingMap_sub_regime_lift_of_rows` there is a field `A′` with
`R D⋆ v(A′) = 0` for which every `A₀ = A′ - H D(A′)` has `Φ(A₀) ≠ 0` and `R D⋆ v(A₀) = 0`. The
field `A′` is the critical configuration `A₁′ = 𝒜₁ (H₁ B) + H₁ B` of that theorem at a datum
`v ≠ 0`, at its thresholds (`exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness`), and
`Φ(A₀) ≠ 0` is its (20) at a retained row where `v ≠ 0` (`retainedLevelBond_surjective`).

Exercises: (i) the premises of `exists_linearizingMap_sub_regime_lift_of_rows` jointly at its
thresholds, hence those of `exists_linearizingMap_sub_regime_of_critical_of_datum` and
`exists_linearizingMap_sub_rows_of_landau` at `A₁′` (except (128)); (iii) the curvature, `α > 0`
and `Φ(A₀) ≠ 0` in the same example. Not (ii): an `A′` with these properties also comes from the
lift `H₁ B` alone. Not shown: (128), owed by T01-CHART (N19 → T40); a proper domain; a depth
above `1`. -/
theorem exists_linearizingMap_sub_regime_lift_of_rows_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ (N : ℕ) (ϱ α : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄),
      0 < α ∧ (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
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
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (1 - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι × ι) 𝕄,
        S = covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) W
          (fun l ↦ (L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω l)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω d.1) ^ 2)
          (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j → 𝕄 := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L (N + 1) 1 Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀)
        let H := retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀
        ∃ A' : ScaledSup S,
          Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
          ∀ A₀ : ScaledSup S, A₀ = A' - H (Dl A') → Φ A₀ ≠ 0 ∧
            Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨B₀, CJ, _E, hB₀, hCJ, -, H11⟩ := exists_linearizingMap_sub_regime_lift_of_rows b τ htr
    hb (ι := ι) (κ := κ) hL ha proj hproj
  have hB₃ : (0 : ℝ) < CJ + 1 := by linarith only [hCJ]
  obtain ⟨a₄, a₁, αs, ϱs, νs, ha₄, ha₁, hαs, H11b⟩ :=
    H11 1 (CJ + 1) one_pos hB₃ (by linarith only [hCJ])
  obtain ⟨N, ϱ, α, ε₁, ε₄, W, hN, hϱ, hα, hαα, hW3, hε₁, hαε, hε₁a, hε₄, hε₄', HW⟩ :=
    exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness b τ htr hb hL hμν ha proj hproj
      hB₀ one_pos hB₃ ha₄ ha₁ hαs ϱs νs
  refine ⟨N, ϱ, α, W, hα, hW3, fun Ω hΩu ↦ ?_⟩
  obtain ⟨hΩ, hmem, hv, HD⟩ := HW Ω hΩu
  obtain ⟨v, Bv, hv0, hvB, hBv⟩ := hv
  refine ⟨hΩ, hmem, fun hΩ' Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl H
  obtain ⟨⟨P, hP⟩, HP⟩ := HD hΩ' Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  obtain ⟨⟨G, hG⟩, HG⟩ := HP P hP
  obtain ⟨𝔊, h𝔊K, h𝔊⟩ := HG G hG
  obtain ⟨𝒜₁, -, -, hlift⟩ := H11b (N + 1) 1 1 hN ϱ Ω hΩ' hϱ W α hα.le hαα hmem Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hG 𝔊 h𝔊K h𝔊 ε₁ ε₄ hε₁ hαε hε₁a hε₄ hε₄'
  obtain ⟨HB, -, -, hx⟩ := hlift v Bv hvB hBv
  refine ⟨𝒜₁ HB + HB, hx.2.1, fun A₀ hA₀ ↦ ?_⟩
  have hw := hx.2.2 A₀ hA₀
  refine ⟨fun h0 ↦ ?_, hw.2.2.1⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hv0
  obtain ⟨s, hs⟩ := retainedLevelBond_surjective hΩ' (congrFun hΩu 0) c.1
  have hs' : retainedLevelBond hΩ' s.1 s.2 = c.1 := hs
  have h20 : (L : ℂ) ^ (Fintype.card ι * (1 - (s.1 : ℕ))) *
      b.ofSelfAdjoint.repr (Φ A₀ s.1 s.2) c.2 = v (retainedLevelBond hΩ' s.1 s.2, c.2) :=
    hw.2.1 (s, c.2)
  rw [h0, Pi.zero_apply, Pi.zero_apply, map_zero, Finsupp.zero_apply, mul_zero, hs'] at h20
  exact hc h20.symm

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_of_critical_of_datum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_of_critical_of_datum

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_lift_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_lift_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_lift_of_rows_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_lift_of_rows_curved_witness
