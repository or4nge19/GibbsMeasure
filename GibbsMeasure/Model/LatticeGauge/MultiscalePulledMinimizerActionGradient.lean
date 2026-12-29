/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChartCovariant
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient

/-!
# Proposition 4 of CMP 102 at the lift of the constrained minimiser: the compiled clauses

The operator `H` is the lift `retainedLift S b (retainedBonds L N K Ω) H₀` of the constrained
minimiser `H_π` (CMP 99, (3.126)) on the retained rows, `D` its linearising map (Proposition 3)
and `S` the space of the configuration norm (43), at the backgrounds of the class (14)
`U₀ ∈ 𝔘_k({Ω_j}, α)` at one constant `α`.

## Main results

* `exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet`: the first clause of
  (45) for the lift, the analyticity clause of Proposition 4 for `V` of (80), and the bound (86)
  of the term (85).
* `exists_retainedLift_remainder_spec_covariantGrad_curved_witness`: its hypotheses hold jointly at
  a curved background, with `α > 0`, a retained row and `H ≠ 0`.

The bounds of the terms (88)–(96) and the estimate (97)/(98) are owed by the curved Section D
family of `CurvedActionGradient`.

## References

* T. Bałaban, Comm. Math. Phys. 99 (1985), 389–434, (3.126).
* T. Bałaban, Comm. Math. Phys. 102 (1985), 277–309, (14), (43)–(46), (80)–(86), Proposition 4.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- The separation conditions on the rates `ζ = δ₀ / 4` and `ν = δ₀ / 2` (at `δ = δ₀ / 2`) of
`exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq`, for
`ϱ ≥ 2 + 128 (d + 4) x / δ₀`; there `x = log L` and `n = |d - 4|`. -/
theorem div_sub_one_le_rates_quarter_half_of_two_add_le {d x δ₀ ϱ n : ℝ} (hd : 0 ≤ d)
    (hn : n ≤ d + 4) (hx : 0 ≤ x) (hδ₀ : 0 < δ₀) (hϱ : 2 + 128 * (d + 4) * x / δ₀ ≤ ϱ) :
    x / (ϱ - 1) ≤ δ₀ / 4 / 2 ∧ 2 * d * x ≤ δ₀ / 4 / 2 / 4 / 2 * (ϱ - 1) ∧
      δ₀ / 4 + n * (x / (ϱ - 1)) ≤ δ₀ / 2 ∧ δ₀ / 2 + (d + 3) * (x / (ϱ - 1)) ≤ δ₀ ∧
      2 * d * x ≤ δ₀ / 2 / 2 * (ϱ - 1) := by
  have hq : 0 ≤ 128 * (d + 4) * x / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hx) hδ₀.le
  have hu : 0 < ϱ - 1 := by linarith
  have key : 128 * (d + 4) * x ≤ (ϱ - 1) * δ₀ := by
    have h1 : 128 * (d + 4) * x / δ₀ ≤ ϱ - 1 := by linarith
    exact (div_le_iff₀ hδ₀).1 h1
  have hdx : 0 ≤ d * x := mul_nonneg hd hx
  have hpos : 0 < (ϱ - 1) * δ₀ := mul_pos hu hδ₀
  have hy : 0 ≤ x / (ϱ - 1) := div_nonneg hx hu.le
  have h4 : (d + 4) * (x / (ϱ - 1)) ≤ δ₀ / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hu]
    linarith
  have hn' : n * (x / (ϱ - 1)) ≤ (d + 4) * (x / (ϱ - 1)) := mul_le_mul_of_nonneg_right hn hy
  have h3 : (d + 3) * (x / (ϱ - 1)) ≤ (d + 4) * (x / (ϱ - 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) hy
  exact ⟨(div_le_iff₀ hu).2 (by linarith), by linarith, by linarith, by linarith, by linarith⟩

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
/-- **The compiled clauses of Proposition 4 of CMP 102 at the lift of `H_π`**, in the norm (43),
with the constants chosen before the volume, the depth, the domains and the background. This is
not Proposition 4: of the five terms of its estimate (97)/(98) only (85) is bounded here.

For `L ≥ 3` and `a > 0` there are `r, a₃, α_* > 0` and `K ≥ 0` such that, on every domain
sequence with `ϱ ≥ ϱ_*` on a torus with base `N ≥ ν_*` and at every background `W` of the class
(14) at a constant `0 ≤ α ≤ α_*`:
* the first clause of (45) holds for the lift `H`;
* for every continuous bilinear form `P` (the print's `Δ_π` is one), `V` of (80) and its
  derivative are analytic on the ball of radius `r`;
* (86): `‖J (H D₃′(A′) δ_l u)‖ ≤ K α ‖A′‖² ℓ(l)⁻³ ‖u‖` for `‖A′‖ < a₃`, the print's `ε₁ ε₃²`
  (`ε₁ ↔ α`) in the form of (98).
Readings: the averages read `Q_j(U)`, on all links of the torus; the scale `ℓ(l)` of the base site
of the link stands for `L^j η` in (73) and (86). -/
theorem exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r a₃ αs K₈ ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < a₃ ∧ 0 < αs ∧ 0 ≤ K₈ ∧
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
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j),
        ((towerBlockSumAverage contourFamily W j (fun l ↦ realPart (ScaledSup.toFun
            (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 : selfAdjoint A) : A) +
          Complex.I • ((towerBlockSumAverage contourFamily W j (fun l ↦ imaginaryPart
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l)) c.1 :
              selfAdjoint A) : A) = w j c) ∧
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        (∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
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
          AnalyticOnNhd ℂ V (Metric.ball 0 r) ∧ AnalyticOnNhd ℂ (fderiv ℂ V) (Metric.ball 0 r)) ∧
        ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀
              (fderiv ℂ (fun A'' ↦ Dl A'' - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 A'' A'') A'
                (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
            K₈ * α * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ h.elim fun B₀ h ↦ h.elim fun B₁ h ↦
      h.elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun _C₂ h ↦ h.elim fun _C h ↦
        h.elim fun r h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱ5 h ↦
          h.elim fun ν5 HP ↦ ?_
  obtain ⟨hμ0, hB₀, hB₁, hη₀, hη₁, -, -, hr, hεs, hεJs, HP⟩ := HP
  obtain ⟨α₀, hα₀, C', hC', ν₁, ϱ₀, HT⟩ :=
    exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq
      (ι := ι) (A := A) hL2
  have hμ : 0 < μ / 8 / 32 := div_pos (div_pos hμ0 (by norm_num)) (by norm_num)
  have hδ : 0 ≤ μ / 8 / 32 / 2 := (div_pos hμ two_pos).le
  have hg : 0 < μ / 8 / 32 / 4 := div_pos hμ (by norm_num)
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = η₀ + η₁ * εJs + (B₀ + B₁ * εJs) + 1 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by
    have h1 := mul_nonneg hη₁ hεJs.le
    have h2 := mul_nonneg hB₁ hεJs.le
    rw [hBb]
    linarith only [h1, h2, hB₀, hη₀]
  obtain ⟨a₃, ha₃, HA⟩ := HT Bb hBb0 (μ / 8 / 32 / 2) (μ / 8 / 32 / 4) hδ hg
  obtain ⟨Cπ, hCπ⟩ : ∃ Cπ : ℝ, Cπ = ‖proj‖ + 1 := ⟨_, rfl⟩
  have hCπ0 : 0 < Cπ := by
    rw [hCπ]
    linarith [norm_nonneg proj]
  have hd1 : 0 < Cπ * (1 + Fintype.card ι) := mul_pos hCπ0 (by linarith)
  obtain ⟨K₈, hK₈⟩ : ∃ K₈ : ℝ, K₈ = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (μ / 8 / 32 / 4 / 2)) *
        layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 4 / 2 / 4)))) *
      (8 * L * C' * Real.exp (μ / 8 / 32 / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
        Fintype.card ι))) *
      (‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ * Bb * Fintype.card ι *
        (L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2)) /
        a₃ := ⟨_, rfl⟩
  have hK₈0 : 0 ≤ K₈ := by
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 4 / 2 / 4)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2)
    have hC'0 : 0 ≤ C' := hC'
    have ha₃0 : 0 < a₃ := ha₃
    rw [hK₈]
    positivity
  refine ⟨r, a₃, min (min α₀ εs) (min 1 (εJs / (Cπ * (1 + Fintype.card ι)))), K₈,
    max (max ϱ5 ϱ₀) (2 + 128 * ((Fintype.card ι : ℝ) + 4) * Real.log L / (μ / 8 / 32)),
    max ν5 ν₁, hr, ha₃,
    lt_min (lt_min hα₀ hεs) (lt_min one_pos (div_pos hεJs hd1)), hK₈0,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc ↦
      ?_⟩
  have hαα₀ : α ≤ α₀ := (hαs.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hαεs : α ≤ εs := (hαs.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hαone : α ≤ 1 := (hαs.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hαJ : α ≤ εJs / (Cπ * (1 + Fintype.card ι)) :=
    (hαs.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεJ0 : 0 ≤ Cπ * (α * (1 + Fintype.card ι * α)) := by positivity
  have hεJs' : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJs := by
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * (Cπ * (1 + Fintype.card ι)) ≤ εJs := (le_div_iff₀ hd1).1 hαJ
    calc Cπ * (α * (1 + Fintype.card ι * α)) ≤ Cπ * (α * (1 + Fintype.card ι)) :=
          mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * (Cπ * (1 + Fintype.card ι)) := by ring
      _ ≤ εJs := h2
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα proj (C := Cπ)
    (by rw [hCπ]; linarith) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        Cπ * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ Cπ * (α * (1 + Fintype.card ι * α)))
      (c := Cπ * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  have hP5 := HP N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W α hα hαεs hWp
    (Cπ * (α * (1 + Fintype.card ι * α))) hεJ0 hεJs' hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀
    hH₀ S hSc
  have hBk : B₀ + B₁ * (Cπ * (α * (1 + Fintype.card ι * α))) ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs' hB₁
    have h2 := mul_nonneg hη₁ hεJs.le
    rw [hBb]
    linarith only [h1, h2, hη₀]
  have hηB : η₀ + η₁ * (Cπ * (α * (1 + Fintype.card ι * α))) ≤ Bb := by
    have h1 := mul_le_mul_of_nonneg_left hεJs' hη₁
    have h2 := mul_nonneg hB₁ hεJs.le
    rw [hBb]
    linarith only [h1, h2, hB₀]
  have hρ4 : 2 + 128 * ((Fintype.card ι : ℝ) + 4) * Real.log L / (μ / 8 / 32) ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hρ1 : 2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ / 8 / 32) ≤ ϱ := by
    have h14 : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L ≤
        128 * ((Fintype.card ι : ℝ) + 4) * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith) hlog
    linarith [div_le_div_of_nonneg_right h14 hμ.le]
  have hrate := div_sub_one_le_rates_of_two_add_le hd hlog hμ hρ1
  have hnat : ((((Fintype.card ι : ℤ) - 4).natAbs : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) + 4 := by
    have h : ((Fintype.card ι : ℤ) - 4).natAbs ≤ Fintype.card ι + 4 := by
      have h' := Int.natAbs_sub_le (Fintype.card ι : ℤ) 4
      simpa using h'
    exact_mod_cast h
  have hrate2 := div_sub_one_le_rates_quarter_half_of_two_add_le hd hnat hlog hμ hρ4
  have hT := HA N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ)
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun x y ↦ htr x y) W
    (fun _ ↦ α) (fun _ ↦ α) α α hα hαα₀ hα (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hW
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S
    (fun l ↦ by rw [hSc]; exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l)
    (retainedLift S b (retainedBonds L N K Ω) H₀) hP5.1 (hP5.2.2.1.trans hηB) (μ / 8 / 32)
    (fun p w l ↦ (hP5.2.2.2.1 p w l).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBk (Real.exp_pos _).le)
        (inv_nonneg.2 (pow_nonneg hL0.le _))) (norm_nonneg w)))
    hrate.1 hrate.2.1 hrate.2.2 (μ / 8 / 32 / 4) hg hrate2.1 hrate2.2.1 hrate2.2.2.1
    (μ / 8 / 32 / 2) (div_pos hμ two_pos) hrate2.2.2.2.1 hrate2.2.2.2.2
  refine ⟨hP5.1, ?_⟩
  intro Φ Dl
  refine ⟨fun P ↦ analyticOnNhd_weightedWilsonActionC_bilinear_comp_sub_sub_quadratic
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
    (ScaledSup.equiv S : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
    (retainedLift S b (retainedBonds L N K Ω) H₀) (fderiv ℂ (fderiv ℂ Φ) 0) P
    hP5.2.2.2.2.1, fun A' hA' l u ↦ ?_⟩
  have h86 := hT A' hA' l u
  refine h86.trans (le_of_eq ?_)
  rw [hK₈]
  ring

end Regime

/-- The arithmetic of the curved witness at depth `1`: `η = α / (4 d L³)` lies below the plaquette
threshold `α ℓ⁻²` of the class (14) at the layer `1`, and the bound `d · 2η` of `D⋆ ∂U` below its
link threshold `α ℓ⁻³`. -/
theorem div_four_mul_pow_three_lt_mul_levelSpacing_one {d α : ℝ} {L : ℕ} (hd : 1 ≤ d)
    (hL : 1 ≤ L) (hα : 0 < α) :
    α / (4 * d * (L : ℝ) ^ 3) < α * levelSpacing L 1 ^ 2 ∧
      d * (2 * (α / (4 * d * (L : ℝ) ^ 3))) < α * levelSpacing L 1 ^ 3 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hd0 : 0 < d := by linarith
  have hs : levelSpacing L 1 = (L : ℝ)⁻¹ := by
    unfold levelSpacing
    rw [pow_one]
  rw [hs, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have h3 := pow_pos hL0 3
  have h2 := pow_pos hL0 2
  constructor
  · refine div_lt_div_of_pos_left hα h2 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hd) h3.le, mul_nonneg (sub_nonneg.2 hL1) h2.le]
  · have e : d * (2 * (α / (4 * d * (L : ℝ) ^ 3))) = α / (2 * (L : ℝ) ^ 3) := by
      rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [e]
    exact div_lt_div_of_pos_left hα h3 (by linarith)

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

/-- **The hypotheses of
`exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet` hold jointly at a
curved background**: for `L ≥ 3`, `μ₀ < ν₀` and `a > 0` there are `N`, `ϱ`, `α > 0` and a
constant field `W` of `2 × 2` unitaries whose `(μ₀, ν₀)` plaquette is nowhere `1`, such that
`Ω = univ` at depth `1` is a domain sequence, `W` is in the class (14) at `α`, its current is at
most `ε_J ℓ⁻³` with `ε_J > 0`, a bond of level `0` is retained, and the lift `H` is not `0`.

Exercises: (i) premise satisfiability, at the theorem's thresholds; (iii) non-degeneracy: the
curvature, `α > 0`, `ε_J > 0`, a retained row and `H ≠ 0` (the first clause of (45) at `w = 1`
and `w = 0`) in the same example. Not (ii). Not shown: a nonzero current (the field is constant
along each direction), a proper domain, a depth above `1`. -/
theorem exists_retainedLift_remainder_spec_covariantGrad_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ (N : ℕ) (ϱ α : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < α ∧
      0 < (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L 1 Ω l.site ^ 3) ∧
      (retainedBonds L (N + 1) 1 Ω 0).Nonempty ∧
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
        retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀ ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine (exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _r h ↦ h.elim fun _a₃ h ↦ h.elim fun αs h ↦
      h.elim fun _K₈ h ↦ h.elim fun ϱs h ↦ h.elim fun νs HC ↦ ?_
  have hαs : 0 < αs := HC.2.2.1
  have harith := div_four_mul_pow_three_lt_mul_levelSpacing_one (L := L) hd1 hL1 hαs
  have hX : 0 < αs / (4 * Fintype.card ι * (L : ℝ) ^ 3) :=
    div_pos hαs (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hL0 3))
  obtain ⟨W, hW1, -, hW3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (νs + 1) 1)) (Pi.single · 1) hμν
    (η := αs / (4 * Fintype.card ι * (L : ℝ) ^ 3)) hX
  have hmem : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ αs) (fun _ ↦ αs)
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) 1)))) 1 Set.univ := by
    refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
    · have hle : levelSpacing L 1 ≤ levelSpacing L (plaquetteLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) 1
          (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) 1)))) p) :=
        levelSpacing_anti hL1 (plaquetteLayer_le _ _ _ _)
      exact ((hW1 p).trans_lt harith.1).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (levelSpacing_nonneg L 1) hle 2) hαs.le)
    · have hle : levelSpacing L 1 ≤ levelSpacing L (linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) 1
          (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) 1)))) l) :=
        levelSpacing_anti hL1 (linkLayer_le _ _ _ _)
      have hD := LargeField.norm_plaquetteDivergence_le_of_meets
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) hX.le W l
        (fun p _ _ ↦ hW1 p)
      exact (hD.trans_lt harith.2).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (levelSpacing_nonneg L 1) hle 3) hαs.le)
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (νs + 1) 1))) hαs.le proj
    (C := ‖proj‖ + 1) (by linarith [norm_nonneg proj]) (by positivity) hmem
  have hrow : ⟨0, μ₀⟩ ∈ retainedBonds L (νs + 1) 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (νs + 1) 1)))) 0 := by
    rw [retainedBonds_univ]
    exact Finset.mem_univ _
  refine ⟨νs, ϱs, αs, W, hW3, hαs, by positivity, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hmem,
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (αs * (1 + Fintype.card ι * αs)))
      (c := (‖proj‖ + 1) * (αs * (1 + Fintype.card ι * αs))) hL1 (by positivity)
      (fun _ _ ↦ le_rfl) hWc, ⟨_, hrow⟩,
    fun hΩ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc ↦ ?_⟩
  have h45 := (HC.2.2.2.2 (νs + 1) 1 1 (Nat.le_succ _) ϱs _ hΩ le_rfl W αs hαs.le le_rfl hmem
    Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc).1
  intro h0
  have e1 := h45 (fun _ _ ↦ 1) 0 ⟨_, hrow⟩
  have e2 := h45 (fun _ _ ↦ 0) 0 ⟨_, hrow⟩
  rw [h0] at e1 e2
  simp only [_root_.zero_apply] at e1 e2
  exact one_ne_zero (e1.symm.trans e2)

end Witness

/-- info:
'LatticeGauge.Multiscale.div_sub_one_le_rates_quarter_half_of_two_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_sub_one_le_rates_quarter_half_of_two_add_le

/-- info:
'LatticeGauge.Multiscale.exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet

/-- info:
'LatticeGauge.Multiscale.div_four_mul_pow_three_lt_mul_levelSpacing_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_four_mul_pow_three_lt_mul_levelSpacing_one

/-- info:
'LatticeGauge.Multiscale.exists_retainedLift_remainder_spec_covariantGrad_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedLift_remainder_spec_covariantGrad_curved_witness

end LatticeGauge.Multiscale
