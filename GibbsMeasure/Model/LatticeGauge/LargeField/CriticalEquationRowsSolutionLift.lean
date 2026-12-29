/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsDataLift
public import GibbsMeasure.Model.LatticeGauge.DomainCubePartition

/-!
# Proposition 6 of CMP 102 at `𝔄 = H₁ B`, at the rows

T. Bałaban, CMP 102 (1985), 277, (75), (101)–(103), (111), Proposition 6: the configuration `H₁ B`
of every datum `|B| < 2 d L C₁ ε₁` of (75) lies in the ball of the analyticity clause, so (111)
at `𝔄 = H₁ B` has exactly one small solution.

* `exists_analyticOnNhd_eq_neg_dualGradient_of_rows_of_le`: Proposition 6 at the rows at every
  `B₀` above a threshold;
* `exists_analyticOnNhd_eq_neg_dualGradient_lift_of_rows`: Proposition 6 at `𝔄 = H₁ B`;
* `exists_isDomainSequence_mem_domainRegularSet_curved`: the regime of the rows theorems holds at
  a curved background for every value of their thresholds.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

open scoped Matrix.Norms.L2Operator in
/-- **The regime of the rows theorems at a curved background, for every value of the
thresholds**: for directions `μ₀ < ν₀`, every depth `K`, every `M`, every `α_* > 0`, `ϱ_*` and
`ν_*`, the one-level domain sequence (`Ω₀` the torus, `isDomainSequence_univ_empty`) at
`ϱ = max ϱ_* 0`, `N = ν_* + 1`, and a background `W` of `2 × 2` unitaries
(`exists_const_plaquetteHolonomy_le_and_ne`) lie in the class `domainRegularSet` with `D⋆ ∂U` at
`α = α_*` (plaquettes within `α_* / (4 (d + 1))` of `1`; `‖D⋆ ∂W‖ ≤ 2 d` times that,
`LargeField.norm_plaquetteDivergence_le_of_meets`), and the plaquette of `W` in the plane
`(μ₀, ν₀)` is not `1` at any site.

Exercises: (i) the regime premises of the rows theorems (`ν_* ≤ N`, `ϱ_* ≤ ϱ`, `IsDomainSequence`,
`0 ≤ α ≤ α_*`, `W ∈ domainRegularSet`) jointly, at every value of their thresholds, which those
theorems choose before `N`, `ϱ`, `Ω`, `W`, `α`; (iii) non-degeneracy: the background is curved,
stated in the same statement. Not (ii). The domains above level `0` are empty here. -/
theorem exists_isDomainSequence_mem_domainRegularSet_curved {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (K M : ℕ) {αs : ℝ} (hαs : 0 < αs) (ϱs : ℝ) (νs : ℕ) :
    ∃ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (νs + 1) K)))
      (W : LatticeLink (ι → ZMod (towerSize L (νs + 1) K)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (α : ℝ),
      νs ≤ νs + 1 ∧ ϱs ≤ ϱ ∧ IsDomainSequence L (νs + 1) K M ϱ Ω ∧ 0 < α ∧ α ≤ αs ∧
      W ∈ domainRegularSet (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1)
        (plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ ∧
      ∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hd1 : (0 : ℝ) < 4 * (Fintype.card ι + 1) := by positivity
  have hη : 0 < αs / (4 * (Fintype.card ι + 1)) := div_pos hαs hd1
  obtain ⟨W, hW, -, hcurv⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (νs + 1) K)) (Pi.single · 1) hμν hη
  have hηlt : αs / (4 * (Fintype.card ι + 1)) < αs :=
    div_lt_self hαs (by linarith)
  have hdivlt : (Fintype.card ι : ℝ) * (2 * (αs / (4 * (Fintype.card ι + 1)))) < αs := by
    rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ hd1]
    nlinarith [mul_nonneg hd hαs.le]
  refine ⟨max ϱs 0,
    fun j ↦ (if j = 0 then univ else ∅ : Finset (ι → ZMod (towerSize L (νs + 1) K))), W, αs,
    Nat.le_succ νs, le_max_left _ _, isDomainSequence_univ_empty, hαs, le_rfl, ?_, hcurv⟩
  refine mem_domainRegularSet_of_forall fun j _ ↦ ⟨fun p _ hp ↦ ?_, fun l _ hl ↦ ?_⟩
  · have hj0 : j = 0 := by
      rcases hp with h | h
      · exact h
      · by_contra hj0
        simp [hj0, LatticePlaquette.Meets] at h
    subst hj0
    simp only [levelSpacing, pow_zero, inv_one, one_pow, mul_one]
    exact (hW p).trans_lt hηlt
  · have hj0 : j = 0 := by
      rcases hl with h | h
      · exact h
      · by_contra hj0
        simp [hj0, LatticeLink.Meets] at h
    subst hj0
    simp only [levelSpacing, pow_zero, inv_one, one_pow, mul_one]
    exact (LargeField.norm_plaquetteDivergence_le_of_meets (Pi.single · 1) hη.le W l
      fun p _ _ ↦ hW p).trans_lt hdivlt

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
/-- **Proposition 6 of CMP 102 at the rows, at every `B₀` above a threshold** (T. Bałaban, CMP 102
(1985), 277, (111), (115)–(121), Proposition 6, whose `B₀` is a constant of Theorem 3.13 of CMP 99
and of (103)): as `exists_analyticOnNhd_eq_neg_dualGradient_of_rows`, for every `B₀ ≥ B₀'`; the
case `B₀ = B₀'` is that theorem. Proof: its proof with `‖𝔊‖ ≤ 2 C₀ + 1 ≤ B₀`. -/
theorem exists_analyticOnNhd_eq_neg_dualGradient_of_rows_of_le
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀' CJ : ℝ, 0 < B₀' ∧ 0 ≤ CJ ∧ ∀ B₀ C₁ B₃ : ℝ, B₀' ≤ B₀ → 0 < C₁ → 0 < B₃ →
    CJ ≤ C₁ * B₃ →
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
            ‖𝔊‖ ≤ B₀ ∧
            ScaledSup.toFun (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
              ((fderiv ℂ Act 0).comp T)) =
                (fun l ↦ (imaginaryPart (plaquetteDivergence (Pi.single · 1) 1 W l) : A)) ∧
            ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)‖ ≤
              CJ * α ∧
            ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → α ≤ ε₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
            ∃ 𝒜₁ : ScaledSup S → ScaledSup S,
              AnalyticOnNhd ℂ 𝒜₁ (Metric.ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
              ∀ 𝔄 ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
                ‖𝒜₁ 𝔄‖ < ε₄ ∧ ‖𝒜₁ 𝔄‖ < 3 * B₀ * C₁ * B₃ * ε₁ ∧
                𝒜₁ 𝔄 + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    (fderiv ℂ V (𝒜₁ 𝔄 + 𝔄))) = 0 ∧
                ∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ →
                  A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃
                      (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = 𝒜₁ 𝔄 := by
  obtain ⟨C₀, αs₄, ϱs₄, νs₄, hC₀, hαs₄, H4⟩ :=
    exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows b τ htr hb (ι := ι) (κ := κ) hL
      ha proj hproj
  have hB₀' : 0 < 2 * C₀ + 1 := by linarith
  refine ⟨2 * C₀ + 1, 2 * (1 + Fintype.card ι), hB₀', by positivity,
    fun B₀ C₁ B₃ hB₀le hC₁ hB₃ hCJ ↦ ?_⟩
  have hB₀ : 0 < B₀ := hB₀'.trans_le hB₀le
  obtain ⟨a₄, αs₅, ϱs₅, νs₅, ha₄, hαs₅, H6⟩ :=
    exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj hB₀ hC₁ hB₃
  refine ⟨a₄, min αs₄ (min αs₅ 1), max ϱs₄ ϱs₅, max νs₄ νs₅, ha₄,
    lt_min hαs₄ (lt_min hαs₅ one_pos),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V β G hGdef Y₃ 𝔊 h𝔊K h𝔊
  have hα₄ : α ≤ αs₄ := hαα.trans (min_le_left _ _)
  have hα₅ : α ≤ αs₅ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 : 1 ≤ L := by omega
  -- the bound of `𝔊`
  have h4 := H4 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα hα₄
    hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef 𝔊 h𝔊K h𝔊
  have hnorm : ‖𝔊‖ ≤ B₀ :=
    ((ContinuousLinearMap.opNorm_le_bound _ (by positivity) h4).trans (by linarith)).trans hB₀le
  -- the print's `J`: the current, and its bound
  have hJ₀ : ScaledSup.toFun (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
      ((fderiv ℂ Act 0).comp T)) = current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (ContinuousLinearMap.id ℂ A) 1 W :=
    toFun_dualGradient_fderiv_weightedWilsonActionC_zero_eq_current b τ htr hb
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) S Y₃ W
  have hJid : ScaledSup.toFun (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
      ((fderiv ℂ Act 0).comp T)) =
        (fun l ↦ (imaginaryPart (plaquetteDivergence (Pi.single · 1) 1 W l) : A)) := by
    rw [hJ₀]
    funext l
    rw [current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence _ one_ne_zero, one_pow, inv_one,
      one_smul]
  have hCπ0 : 0 < ‖ContinuousLinearMap.id ℂ A‖ + 1 := by positivity
  have hεJ0 : 0 ≤ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) := by
    positivity
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα (ContinuousLinearMap.id ℂ A)
    (C := ‖ContinuousLinearMap.id ℂ A‖ + 1) (by linarith) hCπ0 hW
  have hJl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (ContinuousLinearMap.id ℂ A)
        1 W l‖ ≤ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) /
          layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0
      (fun _ _ ↦ le_rfl) hWc
  have hcJ : (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤
      2 * (1 + Fintype.card ι) * α := by
    have hid : ‖ContinuousLinearMap.id ℂ A‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h1 : 1 + Fintype.card ι * α ≤ 1 + Fintype.card ι := by
      have h := mul_le_mul_of_nonneg_left hαone hd
      linarith
    calc (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ 2 * (α * (1 + Fintype.card ι)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h1 hα) (by positivity) (by norm_num)
      _ = 2 * (1 + Fintype.card ι) * α := by ring
  have hJb : ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)‖ ≤
      2 * (1 + Fintype.card ι) * α := by
    refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun d ↦ d.elim⟩
    rw [hJ₀]
    have hl := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
    have h1 := hJl l
    rw [le_div_iff₀ (pow_pos hl 3)] at h1
    calc layerScale L K Ω l.site ^ 3 * ‖current (fun μ ↦ (Pi.single μ 1 :
          ι → ZMod (towerSize L N K))) (ContinuousLinearMap.id ℂ A) 1 W l‖
        ≤ (‖ContinuousLinearMap.id ℂ A‖ + 1) * (α * (1 + Fintype.card ι * α)) := by
          rw [mul_comm]; exact h1
      _ ≤ 2 * (1 + Fintype.card ι) * α := hcJ
  -- Proposition 6 at `B₀ ≥ 2 C₀ + 1`
  have H := H6 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
    hα₅ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP 𝔊 hnorm
  refine ⟨hnorm, hJid, hJb, fun ε₁ ε₄ hε₁ hαε hε₄ hε₄' ↦ H (ScaledSup.dualGradient S Y₃
    (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)) ε₁ ε₄ hε₁ ?_ hε₄ hε₄'⟩
  calc ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)‖
      ≤ 2 * (1 + Fintype.card ι) * α := hJb
    _ ≤ C₁ * B₃ * α := mul_le_mul_of_nonneg_right hCJ hα
    _ ≤ C₁ * B₃ * ε₁ := mul_le_mul_of_nonneg_left hαε (by positivity)

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 6 of CMP 102 at `𝔄 = H₁ B`, at the rows** (T. Bałaban, CMP 102 (1985), 277, (75),
(101)–(103), (111), (115)–(121), Proposition 6): as
`exists_analyticOnNhd_eq_neg_dualGradient_of_rows` at `B₀ = max (B₀′, K₁)`, and moreover for
every datum `v` of (75) with `|B| < 2 d L C₁ ε₁` (the sum normalisation of
`exists_constrainedMinimizer_lift_of_rows`, a READING) the configuration `H₁ B`
(`G (H₁ B) = (v, 0)`, `β(δ, H₁ B) = 0` on `ker G`) exists, is unique, and lies in the ball
`‖𝔄‖ < 2 d L B₀ C₁ ε₁` of the analyticity clause; so (111) at `𝔄 = H₁ B` has exactly one solution
`𝒜₁ (H₁ B)` with `‖·‖ < ε₄`, and `‖𝒜₁ (H₁ B)‖ < 3 B₀ C₁ B₃ ε₁`. Proof:
`exists_analyticOnNhd_eq_neg_dualGradient_of_rows_of_le`, `exists_constrainedMinimizer_lift_of_rows`
and `existsUnique_apply_eq_zero_of_rows`. -/
theorem exists_analyticOnNhd_eq_neg_dualGradient_lift_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ CJ : ℝ, 0 < B₀ ∧ 0 ≤ CJ ∧ ∀ C₁ B₃ : ℝ, 0 < C₁ → 0 < B₃ → CJ ≤ C₁ * B₃ →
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
            ‖𝔊‖ ≤ B₀ ∧
            ScaledSup.toFun (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
              ((fderiv ℂ Act 0).comp T)) =
                (fun l ↦ (imaginaryPart (plaquetteDivergence (Pi.single · 1) 1 W l) : A)) ∧
            ‖ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)‖ ≤
              CJ * α ∧
            ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → α ≤ ε₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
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
                  HB ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁) := by
  obtain ⟨B₀', CJ, hB₀', hCJ0, HP6⟩ := exists_analyticOnNhd_eq_neg_dualGradient_of_rows_of_le b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨K₁, αs₁, ϱs₁, νs₁, -, hαs₁, HH⟩ := exists_constrainedMinimizer_lift_of_rows b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨αs₂, ϱs₂, νs₂, hαs₂, HU⟩ := existsUnique_apply_eq_zero_of_rows b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj
  have hB₀ : 0 < max B₀' K₁ := hB₀'.trans_le (le_max_left _ _)
  refine ⟨max B₀' K₁, CJ, hB₀, hCJ0, fun C₁ B₃ hC₁ hB₃ hCJ ↦ ?_⟩
  obtain ⟨a₄, αs₃, ϱs₃, νs₃, ha₄, hαs₃, H3⟩ := HP6 (max B₀' K₁) C₁ B₃ (le_max_left _ _) hC₁ hB₃ hCJ
  refine ⟨a₄, min αs₃ (min αs₁ αs₂), max ϱs₃ (max ϱs₁ ϱs₂), max νs₃ (max νs₁ νs₂), ha₄,
    lt_min hαs₃ (lt_min hαs₁ hαs₂),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V β G hGdef Y₃ 𝔊 h𝔊K h𝔊
  simp only [le_min_iff] at hαα
  simp only [max_le_iff] at hϱ hN
  obtain ⟨hα₃, hα₁, hα₂⟩ := hαα
  obtain ⟨hϱ₃, hϱ₁, hϱ₂⟩ := hϱ
  obtain ⟨hN₃, hN₁, hN₂⟩ := hN
  have h3 := H3 N K Mc hN₃ ϱ Ω hΩ hϱ₃ W α hα hα₃ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    P hP G hGdef 𝔊 h𝔊K h𝔊
  have hH := HH N K Mc hN₁ ϱ Ω hΩ hϱ₁ W α hα hα₁ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    P hP G hGdef
  have hU := HU N K Mc hN₂ ϱ Ω hΩ hϱ₂ W α hα hα₂ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    P hP G hGdef
  refine ⟨h3.1, h3.2.1, h3.2.2.1, fun ε₁ ε₄ hε₁ hαε hε₄ hε₄' ↦ ?_⟩
  obtain ⟨𝒜₁, han, hsol⟩ := h3.2.2.2 ε₁ ε₄ hε₁ hαε hε₄ hε₄'
  refine ⟨𝒜₁, han, hsol, fun v Bv hv hBv ↦ ?_⟩
  obtain ⟨HB, hG, hβ, hHB⟩ := hH v (max Bv 0) (le_max_right _ _)
    fun c ↦ (hv c).trans (le_max_left _ _)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hpos : 0 < 2 * Fintype.card ι * L * C₁ * ε₁ := by positivity
  have hlt : max Bv 0 < 2 * Fintype.card ι * L * C₁ * ε₁ := max_lt hBv hpos
  refine ⟨HB, ⟨⟨hG, hβ⟩, fun HB' hHB' ↦ (hU HB).unique ⟨hHB'.1.trans hG.symm, hHB'.2⟩
    ⟨rfl, hβ⟩⟩, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖HB‖ ≤ K₁ * max Bv 0 := hHB
    _ ≤ max B₀' K₁ * max Bv 0 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_right _ _)
    _ < max B₀' K₁ * (2 * Fintype.card ι * L * C₁ * ε₁) := mul_lt_mul_of_pos_left hlt hB₀
    _ = 2 * Fintype.card ι * L * max B₀' K₁ * C₁ * ε₁ := by ring

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_isDomainSequence_mem_domainRegularSet_curved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isDomainSequence_mem_domainRegularSet_curved

/-- info:
'LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_of_rows_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_of_rows_of_le

/-- info:
'LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_lift_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_analyticOnNhd_eq_neg_dualGradient_lift_of_rows
