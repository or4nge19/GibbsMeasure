/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.DualBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.TransposedLift
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerActionGradient

/-!
# The gradient of the functional (80) at the chart of the lift, in the norm (43)

T. Bałaban, CMP 102 (1985), 277, Proposition 4, (97)–(98), p. 292: at the lift `H` of `H_π` on
the covariant jet space of (43), the derivative of the functional `V` of (80) is
`O(‖A′‖²) ℓ(l)⁻³` in every direction `δ_l u`, with the constant chosen before the volume.

* `exists_hasFDerivAt_weightedWilsonActionC_remainderFunctional_eq`: the first variation of (80);
* `norm_fderiv_weightedWilsonActionC_remainderFunctional_le`: its bound by the five terms;
* `Multiscale.exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad`:
  the estimate (98) at the lift.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

/-- **The first variation of the functional (80)**: for symmetric continuous bilinear `P` (the
print's `Δ_π`) and `Q` (the second derivative of the chart at `0`), the functional
`V(B) = 𝒜(0) + J χ + ½ P χ χ + V₀(χ) - 𝒜(0) - J (T B) - ½ (P (T B) (T B) - J (T H Q(B, B)))`,
`χ = T (B - H D(B))`, has at `B` the derivative
`δ ↦ -J (T H D₃′(B) δ) - P (T B) (T H D′(B) δ) - P (T H D(B)) (T δ) + P (T H D(B)) (T H D′(B) δ)
+ (𝒜′(χ) - 𝒜′(0) - 𝒜″(0) χ) (T (δ - H D′(B) δ))`, `D₃ = D - ½ Q(·, ·)`: the terms (85), (88),
(89) and (90) of CMP 102. -/
theorem exists_hasFDerivAt_weightedWilsonActionC_remainderFunctional_eq
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y)
    (hQ : ∀ x y, Q x y = Q y x)
    (P : (LatticeLink X ι → A) →L[ℂ] (LatticeLink X ι → A) →L[ℂ] ℂ) (hP : ∀ x y, P x y = P y x)
    {D : E → Y} {B : E} (hD : DifferentiableAt ℂ D B) :
    ∃ ℓ : E →L[ℂ] ℂ,
      HasFDerivAt (fun B ↦ weightedWilsonActionC e τ c W 0 +
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
        (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
        (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
            (T (B - H (D B))) (T (B - H (D B)))) -
        weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
        (1 / 2 : ℂ) * (P (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))) ℓ B ∧
      ∀ δ, ℓ δ = -fderiv ℂ (weightedWilsonActionC e τ c W) 0
            (T (H (fderiv ℂ (fun y ↦ D y - (1 / 2 : ℂ) • Q y y) B δ))) -
          P (T B) (T (H (fderiv ℂ D B δ))) - P (T (H (D B))) (T δ) +
          P (T (H (D B))) (T (H (fderiv ℂ D B δ))) +
          (fderiv ℂ (weightedWilsonActionC e τ c W) (T (B - H (D B))) -
            fderiv ℂ (weightedWilsonActionC e τ c W) 0 -
            fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (B - H (D B))))
            (T (δ - H (fderiv ℂ D B δ))) := by
  obtain ⟨ℓ₀, h₀, hℓ₀⟩ :=
    exists_hasFDerivAt_weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder e τ c W T H Q hQ P
      hP hD
  have h1 : HasFDerivAt (fun B : E ↦ fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B))
      ((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp T) B :=
    ((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp T).hasFDerivAt
  have h2 : HasFDerivAt (fun B : E ↦ P (T B) (T B)) ((P (T B)).comp T + (P.comp T).flip (T B)) B :=
    (P.comp T).hasFDerivAt.clm_apply T.hasFDerivAt
  have h3 : HasFDerivAt (fun B : E ↦ fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))
      ((((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp T).comp H).comp
        ((Q B).comp (ContinuousLinearMap.id ℂ E) + Q.flip B)) B :=
    (((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp T).comp H).hasFDerivAt.comp B
      (Q.hasFDerivAt.clm_apply (hasFDerivAt_id B))
  refine ⟨_, ((h₀.sub (hasFDerivAt_const _ B)).sub h1).sub ((h2.sub h3).const_mul (1 / 2 : ℂ)),
    fun δ ↦ ?_⟩
  have hPδ := hP (T δ) (T B)
  have hQδ := hQ δ B
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, hℓ₀ δ, hPδ, hQδ, map_add, smul_eq_mul]
  ring

/-- **The derivative of the functional (80) is bounded by its five terms**: in the setting of
`exists_hasFDerivAt_weightedWilsonActionC_remainderFunctional_eq`, bounds `e₁, …, e₅` of the terms
(85), (88) (two pairings), (89) and (90) in a direction `δ` bound `‖V′(B) δ‖` by their sum. -/
theorem norm_fderiv_weightedWilsonActionC_remainderFunctional_le
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y)
    (hQ : ∀ x y, Q x y = Q y x)
    (P : (LatticeLink X ι → A) →L[ℂ] (LatticeLink X ι → A) →L[ℂ] ℂ) (hP : ∀ x y, P x y = P y x)
    {D : E → Y} {B : E} (hD : DifferentiableAt ℂ D B) (δ : E) {e₁ e₂ e₃ e₄ e₅ : ℝ}
    (h₁ : ‖fderiv ℂ (weightedWilsonActionC e τ c W) 0
      (T (H (fderiv ℂ (fun y ↦ D y - (1 / 2 : ℂ) • Q y y) B δ)))‖ ≤ e₁)
    (h₂ : ‖P (T B) (T (H (fderiv ℂ D B δ)))‖ ≤ e₂) (h₃ : ‖P (T (H (D B))) (T δ)‖ ≤ e₃)
    (h₄ : ‖P (T (H (D B))) (T (H (fderiv ℂ D B δ)))‖ ≤ e₄)
    (h₅ : ‖(fderiv ℂ (weightedWilsonActionC e τ c W) (T (B - H (D B))) -
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (B - H (D B))))
          (T (δ - H (fderiv ℂ D B δ)))‖ ≤ e₅) :
    ‖fderiv ℂ (fun B ↦ weightedWilsonActionC e τ c W 0 +
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
        (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
        (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
            (T (B - H (D B))) (T (B - H (D B)))) -
        weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
        (1 / 2 : ℂ) * (P (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))) B δ‖ ≤
      e₁ + e₂ + e₃ + e₄ + e₅ := by
  obtain ⟨ℓ, hℓ, hℓδ⟩ :=
    exists_hasFDerivAt_weightedWilsonActionC_remainderFunctional_eq e τ c W T H Q hQ P hP hD
  refine (congrArg (fun L : E →L[ℂ] ℂ ↦ ‖L δ‖) hℓ.fderiv).trans_le ?_
  show ‖ℓ δ‖ ≤ e₁ + e₂ + e₃ + e₄ + e₅
  rw [hℓδ δ]
  have htri : ∀ a b c d f : ℂ, ‖-a - b - c + d + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖f‖ :=
    fun a b c d f ↦ by
      have k1 := norm_add_le (-a - b - c + d) f
      have k2 := norm_add_le (-a - b - c) d
      have k3 := norm_sub_le (-a - b) c
      have k4 := norm_sub_le (-a) b
      rw [norm_neg] at k4
      linarith
  exact (htri _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅)

end LatticeGauge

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

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 4 of CMP 102 at the lift of `H_π`, in the norm (43)** (T. Bałaban, CMP 102
(1985), 277, (97)–(98), p. 292): for `L ≥ 3` and `a > 0` there are `r, a₃, α_* > 0` and `C₄ ≥ 0`
such that, on every domain sequence with `ϱ ≥ ϱ_*` on a torus with base `N ≥ ν_*` and at every
background of the class (14) at a constant `0 ≤ α ≤ α_*`, for the lift `H` of `H_π` on the space
`S` of (43), its linearising map `D` and the functional `V` of (80) at `P = Δ_π`: `V` and `V′` are
analytic on the ball of radius `r`, and `‖V′(A′) δ_l u‖ ≤ C₄ ‖A′‖² ℓ(l)⁻³ ‖u‖` for `‖A′‖ < a₃`
((98) in dual form, every link `l`). Readings: those of
`exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet`: action and regularity on
the whole torus (the print at `Ω₀ = T_η`), the colour data before the constants. Proof: the first
variation `norm_fderiv_weightedWilsonActionC_remainderFunctional_le` with (86) of that theorem,
(88)–(89) of `exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_of_plaquette` and (90)–(96)
of `exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad`. -/
theorem exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r a₃ αs C₄ ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < a₃ ∧ 0 < αs ∧ 0 ≤ C₄ ∧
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
          AnalyticOnNhd ℂ V (Metric.ball 0 r) ∧ AnalyticOnNhd ℂ (fderiv ℂ V) (Metric.ball 0 r) ∧
          ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤
              C₄ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      star ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  obtain ⟨r, a₃, αs, K₈, ϱs, νs, hr, ha₃, hαs, hK₈, H86⟩ :=
    exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨Kp, rp, εp, εJp, ϱp, νp, hKp, hrp, hεp, hεJp, H88⟩ :=
    exists_norm_bilinear_pairings_fderiv_linearizingMap_le_sq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨K₉, r₉, ε₉, εJ₉, ϱ₉, ν₉, hK₉, hr₉, hε₉, hεJ₉, H90⟩ :=
    exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_covariantGrad b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨α₀, hα₀, ρΦ, hρΦ, _M, _hM, νΦ, HΦ⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL2
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _μ h ↦ h.elim fun _B₀ h ↦ h.elim fun _B₁ h ↦
      h.elim fun _η₀ h ↦ h.elim fun _η₁ h ↦ h.elim fun _C₂ h ↦ h.elim fun _C h ↦ h.elim fun rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hrc, hεc, hεJc, HC⟩ := HC
  obtain ⟨Cπ, hCπ⟩ : ∃ Cπ : ℝ, Cπ = ‖proj‖ + 1 := ⟨_, rfl⟩
  have hCπ0 : 0 < Cπ := by
    rw [hCπ]
    linarith [norm_nonneg proj]
  have hd1 : 0 < Cπ * (1 + Fintype.card ι) := mul_pos hCπ0 (by linarith)
  obtain ⟨εJm, hεJm⟩ : ∃ εJm : ℝ, εJm = min εJc (min εJp εJ₉) := ⟨_, rfl⟩
  have hεJm0 : 0 < εJm := hεJm ▸ lt_min hεJc (lt_min hεJp hεJ₉)
  obtain ⟨αm, hαm⟩ : ∃ αm : ℝ, αm = min (min αs (min εp ε₉)) (min (min εc α₀)
      (min 1 (εJm / (Cπ * (1 + Fintype.card ι))))) := ⟨_, rfl⟩
  have hαm0 : 0 < αm := hαm ▸ lt_min (lt_min hαs (lt_min hεp hε₉))
    (lt_min (lt_min hεc hα₀) (lt_min one_pos (div_pos hεJm0 hd1)))
  refine ⟨r, min (min a₃ rp) (min r₉ (min rc ρΦ)), αm,
    K₈ * αs + 3 * Kp + K₉ * ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖,
    max (max ϱs ϱp) (max (max ϱ₉ ϱc) (2 * ((Fintype.card ι : ℝ) + 1) * L)),
    max (max νs νp) (max ν₉ (max νc νΦ)), hr,
    lt_min (lt_min ha₃ hrp) (lt_min hr₉ (lt_min hrc hρΦ)), hαm0,
    add_nonneg (add_nonneg (mul_nonneg hK₈ hαs.le) (mul_nonneg (by norm_num) hKp))
      (mul_nonneg hK₉ (norm_nonneg _)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V
  -- the thresholds
  have hαle : αm ≤ min (min αs (min εp ε₉)) (min (min εc α₀)
      (min 1 (εJm / (Cπ * (1 + Fintype.card ι))))) := hαm.le
  have hα1 : α ≤ αs := hαα.trans (hαle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hαp : α ≤ εp := hαα.trans (hαle.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hα9 : α ≤ ε₉ := hαα.trans (hαle.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hαc : α ≤ εc := hαα.trans (hαle.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have hα0 : α ≤ α₀ := hαα.trans (hαle.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have hαone : α ≤ 1 := hαα.trans (hαle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hαJ : α ≤ εJm / (Cπ * (1 + Fintype.card ι)) := hαα.trans (hαle.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hεJ0 : 0 ≤ Cπ * (α * (1 + Fintype.card ι * α)) := by positivity
  have hεJm' : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJm := by
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * (Cπ * (1 + Fintype.card ι)) ≤ εJm := (le_div_iff₀ hd1).1 hαJ
    calc Cπ * (α * (1 + Fintype.card ι * α)) ≤ Cπ * (α * (1 + Fintype.card ι)) :=
          mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * (Cπ * (1 + Fintype.card ι)) := by ring
      _ ≤ εJm := h2
  have hεJle : εJm ≤ min εJc (min εJp εJ₉) := hεJm.le
  have hJc : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJc :=
    hεJm'.trans (hεJle.trans (min_le_left _ _))
  have hJp : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJp :=
    hεJm'.trans (hεJle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hJ9 : Cπ * (α * (1 + Fintype.card ι * α)) ≤ εJ₉ :=
    hεJm'.trans (hεJle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hNs : νs ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNp : νp ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN9 : ν₉ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNc : νc ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hNΦ : νΦ ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hϱs : ϱs ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱp : ϱp ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ9 : ϱ₉ ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱc : ϱc ≤ ϱ :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱΦ : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  -- the plaquette and current bounds of the class (14)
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
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  -- the four theorems at the data
  have h86 := H86 N K Mc hNs ϱ Ω hΩ hϱs W α hα hα1 hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS
  have h88 := H88 N K Mc hNp ϱ Ω hΩ hϱp W α hα hαp hWp (Cπ * (α * (1 + Fintype.card ι * α)))
    hεJ0 hJp hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have h90 := H90 N K Mc hN9 ϱ Ω hΩ hϱ9 W α hα hα9 hWp (Cπ * (α * (1 + Fintype.card ι * α)))
    hεJ0 hJ9 hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have hsp := HC N K Mc hNc ϱ Ω hΩ hϱc W α hα hαc hWp (Cπ * (α * (1 + Fintype.card ι * α)))
    hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have hΦan := (HΦ N K Mc hNΦ ϱ Ω hΩ hϱΦ W α hα hα0 hWp
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw).1
  refine ⟨(h86.2.1 P).1, (h86.2.1 P).2, fun A' hA' l u ↦ ?_⟩
  -- the radii
  have hA3 : ‖A'‖ < a₃ := hA'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hAp : A' ∈ Metric.ball (0 : ScaledSup S) rp :=
    mem_ball_zero_iff.2 (hA'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hA9 : A' ∈ Metric.ball (0 : ScaledSup S) r₉ :=
    mem_ball_zero_iff.2 (hA'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hAc : A' ∈ Metric.ball (0 : ScaledSup S) rc := mem_ball_zero_iff.2
    (hA'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  -- the first variation and its five terms
  have hDd : DifferentiableAt ℂ Dl A' := (hsp.2.2.2.2.1 A' hAc).differentiableAt
  have hsymΦ : IsSymmSndFDerivAt ℂ Φ 0 :=
    ((hΦan 0 (Metric.mem_ball_self hρΦ)).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  have hsym := (isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer b τ htr hb a N K K
    Ω W Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).1
  have hPs : ∀ x y, P x y = P y x := fun x y ↦ by
    rw [hP, hP]
    exact hsym.dotProduct_mulVec_comm
  have t86 := h86.2.2 A' hA3 l u
  have t88 := h88 P hP A' hAp l u
  have t90 := h90 (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun x y ↦ htr x y) hτs A'
    hA9 l u
  have hV := norm_fderiv_weightedWilsonActionC_remainderFunctional_le (Pi.single · 1)
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W T H
    (fderiv ℂ (fderiv ℂ Φ) 0) (fun x y ↦ hsymΦ x y) P hPs hDd
    (ScaledSup.ofFun S (Pi.single l u)) t86 t88.1 t88.2.1 t88.2.2 t90
  refine hV.trans ?_
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
  have hm : 0 ≤ ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg hℓ.le 3))) (norm_nonneg u)
  have hK8 : K₈ * α ≤ K₈ * αs := mul_le_mul_of_nonneg_left hα1 hK₈
  have hsum : K₈ * α + Kp + Kp + Kp + K₉ * ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ ≤
      K₈ * αs + 3 * Kp + K₉ * ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ := by
    linarith only [hK8]
  calc _ = (K₈ * α + Kp + Kp + Kp + K₉ * ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖) *
        (‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
    _ ≤ (K₈ * αs + 3 * Kp + K₉ * ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖) *
        (‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := mul_le_mul_of_nonneg_right hsum hm
    _ = _ := by ring

end Regime

/-- info: 'LatticeGauge.exists_hasFDerivAt_weightedWilsonActionC_remainderFunctional_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasFDerivAt_weightedWilsonActionC_remainderFunctional_eq

/-- info: 'LatticeGauge.norm_fderiv_weightedWilsonActionC_remainderFunctional_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_weightedWilsonActionC_remainderFunctional_le

/-- info: 'LatticeGauge.Multiscale.exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad

end LatticeGauge.Multiscale
