/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CompletedLiftSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledFormPairingSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.RemainderGradientLift
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapSpecMem

/-!
# The chart and the functional (80) on a colour subspace

T. Bałaban, CMP 102 (1985), 277, Proposition 3, (48), (55), and Proposition 4, (97)–(98), at a real
subspace `𝔤` of the self-adjoint elements which is invariant under the conjugations, for every
`L ≥ 2`, at the completed lift `H` of the constrained minimiser. The chart `A' - H D(A')` maps the
fields with values in the complex span of `𝔤` to such fields, there `H` is the print's lift, the
averages are linear in the new coordinates, and the gradient of the remainder of the functional is
quadratic in the norm (43).

* `exists_completedLift_remainder_spec_subrepresentation`.
-/

@[expose] public section

open Finset Matrix Metric
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The chart (48) and the estimate (98) on a colour subspace, every `L ≥ 2`** (T. Bałaban, CMP
102 (1985), 277, Proposition 3 with (48), (55), pp. 285–289, and Proposition 4, (97)–(98), pp.
292–293):
`𝔤` is a real subspace of the self-adjoint elements invariant under the conjugations. There are
`a₃ > 0`, `C₄ ≥ 0`, `η₁, δ₀ > 0`, `α_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth,
the domain sequence and the background, with the following property at every background of the class
of (14), p. 280, `α ≤ α_*`. There is an operator `H` from the data on the retained rows to the
fields as in `exists_completedLift_norm_le_subrepresentation`: on data with values in the complex
span of `𝔤` it is the lift of the constrained minimiser, and its averages are `X` for every datum.
With `D` its map (49), for `‖A'‖ < a₃`: `Φ(A' - H D(A')) = Φ'(0) A'`, so the averages are linear in
`A'`; `‖D(A')‖ ≤ C₄ ‖A'‖²`; and if `A'` has values in the span of `𝔤`, so do `D(A')` and
`A' - H D(A')`. For the form `P(Z, Z') = c(Z) ⬝ Δ_π c(Z')` the functional `V` of (80) is analytic
for `‖A'‖ < a₃` and `‖V'(A') δ_l u‖ ≤ C₄ ‖A'‖² ℓ(l)⁻³ ‖u‖` for every link `l` and every `u`; and
`P(y, H X) = 0` if `Q c(y) = 0`.

AGAINST THE PRINT: of Proposition 3 the clause on the range and (73), p. 289, are not stated, and
`D` is bounded by the norm (43) of `A'`, not by its value norm as in (55); the generic form with
these clauses is in `LayeredChartCovariantProposition`. (98) is the bound of the gradient in dual
form. The fields and the directions
are not restricted to `𝔤`; off the span of `𝔤` the lift is completed, and `V` is not the functional
of the print there. The Hölder norms of the print are not used. The other readings are those of
`exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation`. -/
theorem exists_completedLift_remainder_spec_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ a₃ C₄ η₁ δ₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 < a₃ ∧ 0 ≤ C₄ ∧ 0 < η₁ ∧ 0 < δ₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let cr := fun (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
      (q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ↦ τ ((b q.2 : A) * X q.1.1 q.1.2)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X p, c (ScaledSup.toFun (Hl X)) p = (M₀ *ᵥ cr X) p) ∧
      (∀ X, (∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)) → ∀ l,
        ScaledSup.toFun (Hl X) l = ∑ i, (M₀ *ᵥ cr X) ((l.site, l.dir), i) • (b i : A)) ∧
      ‖Hl‖ ≤ η₁ ∧ (∀ X, ScaledSup.toFun (Hl (star X)) = star (ScaledSup.toFun (Hl X))) ∧
      (∀ (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (i : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (Hl X) l)) i.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (Hl X) l)) i.1 : A) = X j i) ∧
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (Hl fun j i ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, i⟩) l‖ ≤
          η₁ * Real.exp (-(δ₀ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) ∧
    let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) Hl
    AnalyticOnNhd ℂ Dl (ball 0 a₃) ∧
    (∀ A' ∈ ball (0 : ScaledSup S) a₃, Φ (A' - Hl (Dl A')) = fderiv ℂ Φ 0 A' ∧
      ‖Dl A'‖ ≤ C₄ * ‖A'‖ ^ 2 ∧
      ((∀ l, ScaledSup.toFun A' l ∈ Submodule.span ℂ (𝔤 : Set A)) →
        (∀ j i, Dl A' j i ∈ Submodule.span ℂ (𝔤 : Set A)) ∧
        ∀ l, ScaledSup.toFun (A' - Hl (Dl A')) l ∈ Submodule.span ℂ (𝔤 : Set A))) ∧
    let Act := weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
    let U : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) := ScaledSup.equiv S
    ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
      (∀ Z Z', P Z Z' = c Z ⬝ᵥ (Δπ *ᵥ c Z')) →
    let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (U (B - Hl (Dl B))) +
      (1 / 2 : ℂ) * P (U (B - Hl (Dl B))) (U (B - Hl (Dl B))) +
      (Act (U (B - Hl (Dl B))) - Act 0 - fderiv ℂ Act 0 (U (B - Hl (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (U (B - Hl (Dl B))) (U (B - Hl (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (U B) -
      (1 / 2 : ℂ) * (P (U B) (U B) - fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
    (∀ x y, P x y = P y x) ∧ (∀ y, Q *ᵥ c y = 0 → ∀ X, P y (ScaledSup.toFun (Hl X)) = 0) ∧
      AnalyticOnNhd ℂ V (ball 0 a₃) ∧
      ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤
          C₄ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hτs : ∀ u : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star u) =
      star ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) u) := fun u ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) u
  obtain ⟨δ₀, η₁, α₁, ϱ₁, ν₁, hδ₀, hη₁, hα₁, H1⟩ :=
    exists_completedLift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨C₈, α₂, ϱ₂, ν₂, hC₈, hα₂, H2⟩ :=
    exists_norm_pulledForm_lift_pairing_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨a₃, α₃, C₄, ϱ₃, ν₃, ha₃, hα₃, hC₄, H3⟩ :=
    exists_norm_fderiv_remainderFunctional_le_sq_of_lift (ι := ι) hL
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun x y ↦ htr x y) hτs hη₁ hδ₀ hC₈
  obtain ⟨α₄, hα₄, ρ, hρ, M, hM, ν₄, H4⟩ :=
    exists_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₅, hα₅, ν₅, ϱ₅, H5⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  have hM0 : 0 ≤ M := hM
  have hden : 0 < 4 * (24 * M / ρ ^ 2) * η₁ + 1 := by positivity
  refine ⟨min a₃ (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η₁ + 1))), C₄, η₁, δ₀,
    min (min α₁ α₂) (min α₃ (min α₄ α₅)),
    max (max ϱ₁ ϱ₂) (max ϱ₃ (max (2 * (Fintype.card ι + 1) * L) ϱ₅)),
    max (max ν₁ ν₂) (max ν₃ (max ν₄ ν₅)),
    lt_min ha₃ (lt_min (by positivity) (one_div_pos.2 hden)), hC₄, hη₁, hδ₀,
    lt_min (lt_min hα₁ hα₂) (lt_min hα₃ (lt_min hα₄ hα₅)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  obtain ⟨Hl, hHc, hHf, hHn, hHs, hHa, hHk⟩ :=
    H1 N K Mc hN.1.1 ϱ Ω hΩ hϱ.1.1 W α hα hαs.1.1 hW Q hQ
  obtain ⟨hDan, hD, hV⟩ := H3 N K Mc hN.2.1 ϱ Ω hΩ hϱ.2.1 W α hα hαs.2.1 hW Hl hHa hHn hHk
  intro Q' H D R Sπ Δπ Tπ M₀ S c cr
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  obtain ⟨hΦan, hΦ0, hΦb, hΦm⟩ := H4 N K Mc hN.2.2.1 ϱ Ω hΩ hϱ.2.2.1 W α hα hαs.2.2.1 hWp _ S hSw
  refine ⟨Hl, hHc, hHf, hHn, hHs, hHa, hHk, ?_⟩
  intro Φ Dl
  -- the span of `𝔤` is an ideal for the commutator
  have hcl : IsClosed (Submodule.span ℂ (𝔤 : Set A) : Set A) :=
    Submodule.isClosed_of_finiteDimensional _
  have hu : ∀ u : unitary A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A),
      (u : A) * n * star (u : A) ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun u n hn ↦ Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hn
  have hl : ∀ a : A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A), ⁅a, n⁆ ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun a n hn ↦ Submodule.lie_mem_of_unitary_conj_mem hcl hu a hn
  have hm := hΦm _ hl fun g n hn ↦ Submodule.units_conj_mem_of_unitary hcl hl hu g hn
  have hHm : ∀ X, (∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)) → ∀ l,
      ScaledSup.toFun (Hl X) l ∈ Submodule.span ℂ (𝔤 : Set A) := fun X hX l ↦ by
    rw [hHf X hX]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  have hright : ∀ w, fderiv ℂ Φ 0 (Hl w) = w := fun w ↦
    (H5 N K Mc hN.2.2.2 ϱ Ω hΩ hϱ.2.2.2 W α hα hαs.2.2.2 hWp _ S (Hl w)).trans
      (funext fun j ↦ funext fun i ↦ hHa w j i)
  refine ⟨hDan.mono (ball_subset_ball (min_le_left _ _)), fun A' hA' ↦ ?_, ?_⟩
  · have hA := mem_ball_zero_iff.1 hA'
    have h1 := hD A' (mem_ball_zero_iff.2 (hA.trans_le (min_le_left _ _)))
    refine ⟨h1.1, h1.2, fun hA𝔤 ↦ ?_⟩
    have hmem : Dl A' ∈ {X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A |
        ∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)} := by
      refine linearizingMap_mem_of_spec_of_fderiv Hl hρ hΦan hΦb hΦ0 hright hHn
        (mem_ball_zero_iff.2 (hA.trans_le (min_le_right _ _))) ?_
        (fun j i ↦ Submodule.zero_mem _) fun X hX _ hXn j i ↦ ?_
      · have h0 : {X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A |
            ∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)} = ⋂ j, ⋂ i,
              (fun X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A ↦ X j i) ⁻¹'
                (Submodule.span ℂ (𝔤 : Set A) : Set A) :=
          Set.ext fun X ↦ ⟨fun h ↦ Set.mem_iInter.2 fun j ↦ Set.mem_iInter.2 fun i ↦ h j i,
            fun h j i ↦ Set.mem_iInter.1 (Set.mem_iInter.1 h j) i⟩
        rw [h0]
        exact isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ hcl.preimage (by fun_prop)
      · have hv : ∀ l, ScaledSup.toFun (A' - Hl X) l ∈ Submodule.span ℂ (𝔤 : Set A) := fun l ↦ by
          rw [ScaledSup.toFun_sub]
          exact Submodule.sub_mem _ (hA𝔤 l) (hHm X hX l)
        have h2 := hm (A' - Hl X) hv
        rw [Pi.sub_apply, Pi.sub_apply]
        exact Submodule.sub_mem _
          (h2.1 (mem_ball_zero_iff.2 (hXn.trans_lt (by linarith))) j i) (h2.2.1 j i)
    refine ⟨hmem, fun l ↦ ?_⟩
    rw [ScaledSup.toFun_sub]
    exact Submodule.sub_mem _ (hA𝔤 l) (hHm _ hmem l)
  · intro Act U P hP V
    obtain ⟨hPs, horth, hfam, hcol⟩ := H2 N K Mc hN.1.2 ϱ Ω hΩ hϱ.1.2 W α hα hαs.1.2 hW Q hQ S hSw
      Hl hHc P hP
    have h1 := hV P hPs hfam hcol
    exact ⟨hPs, horth, h1.1.mono (ball_subset_ball (min_le_left _ _)),
      fun A' hA' ↦ h1.2 A' (hA'.trans_le (min_le_left _ _))⟩

end LatticeGauge.Multiscale
