/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOperatorSubspace

/-!
# Critical configurations and the equation (111) on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (75)–(84), (99)–(112), Proposition 5, pp. 293–294, at a real
subspace `𝔤` of the self-adjoint elements which is invariant under the conjugations, for every
`L ≥ 2`. The variations are the constrained fields: they satisfy (100) and take values in the
complex span of `𝔤`. A configuration `A'` in a small ball is critical for the functional in the new
coordinates, on the fibre of its data and among the fields with these variations, if and only if
`A' - H₁` solves the equation (111).

* `exists_isCriticalConfiguration_iff_criticalEquation_subrepresentation`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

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

open Metric in
open scoped Matrix.Norms.L2Operator in
/-- **The critical configurations are the solutions of the equation (111) on a colour subspace,
every `L ≥ 2`** (T. Bałaban, CMP 102 (1985), 277, (99)–(111), pp. 293–294, the equivalence behind
Proposition 5): `𝔤` is a real subspace of the self-adjoint elements invariant under the
conjugations. There are `r > 0`, `C, η₁ ≥ 0`, `α_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume,
the depth, the domain sequence and the background, with the following property at every background
of the class `𝔘_K({Ω_j}, α)` of (14), p. 280, `α ≤ α_*`. Let `H` be the lift of the constrained
minimiser, `D` the map (49) of the chart `A = A' - H D(A')`, `V` the remainder of the functional
and `β` the form of `Δ₁`. There is an operator `𝔊` with constrained values, `‖𝔊‖ ≤ C`, which inverts
`β` on the constrained fields. `V` is analytic on the ball of radius `r`. Let `G` be a constraint
whose kernel is the space of the constrained fields and `‖A'‖ < ε₃ ≤ r`. There is exactly one `H₁`
with the data `G A'` which is orthogonal to the constrained fields for `β`, and `A'` is critical for
the real part of the functional on the fibre of `G A'` in the ball of radius `ε₃` if and only if
`A₁ = A' - H₁` satisfies `A₁ + 𝔊 ∇𝒜(0) + 𝔊 ∇V(A₁ + H₁) = 0`, `∇` the gradient for the trace pairing
along a basis of `𝔤`. Not part of the statement: (48), that the averages are linear in `A'` on the
`𝔤`-valued fields, and the estimate (98) of `∇V`. The readings against the print are those of
`exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation`. -/
theorem exists_isCriticalConfiguration_iff_criticalEquation_subrepresentation [Nontrivial A]
    [Nonempty ι] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ r C η₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ η₁ ∧ 0 < αs ∧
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
    let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
      ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
        (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X l, ScaledSup.toFun (Hl X) l =
        ∑ i, (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          τ ((b q.2 : A) * X q.1.1 q.1.2)) ((l.site, l.dir), i) • (b i : A)) ∧
      ‖Hl‖ ≤ η₁ ∧
      (∀ X (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) i,
        (Q *ᵥ c (ScaledSup.toFun (Hl X))) (retainedLevelBond hΩ p.1 p.2, i) =
          (L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ))) * τ ((b i : A) * X p.1 p.2)) ∧
    let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) Hl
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
    let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (U x) (U δ) +
      P (U δ) (U x) - fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
    ∃ 𝔊 : ScaledSup Y →L[ℂ] ScaledSup S, ‖𝔊‖ ≤ C ∧ (∀ w, con (𝔊 w)) ∧
      (∀ δ, con δ → ∀ w, β δ (𝔊 w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      AnalyticOnNhd ℂ V (ball 0 r) ∧
      ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc),
        (∀ x, G x = 0 ↔ con x) → ∀ ε₃ ≤ r, ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
        (∃! H₁, G H₁ = G A' ∧ ∀ δ, G δ = 0 → β δ H₁ = 0) ∧
        ∀ H₁, G H₁ = G A' → (∀ δ, G δ = 0 → β δ H₁ = 0) →
          (IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (U B) +
              (1 / 2 : ℂ) * (P (U B) (U B) -
                fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
              G (ball 0 ε₃) (G A') A' ↔
            A' - H₁ + 𝔊 (ScaledSup.dualGradient S Y (fun i ↦ (b i : A))
              ((fderiv ℂ Act 0).comp U)) +
              𝔊 (ScaledSup.dualGradient S Y (fun i ↦ (b i : A)) (fderiv ℂ V A')) = 0) := by
  obtain ⟨C, η₁, α₁, ϱ₁, ν₁, hC, hη₁, hα₁, H1⟩ :=
    exists_criticalOperator_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨r, α₂, ϱ₂, ν₂, hr, hα₂, H2⟩ :=
    exists_isCriticalConfiguration_re_iff_of_norm_le.{_, _, _, 0, 0} (ι := ι) (A := A) hL η₁
  obtain ⟨ε₀, ϱ₀, ν₀, hε₀, HP⟩ :=
    exists_pullbackGauge_constrained_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  refine ⟨r, C, η₁, min α₁ (min α₂ ε₀), max ϱ₁ (max ϱ₂ ϱ₀), max ν₁ (max ν₂ ν₀), hr, hC, hη₁,
    lt_min hα₁ (lt_min hα₂ hε₀), fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  obtain ⟨Hl, hHl, hHn, hHQ, 𝔊, hcon, hinv, h𝔊n, -⟩ :=
    H1 N K Mc hN.1 ϱ Ω hΩ hϱ.1 W α hα hαs.1 hW Q hQ
  have hsymm := (HP N K Ω hΩ.isMultiscaleGeometry hN.2.2 ϱ hϱ.2.2 hΩ.separated_of_one_le W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hαs.2.2 (sq_nonneg _))) Q hQ).2.1
  intro Q' H D R Sπ Δπ Tπ M₀ S Y c con
  refine ⟨Hl, hHl, hHn, hHQ, ?_⟩
  intro Φ Dl Act U P hP V β
  have hV := (H2 N K Mc hN.2.1 ϱ Ω hΩ hϱ.2.1 W α hα hαs.2.1 hWp S
    (fun l ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l) Hl hHn
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) P).2.1
  -- the two forms of `β`
  have hβ : ∀ δ x, β δ x = c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) -
      (1 / 2 : ℂ) * fderiv ℂ Act 0 (ScaledSup.toFun (Hl (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))) := fun δ x ↦ by
    have h1 : P (U x) (U δ) = P (U δ) (U x) := by
      rw [hP, hP]
      exact hsymm.dotProduct_mulVec_comm
    have h2 : P (U δ) (U x) = c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) := hP _ _
    simp only [β]
    rw [h1, h2]
    have h3 : ∀ p j : ℂ, (1 / 2 : ℂ) * (p + p - j) = p - (1 / 2 : ℂ) * j := fun p j ↦ by ring
    exact h3 _ _
  have hinv' : ∀ δ, con δ → ∀ w, β δ (𝔊 w) =
      ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l) := fun δ hδ w ↦
    (hβ δ _).trans (hinv δ hδ w)
  refine ⟨𝔊, h𝔊n, hcon, hinv', hV, fun {Zc} _ _ G hG ε₃ hε₃ A' hA' ↦ ?_⟩
  exact existsUnique_and_isCriticalConfiguration_iff_of_mem_span b h𝔤 τ htr hb S Y
    (P.bilinearComp U U) ((fderiv ℂ Act 0).comp (U.comp Hl)) (fderiv ℂ (fderiv ℂ Φ) 0) G
    (fun x hx ↦ ((hG x).1 hx).2.2) 𝔊 (fun w ↦ (hG _).2 (hcon w))
    (fun δ hδ w ↦ hinv' δ ((hG δ).1 hδ) w) (Act 0) ((fderiv ℂ Act 0).comp U)
    (hV A' (mem_ball_zero_iff.2 (hA'.trans_le hε₃))).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hA'))

end LatticeGauge.Multiscale
