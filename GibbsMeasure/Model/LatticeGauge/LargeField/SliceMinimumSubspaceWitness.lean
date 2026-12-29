/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedFieldCurrentSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeTowerOuterRetained
public import GibbsMeasure.Model.LatticeGauge.LargeField.SliceMinimumSubspace

/-!
# Witness of the minimum on the Landau slice

For all values of the thresholds there are a domain sequence of depth two whose first domain is the
torus and a background at which the minimum of `exists_minimum_landauSlice_subrepresentation` is not
the background: the first variation of the action does not vanish on the constrained fields.

* `exists_constrainedField_fderiv_action_ne_zero_of_root_subrepresentation`;
* `exists_minimum_landauSlice_ne_zero_witness`.
-/

@[expose] public section

open Finset Matrix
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

open scoped Matrix.Norms.L2Operator in
/-- `exists_constrainedField_fderiv_action_ne_zero_subrepresentation` on a domain sequence whose
first domain is the torus: at depth two no object reads `Ω 0`. -/
theorem exists_constrainedField_fderiv_action_ne_zero_of_root_subrepresentation [Nonempty κ]
    [Nontrivial A] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {αs : ℝ} (hαs : 0 < αs) (ϱs : ℝ)
    (νs : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (ϱ α : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (W : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary A),
      νs ≤ N ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧ IsDomainSequence L N 2 1 ϱ Ω ∧ Ω 0 = univ ∧
      (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 2 Set.univ ∧
      (∃ h : LatticeLink (ι → ZMod (towerSize L N 2)) ι → selfAdjoint A,
        (∀ l, (h l : A) ∈ 𝔤) ∧ W = fun l ↦ selfAdjoint.expUnitary (h l)) ∧
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω × κ)
      (((ι → ZMod (towerSize L N 2)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W 2 Ω →
    let Q' := cellKernelMatrix L 2 Ω
      (fun c z ↦ gaugeAverageKernel L N 2 contourFamily 2 Ω W c z ρ𝔤)
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 2)))} → _)
    let R := multiscaleLandauProjection univ L 2 Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N 2)) ι → A)
      (p : ((ι → ZMod (towerSize L N 2)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    ∃ x, (Q *ᵥ c x = 0 ∧ (R * Dᴴ) *ᵥ c x = 0 ∧ ∀ l, x l ∈ Submodule.span ℂ (𝔤 : Set A)) ∧
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 x ≠ 0 := by
  obtain ⟨N, hN0, ϱ, α, Ω, W, h1, h2, h3, h4, hΩ, hout, h0, hW, hWh, HX⟩ :=
    exists_constrainedField_fderiv_action_ne_zero_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0
      hL ha hμν hαs ϱs νs
  refine ⟨N, hN0, ϱ, α, fun j ↦ if j = 0 then univ else Ω j, W, h1, h2, h3, h4,
    hΩ.ite_zero_univ, rfl, hout, h0, ?_, hWh, ?_⟩
  · with_unfolding_all exact hW
  · with_unfolding_all exact HX

open scoped Matrix.Norms.L2Operator in
/-- **Witness of `exists_minimum_landauSlice_subrepresentation` for all values of the thresholds**:
`𝔤 ≠ 0` is a real subspace of the self-adjoint elements invariant under the conjugations and
`μ₀ < ν₀` are two directions. There are `r₀ > 0` and `B ≥ 0` such that for `α_* > 0`, `ϱ_*`, `ν_*`
there are a volume `N ≥ ν_*`, a domain sequence of depth two with `Ω₀` the torus, `Ω₁` proper and
`0 ∈ Ω₂`, `ϱ ≥ ϱ_*`, and a background of the class of T. Bałaban, CMP 102 (1985), 277, (14), p. 280,
`0 < α ≤ α_*`, with links `exp(i h(l))`, `h(l) ∈ 𝔤`, whose minimum `y₀` on the slice,
`‖y₀‖ ≤ B α`, is not `0`: the action of `exp(i y₀) W` is less than that of `W`. The links of the
background commute, so for the `2 × 2` matrices no commutator term is tested. Not shown: a lower
bound of `‖y₀‖`. -/
theorem exists_minimum_landauSlice_ne_zero_witness [Nonempty κ] [Nontrivial A]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ r₀ B : ℝ, 0 < r₀ ∧ 0 ≤ B ∧ ∀ αs : ℝ, 0 < αs → ∀ (ϱs : ℝ) (νs : ℕ),
    ∃ (N : ℕ) (_ : NeZero N) (ϱ α : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (W : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary A),
      νs ≤ N ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧ IsDomainSequence L N 2 1 ϱ Ω ∧ Ω 0 = univ ∧
      (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 2 Set.univ ∧
      (∃ h : LatticeLink (ι → ZMod (towerSize L N 2)) ι → selfAdjoint A,
        (∀ l, (h l : A) ∈ 𝔤) ∧ W = fun l ↦ selfAdjoint.expUnitary (h l)) ∧
    let Q' := cellKernelMatrix L 2 Ω
      (fun c z ↦ gaugeAverageKernel L N 2 contourFamily 2 Ω W c z ρ𝔤)
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 2)))} → _)
    let R := multiscaleLandauProjection univ L 2 Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) 2 Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2))) 2 Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N 2)) ι → A)
      (p : ((ι → ZMod (towerSize L N 2)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let Φ : ScaledSup S → (j : Fin (2 + 1)) → retainedBonds L N 2 Ω j → A := fun Z ↦
      structureNewCoordC contourFamily W (retainedBonds L N 2 Ω) (ScaledSup.toFun Z)
    let 𝒜 : ScaledSup S → ℝ := fun y ↦ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W (ScaledSup.toFun y)).re
    let T : Set (ScaledSup S) := {y | (∀ l, ScaledSup.toFun y l ∈ 𝔤) ∧ Φ y = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun y) = 0}
    ∃ y₀ ∈ T, y₀ ≠ 0 ∧ ‖y₀‖ ≤ B * α ∧ ‖y₀‖ < r₀ ∧ 𝒜 y₀ < 𝒜 0 ∧
      ∀ y ∈ T, ‖y‖ < r₀ → 𝒜 y₀ ≤ 𝒜 y := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨r₀, B, α₁, ϱ₁, ν₁, hr₀, hB, hα₁, H⟩ :=
    exists_minimum_landauSlice_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨α₂, hα₂, ν₂, ϱ₂, H2⟩ :=
    exists_mulVec_eq_zero_iff_fderiv_structureNewCoordC_eq_zero_subrepresentation (ι := ι) b τ htr
      hb h𝔤 hτ0 hL
  obtain ⟨α₃, hα₃, _, -, _, -, ν₃, H3⟩ :=
    exists_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  refine ⟨r₀, B, hr₀, hB, fun αs hαs ϱs νs ↦ ?_⟩
  obtain ⟨N, hN0, ϱ, α, Ω, W, hN, hϱ, hα, hαs', hΩ, hΩ0, hout, h0, hW, hWh, HX⟩ :=
    exists_constrainedField_fderiv_action_ne_zero_of_root_subrepresentation (ι := ι) b τ htr hb h𝔤
      hτ0 hL ha hμν
      (lt_min hαs (lt_min (lt_min hα₁ hα₂) (lt_min hα₃ (div_pos hr₀ (by positivity : 0 < B + 1)))))
      (max ϱs (max ϱ₁ (max ϱ₂ (2 * (Fintype.card ι + 1) * L)))) (max νs (max ν₁ (max ν₂ ν₃)))
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs'
  obtain ⟨hα0, ⟨hα1, hα2⟩, hα3, hαr⟩ := hαs'
  refine ⟨N, hN0, ϱ, α, Ω, W, hN.1, hϱ.1, hα, hα0, hΩ, hΩ0, hout, h0, hW, hWh, ?_⟩
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L 2 Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα.le (fun _ _ ↦ le_rfl) hW
  obtain ⟨x, ⟨hQx, hRx, hxs⟩, hJx⟩ := HX _ rfl
  obtain ⟨y₀, hy₀, hyn, hmin, -, hy0⟩ :=
    H N 2 1 hN.2.1 ϱ Ω hΩ hΩ0 hϱ.2.1 W α hα.le hα1 hW
  intro Q' D R S c Φ 𝒜 T
  have hSw : ∀ l, layerScale L 2 Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) 2 Ω l
  have hne : y₀ ≠ 0 := fun h ↦ hJx (hy0 h (ScaledSup.ofFun S x) hxs
    ((H2 N 2 1 hN.2.2.1 ϱ Ω hΩ hΩ0 hϱ.2.2.1 W α hα.le hα2 hWp S hSw (ScaledSup.ofFun S x) hxs).1
      hQx) hRx)
  have h0T : (0 : ScaledSup S) ∈ T := by
    refine ⟨fun l ↦ 𝔤.zero_mem,
      (H3 N 2 1 hN.2.2.2 ϱ Ω hΩ hϱ.2.2.2 W α hα.le hα3 hWp _ S hSw).2.1, ?_⟩
    have h1 : c (ScaledSup.toFun (0 : ScaledSup S)) = 0 := funext fun p ↦ by
      change τ ((b p.2 : A) * (0 : A)) = 0
      rw [mul_zero, map_zero]
    rw [h1, mulVec_zero]
  have h1 := hmin 0 h0T (by rw [norm_zero]; exact hr₀)
  refine ⟨y₀, hy₀, hne, hyn, hyn.trans_lt ?_, lt_of_le_of_ne h1.1 fun h ↦ hne (h1.2 h.ge).symm,
    fun y hy hyr ↦ (hmin y hy hyr).1⟩
  have h2 := (le_div_iff₀ (by positivity)).1 hαr
  linarith

end LatticeGauge.Multiscale
