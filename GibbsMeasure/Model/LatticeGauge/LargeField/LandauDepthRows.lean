/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeCoordinates
public import GibbsMeasure.Model.LatticeGauge.LargeField.InvariantColourBridge
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauAPrioriSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthColour
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthIntertwiner
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerGaugeInvariance
public import GibbsMeasure.Model.LatticeGauge.RetainedLevelBondRange

/-!
# The Landau row estimate for invariant matrix colours

Read the projected divergence in the given colour space. Transport its
vanishing to the trace coordinates of all self-adjoint matrices, where the
a priori bound on a colour subspace applies to the same matrix field, for every
`L ≥ 2`. The constants are chosen before the tower.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge.Multiscale

open LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "E" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- The uniform a priori estimate on invariant colours. The input field only
needs its divergence in the chosen space. The datum is the unscaled linear
average on the retained bonds, including bonds entering from outside. -/
theorem exists_norm_le_of_retained_and_curlAdjointCurl
    {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (E →L[ℂ] E)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : E →L[ℂ] E) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hg : ∀ u, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u))
    (hU : ∀ u i j, (σ u : E →L[ℂ] E) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B₀ ≥ 1, ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (W : LatticeLink X ι → unitary A) (Y : FineField ι A L N K)
      (α B J : ℝ), 0 ≤ α → α ≤ ε → 0 ≤ B → 0 ≤ J →
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let f := backgroundDivergence (Pi.single · 1) W Y
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    (∀ x, f x ∈ 𝔤) →
    multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q a *ᵥ
      (fun z ↦ p z.1.2 (f z.1.1)) = 0 →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
      ‖(towerBlockSumAverage contourFamily W i Y l.1 : A)‖ ≤ B) →
    (∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun t ↦ (Y t : A)) l‖ ≤
      J * (layerScale L K Ω l.site ^ 3)⁻¹) →
    ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun r ↦ w r.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖ ≤ B₀ * (B + J) := by
  let τ := tracePositiveLinearMap n ℂ ℂ
  have htr : ∀ x y, τ (x * y) = τ (y * x) := tracePositiveLinearMap_mul_comm
  have hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ :
        A →L[ℂ] ℂ)) ((x : A) * x) := fun x hx ↦
    Matrix.re_map_mul_self_pos_of_tracial τ htr (fun _ h ↦ by
      have h1 : (1 : A).trace = 0 := congrArg (fun f ↦ f (1 : A)) h
      rw [Matrix.trace_one] at h1
      exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h1) x hx
  obtain ⟨κ₀, _, _, b₀, hb₀⟩ := Submodule.exists_basis_of_trace_mul_self_pos
    (𝔤 := selfAdjoint.submodule ℝ A) (τ := Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
    (fun x y ↦ congrArg Complex.re (htr x y)) fun x hx h ↦
      hτ0 ⟨x, hx⟩ fun hh ↦ h (congrArg Subtype.val hh)
  obtain ⟨hC0, -, hpb, hρ, -⟩ := Submodule.invariantColour_trace_coordinates b₀ τ le_rfl htr hb₀
  let ρ := Submodule.invariantColour b₀ (fun x y ↦ congrArg Complex.re (htr x y)) hb₀
  let q : A →ₗ[ℂ] EuclideanSpace ℂ κ₀ := (WithLp.linearEquiv 2 ℂ (κ₀ → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun i ↦ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).comp
      (ContinuousLinearMap.mul ℂ A (b₀ i))).toLinearMap)
  have hqi (y : A) (i : κ₀) : q y i = τ ((b₀ i : A) * y) := rfl
  have hq (u : unitary A) (y : A) :
      q (unitaryConj u y) = (ρ u : EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀) (q y) := by
    have h1 := Unitary.sum_smul_toEuclideanUnitary ((Unitary.conjRep ℝ A).subrepresentation
      (selfAdjoint.submodule ℝ A) Submodule.IsUnitaryConjInvariant.le_comap) id
        (fun _ _ ↦ rfl) b₀ (fun u ↦ Unitary.transpose_toMatrix_restrict_conjRep_mul_self
          (fun x y ↦ congrArg Complex.re (htr x y)) hb₀
            (Submodule.IsUnitaryConjInvariant.le_comap u)) u (q y)
    have h2 : ∑ i, q y i • (b₀ i : A) = y := PositiveLinearMap.sum_map_mul_smul_of_mem_span
      (b := b₀) le_rfl (fun i j ↦ htr (b₀ i) (b₀ j)) hb₀
        (Submodule.eq_top_iff'.mp span_selfAdjoint y)
    ext i
    rw [hqi, unitaryConj_apply]
    refine (congrArg (fun z : A ↦ τ ((b₀ i : A) * z))
      ((congrArg (fun z : A ↦ (u : A) * z * star (u : A)) h2).symm.trans h1.symm)).trans ?_
    rw [Finset.mul_sum, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Fintype.sum_ite_eq i
      fun j ↦ (ρ u : EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀) (q y) j)
    rw [mul_smul_comm, map_smul, smul_eq_mul, show τ ((b₀ i : A) * b₀ j) = _ from hpb i j,
      mul_ite, mul_one, mul_zero]
  obtain ⟨ν, r, ε, hε, transfer⟩ :=
    exists_multiscaleLandauProjection_mulVec_eq_zero_of_colour (ι := ι) b p hp σ hCσ hσ hg hU
      ρ hC0 hρ q hq hL ha
  obtain ⟨B', ε', r', ν', -, hε', H⟩ :=
    exists_norm_le_of_landau_of_curlAdjointCurl_subrepresentation (ι := ι) b₀ τ htr hb₀ le_rfl hτ0
      hL ha
  refine ⟨max 1 B', le_max_left _ _, max ν ν', max r r', min ε ε', lt_min hε hε', ?_⟩
  intro N K M _ ϱ Ω hN hr hΩ h0 X W Y α B J hα hαε hB hJ hW f Q w hf hE hdata hcurl
  refine (H N K M (le_of_max_le_right hN) ϱ Ω hΩ h0 (le_of_max_le_right hr) W α hα
    (hαε.trans (min_le_right _ _)) hW Y B J (fun l ↦ (Y l).2) ?_ hB hdata hJ hcurl).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hB hJ))
  refine (mulVec_trace_mul_backgroundDivergence_eq b₀ τ htr hb₀ le_rfl W _ Y).symm.trans ?_
  exact transfer (le_of_max_le_left hN) (le_of_max_le_left hr) hΩ contourFamily
    isContourChoice_contourFamily W (fun pl ↦
      norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le
        hε.le (fun _ _ ↦ hαε.trans (min_le_left _ _)) hW pl) f hf hE

end LatticeGauge.Multiscale
