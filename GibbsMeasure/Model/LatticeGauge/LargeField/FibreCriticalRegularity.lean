/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapSlice
public import GibbsMeasure.Model.LatticeGauge.LargeField.FibreFunctionalBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.FirstVariationJetBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.InvariantColourBridge
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthQuadratic
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRegularity
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthStationarity
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauIdentitySubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledMinimizerLiftGradientSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.RemainderGradientSubspace

/-!
# The second-order bound at a critical field of a fibre

T. Bałaban, CMP 102 (1985), 277, (123)–(140), pp. 296–299: a critical configuration `exp(i y) W` of
the action on the configurations with given averages satisfies the second-order bound
`‖(D⋆ D y)(l)‖ ≤ O(1) (α + ‖y‖) ℓ(l)⁻³`, `‖y‖` the norm (43), at a background `W` of the class (14)
and at every scale; so `exp(i y) W` is in the class (2) with the threshold `O(1) (α + ‖y‖)`. Here
`𝔤` is a real subspace of the self-adjoint elements invariant under the conjugations by all
unitaries, `L ≥ 2`, the averages have any value and `y` is in no particular gauge.

* `Multiscale.exists_fderiv_action_of_isCriticalConfiguration_subrepresentation`: the first
  variation at a critical field;
* `Multiscale.exists_norm_curlAdjointCurl_le_of_isCriticalConfiguration_subrepresentation`;
* `Multiscale.exists_twistField_mem_domainRegularSet_of_isCriticalConfiguration_subrepresentation`.
-/

@[expose] public section

open Filter Finset Matrix Metric Topology
open scoped ComplexOrder

namespace LatticeGauge

namespace Multiscale

/-- **The covariant curl-curl keeps the values in an invariant subspace.** -/
theorem curlAdjointCurl_mem_of_unitary_conj_mem {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X]
    [Fintype ι] [LinearOrder ι] (e : ι → X) (W : LatticeLink X ι → unitary A) {𝔫 : Submodule ℂ A}
    (h𝔫 : ∀ u : unitary A, ∀ n ∈ 𝔫, (u : A) * n * star (u : A) ∈ 𝔫) {Y : LatticeLink X ι → A}
    (hY : ∀ l, Y l ∈ 𝔫) (l : LatticeLink X ι) : curlAdjointCurl e W 1 Y l ∈ 𝔫 := by
  have hc (x : X) (μ ν : ι) : covariantSquareCurl e W Y x μ ν ∈ 𝔫 := by
    rw [covariantSquareCurl_apply, unitaryConj_apply, unitaryConj_apply]
    exact 𝔫.sub_mem (𝔫.sub_mem (𝔫.add_mem (hY _) (h𝔫 _ _ (hY _))) (h𝔫 _ _ (hY _))) (hY _)
  rw [curlAdjointCurl_eq, one_pow, inv_one, one_smul]
  refine 𝔫.sum_mem fun ν _ ↦ 𝔫.sub_mem (hc _ _ _) ?_
  rw [unitaryConj_apply]
  exact h𝔫 _ _ (hc _ _ _)

/-- **The fine sum of the kernel of a lift**: for a retained row `p` with anchor `a_p` and scale
`s_p`, `∑_l ℓ(l)⁻³ e^{-δ D(l, a_p)} s_p⁻¹ ≤ d L^{d+3} S(δ/2) s_p^{d-4}`, for separations `ϱ`
with `(d + 3) log L ≤ (δ / 2) (ϱ - 1)` and `2 d log L ≤ (δ / 4) (ϱ - 1)`. -/
theorem sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_anchor_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 1 < ϱ) {δ ν : ℝ} (hν : 0 < ν)
    (hνδ : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) :
    ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, (layerScale L K Ω l.site ^ 3)⁻¹ *
        (Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) ≤
      Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L ν *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨y, hy⟩ : ∃ y : ι → ZMod (towerSize L N K), y =
      (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, rfl⟩
  have hla := layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1)
    (isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2)
  have hsa : layerScale L K Ω y = (L : ℝ) ^ (K - (p.1 : ℕ)) := by
    rw [hy, layerScale, hla.1]
  have hs : 0 < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
  have hsum := sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le hgeom hϱ
    hΩ.separated_of_one_le hν hνδ hcond y
  rw [hsa] at hsum
  rw [← hy, Abelian.sum_latticeLink_eq]
  have hz : ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) =
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 3)⁻¹ *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by
    rw [zpow_sub₀ hs.ne', zpow_natCast, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_succ]
    norm_num
  simp only [← mul_assoc, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hz]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsum (inv_nonneg.2 hs.le)) (Nat.cast_nonneg (Fintype.card ι))).trans
      (le_of_eq ?_))
  · simp only [mul_assoc]
  · ring

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  [𝔤.IsUnitaryConjInvariant]

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

include htr in
/-- **The first variation of the action at a small field, on the lift of a datum on one row**: there
are a lift of the data on the retained rows as in
`exists_completedLift_remainder_spec_subrepresentation` and constants bound before the volume, the
depth, the domain sequence and the background, such that at a background of the class (14) with
`α ≤ α_*`, for a field `y` of norm (43) at most `r ≤ 1` and a datum `w ∈ 𝔤 ⊗ ℂ` on one row `p`,
`‖𝒜′(y)(H(w δ_p))‖ ≤ C (α + r) s_p^{d-4} ‖w‖`. The gradient of the kernel of `H` is used, so no
second derivative of `y` occurs. -/
theorem exists_lift_norm_fderiv_action_single_le_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ C η₁ δ₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < η₁ ∧ 0 < δ₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X, (∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)) → ∀ l,
        ScaledSup.toFun (Hl X) l ∈ Submodule.span ℂ (𝔤 : Set A)) ∧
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
      ∀ (y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (r : ℝ), r ≤ 1 →
        ‖ScaledSup.ofFun S y‖ ≤ r →
        ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        ∀ w ∈ Submodule.span ℂ (𝔤 : Set A),
          ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) y
            (ScaledSup.toFun (Hl fun j i ↦
              (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, i⟩))‖ ≤
          C * (α + r) * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖ := by
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨κ, _, _, b, hb⟩ := Submodule.exists_basis_of_trace_mul_self_pos (𝔤 := 𝔤) (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) fun x hx h ↦
      hτ0 ⟨x, h𝔤 hx⟩ fun hh ↦ h (congrArg Subtype.val hh)
  obtain ⟨_, _, η₁, δ₁, α₁, ϱ₁, ν₁, -, -, hη₁, hδ₁, hα₁, H1⟩ :=
    exists_completedLift_remainder_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL one_pos
  obtain ⟨δ₂, ζ₀, ζ₁, εs, εJs, ϱ₂, ν₂, hδ₂, hζ₀, hζ₁, hεs, hεJs, H2⟩ :=
    exists_norm_grad_lift_pullbackGauge_constrainedMinimizer_single_le_subrepresentation (ι := ι) b
      τ htr hb h𝔤 hτ0 (.id ℂ A) (fun _ _ _ ↦ rfl) hL one_pos
  obtain ⟨C₃, hC₃, H3⟩ := exists_norm_fderiv_weightedWilsonActionC_le_sum_unitaryConj_sub
    (ι := ι) (L := L) τ htr
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι) :=
    ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min δ₁ δ₂ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min hδ₁ hδ₂
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
      layerSumConst (Fintype.card ι) L (δ / 2) := ⟨_, rfl⟩
  have hE₀0 : 0 ≤ E₀ := by
    have := layerSumConst_nonneg (Fintype.card ι) L (δ / 2)
    rw [hE₀]
    positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = η₁ + Fintype.card ι * (ζ₀ + ζ₁ * εJs) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  refine ⟨C₃ * (η * E₀), η₁, δ₁, min (min α₁ 1) (min εs (εJs / X)),
    max (max ϱ₁ ϱ₂) (max (4 * L) (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ)),
    max ν₁ ν₂, by positivity, hη₁, hδ₁,
    lt_min (lt_min hα₁ one_pos) (lt_min hεs (div_pos hεJs hX0)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨hϱ1, hϱ2⟩, hϱL, hϱ4⟩ := hϱ
  obtain ⟨⟨hα1, hαone⟩, hαε, hαJ⟩ := hαs
  intro S
  obtain ⟨Hl, -, hHf, hHn, hHs, hHa, hHk, -⟩ := H1 N K Mc hN.1 ϱ Ω hΩ hϱ1 W α hα hα1 hW _ rfl
  obtain ⟨hWp, hWJ⟩ :=
    norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hαone (.id ℂ A) hW
  have hJ : X * α ≤ εJs := (le_div_iff₀' hX0).1 hαJ
  have hgr := H2 N K Mc hN.2 ϱ Ω hΩ hϱ2 W α hα hαε hWp (X * α) (by positivity) hJ
    (by rw [hX]; exact hWJ) _ rfl
  have hu1 : 0 < ϱ - 1 := by
    have : 0 ≤ 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ := by positivity
    linarith
  have hkey : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L ≤ (ϱ - 1) * δ := by
    have h1 : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ ≤ ϱ - 1 := by linarith
    exact (div_le_iff₀ hδ0).1 h1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  have hν1 : δ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * Real.log L ≤ δ / 2 * (ϱ - 1) := by linarith
    have h3 := (div_le_iff₀ hu1).2 h1
    rw [mul_div_assoc] at h3
    linarith
  have hν2 : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 * (ϱ - 1) := by linarith
  refine ⟨Hl, fun X hX l ↦ ?_, hHn, hHs, hHa, hHk, fun y r hr hy p w hw ↦ ?_⟩
  · rw [hHf X hX]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 < layerScale L K Ω x :=
    layerScale_pos (NeZero.pos L) x
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hy
  obtain ⟨D, hD⟩ : ∃ D : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ, ∀ l, D l =
      layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
        (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, fun _ ↦ rfl⟩
  have hD0 (l) : 0 ≤ D l := by
    rw [hD]
    exact layerDist_nonneg (Nat.cast_nonneg L) _ _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  obtain ⟨h, hh⟩ : ∃ h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, h =
      ScaledSup.toFun (Hl fun j i ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, i⟩) := ⟨_, rfl⟩
  have hw' : ∀ (j : Fin (K + 1)) (i : retainedBonds L N K Ω j),
      (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, i⟩ ∈
        Submodule.span ℂ (𝔤 : Set A) := fun j i ↦ by
    by_cases hp : (⟨j, i⟩ : Σ j : Fin (K + 1), retainedBonds L N K Ω j) = p
    · rw [hp, Pi.single_eq_same]
      exact hw
    · rw [Pi.single_eq_of_ne hp]
      exact Submodule.zero_mem _
  -- the two kernels at the common rate
  have hval (l) : ‖h l‖ ≤ η₁ * Real.exp (-(δ * D l)) * m * ‖w‖ := by
    have h1 := hHk p w l
    rw [← hD, ← hm, ← hh] at h1
    have h2 : Real.exp (-(δ₁ * D l)) ≤ Real.exp (-(δ * D l)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hδ ▸ min_le_left _ _) (hD0 l)))
    exact h1.trans (by gcongr)
  have hgrad (l) (ν : ι) :
      ‖unitaryConj (W ⟨l.site, ν⟩) (h ⟨l.site + Pi.single ν 1, l.dir⟩) - h l‖ ≤
        (ζ₀ + ζ₁ * εJs) * Real.exp (-(δ * D l)) * m * (layerScale L K Ω l.site)⁻¹ * ‖w‖ := by
    have h1 := hgr p w l ν
    have h0 := fun l ↦ hHf _ hw' l
    rw [← hh] at h0
    rw [h0, h0]
    rw [← hD, ← hm] at h1
    refine h1.trans ?_
    have h2 : Real.exp (-(δ₂ * D l)) ≤ Real.exp (-(δ * D l)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hδ ▸ min_le_right _ _) (hD0 l)))
    have h3 : 0 ≤ (layerScale L K Ω l.site)⁻¹ := inv_nonneg.2 (hℓ _).le
    have h4 : 0 ≤ ζ₀ + ζ₁ * (X * α) := by positivity
    gcongr
  -- the weak form of the first variation
  have hweak := H3 hΩ hϱL W hα hαone hW
    (w := fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
    (w' := fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun l ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l)
    (fun k ↦ pow_le_pow_left₀ (hℓ _).le (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2)
    y hr hy h
  rw [← hh]
  refine hweak.trans ?_
  have hterm (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      (layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ + (layerScale L K Ω l.site ^ 2)⁻¹ *
        ∑ ν, ‖unitaryConj (W ⟨l.site, ν⟩) (h ⟨l.site + Pi.single ν 1, l.dir⟩) - h l‖ ≤
      η * ‖w‖ * ((layerScale L K Ω l.site ^ 3)⁻¹ * (Real.exp (-(δ * D l)) * m)) := by
    have h1 : ∑ ν, ‖unitaryConj (W ⟨l.site, ν⟩) (h ⟨l.site + Pi.single ν 1, l.dir⟩) - h l‖ ≤
        Fintype.card ι * ((ζ₀ + ζ₁ * εJs) * Real.exp (-(δ * D l)) * m *
          (layerScale L K Ω l.site)⁻¹ * ‖w‖) := by
      refine (sum_le_sum fun ν _ ↦ hgrad l ν).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left (hval l)
      (inv_nonneg.2 (pow_nonneg (hℓ l.site).le 3))
    have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (pow_nonneg (hℓ l.site).le 2))
    refine (add_le_add h2 h3).trans_eq ?_
    have h4 := (hℓ l.site).ne'
    rw [hη]
    field_simp
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ ↦ hterm l) (by positivity)).trans ?_
  have hsum := sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_anchor_le hΩ
    (by linarith : 1 < ϱ) (half_pos hδ0) hν1 hν2 p
  simp only [← hD, ← hm, ← hE₀] at hsum
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hη0 (norm_nonneg w))) (by positivity)).trans_eq ?_
  ring

/-- **The complex span of a real subspace of self-adjoint elements is closed under the adjoint.** -/
theorem _root_.Submodule.star_mem_span_complex_of_le_selfAdjoint {A : Type*} [CStarAlgebra A]
    {𝔤 : Submodule ℝ A} (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) {z : A}
    (hz : z ∈ Submodule.span ℂ (𝔤 : Set A)) : star z ∈ Submodule.span ℂ (𝔤 : Set A) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rw [selfAdjoint.mem_iff.1 (h𝔤 hx)]
    exact Submodule.subset_span hx
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

include htr in
/-- **The first variation of the action at a critical field of a fibre** (T. Bałaban, CMP 102
(1985), 277, (127)–(133), pp. 297–298), on a colour subspace, every `L ≥ 2`. There are `r > 0`,
`C ≥ 0`, `α_* > 0`, `ϱ_*`, `ν_*`, bound before the volume, the depth, the domain sequence and the
background, such that for a `𝔤`-valued `y` with `‖y‖ < r`, critical for the action of `exp(i y) W`
among the `𝔤`-valued fields with the logarithmic averages of `y`:
* `‖𝒜′(y)(u δ_l)‖ ≤ C (α + ‖y‖) ℓ(l)⁻³ ‖u‖` for `u ∈ 𝔤`;
* on the fields `d` of zero linear averages `𝒜′(y) d = g d`, with a functional `g` of the second
  order, `‖g(u δ_l)‖ ≤ C (α + ‖y‖) ‖y‖ ℓ(l)⁻³ ‖u‖`: the variations of the fibre at `y` are
  `d - H D′(x) d`, `x` the point of the chart (47) over `y`, and `g d = 𝒜′(y)(H D′(x) d)`. -/
theorem exists_fderiv_action_of_isCriticalConfiguration_subrepresentation [Nontrivial A]
    [Nonempty ι] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r C αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 ≤ C ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let act := fun y : FineField ι A L N K ↦
      plaquetteAction (Pi.single · 1) τᵣ univ (twistField W y)
    let data := fun (y : FineField ι A L N K) (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦
      towerNewCoord contourFamily W i y c.1
    ∀ y : FineField ι A L N K, (∀ l, (y l : A) ∈ 𝔤) →
      ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ < r →
      IsCriticalConfiguration id act data {z | ∀ l, (z l : A) ∈ 𝔤} (data y) y →
      let 𝒜 := fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) fun l ↦ (y l : A)
      (∀ l, ∀ u ∈ 𝔤, ‖𝒜 (Pi.single l u)‖ ≤
        C * (α + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖) *
          (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) ∧
      ∃ g : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
        (∀ l, ∀ u ∈ Submodule.span ℂ (𝔤 : Set A), ‖g (Pi.single l u)‖ ≤
          C * ((α + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖) *
            ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) ∧
        ∀ d : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          (∀ l, d l ∈ Submodule.span ℂ (𝔤 : Set A)) →
          (∀ (j : Fin (K + 1)) (i : retainedBonds L N K Ω j),
            (towerBlockSumAverage contourFamily W j (fun l ↦ realPart (d l)) i.1 : A) +
              Complex.I • (towerBlockSumAverage contourFamily W j
                (fun l ↦ imaginaryPart (d l)) i.1 : A) = 0) → 𝒜 d = g d := by
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨κ, _, _, b, hb⟩ := Submodule.exists_basis_of_trace_mul_self_pos (𝔤 := 𝔤) (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) fun x hx h ↦
      hτ0 ⟨x, h𝔤 hx⟩ fun hh ↦ h (congrArg Subtype.val hh)
  obtain ⟨π, -, hπfix, hπmem, -, -, -⟩ :=
    Submodule.IsUnitaryConjInvariant.exists_traceProjection (b := b)
      (PositiveLinearMap.eq_zero_of_map_star_mul_self_of_trace htr hτ0) h𝔤 htr hb
  obtain ⟨C₀, η₁, δ₀, α₁, ϱ₁, ν₁, hC₀, hη₁, hδ₀, hα₁, H1⟩ :=
    exists_lift_norm_fderiv_action_single_le_subrepresentation (ι := ι) τ htr h𝔤 hτ0 hL
  obtain ⟨r₅, hr₅, C₅, hC₅, α₅, hα₅, ν₅, ϱ₅, H5⟩ :=
    exists_norm_apply_single_le_of_apply_sub_linearizingMap_eq_zero (ι := ι) (A := A) hL hη₁ hδ₀
  obtain ⟨r₄, hr₄, C₄, hC₄, α₄, hα₄, ν₄, ϱ₄, H4⟩ :=
    exists_norm_sum_clm_fderiv_linearizingMap_single_le (ι := ι) (A := A) hL hη₁ hδ₀
  obtain ⟨α₆, hα₆, ρ₆, hρ₆, M, hM, ν₆, H6⟩ :=
    LatticeGauge.exists_structureNewCoordC_star_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₇, hα₇, ν₇, ϱ₇, H7⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  obtain ⟨ν₈, ϱ₈, ε₈, hε₈, τ₈, hτ₈, _, _, H8⟩ :=
    LargeField.exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) A hL
  obtain ⟨α₉, hα₉, ρ₉, hρ₉, M₉, -, ν₉, H9⟩ :=
    exists_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  -- the constants
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min ρ₆ ρ₉ := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min hρ₆ hρ₉
  have hM0 : 0 ≤ M := hM
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η₁ + 1)))
    (1 / (4 * η₁ * (2 * (24 * M / ρ ^ 2)) + 1)) := ⟨_, rfl⟩
  have hb₁0 : 0 < b₁ := by
    rw [hb₁]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = min (b₁ / 8) (min (min r₄ r₅) (τ₈ / 2)) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by
    rw [hr₀]
    exact lt_min (by positivity) (lt_min (lt_min hr₄ hr₅) (by positivity))
  have hr₀b : 8 * r₀ ≤ b₁ := by
    have : r₀ ≤ b₁ / 8 := by rw [hr₀]; exact min_le_left _ _
    linarith
  have hr₀45 : r₀ ≤ min r₄ r₅ := by rw [hr₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr₀8 : 2 * r₀ ≤ τ₈ := by
    have : r₀ ≤ τ₈ / 2 := by rw [hr₀]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨min (r₀ / 2) 1, max (C₅ * ‖π‖ * C₀) (2 * (C₄ * ‖π‖ * C₀)),
    min (min α₁ (min α₄ α₅)) (min (min 1 ε₈) (min α₆ (min α₇ α₉))),
    max (max ϱ₁ (max ϱ₄ ϱ₅)) (max (max ϱ₇ ϱ₈) (2 * (Fintype.card ι + 1) * L)),
    max (max ν₁ (max ν₄ ν₅)) (max (max ν₆ ν₇) (max ν₈ ν₉)), lt_min (by positivity) one_pos,
    le_max_of_le_left (by positivity), lt_min (lt_min hα₁ (lt_min hα₄ hα₅))
      (lt_min (lt_min one_pos hε₈) (lt_min hα₆ (lt_min hα₇ hα₉))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨hϱ1, hϱ4, hϱ5⟩, ⟨hϱ7, hϱ8⟩, hϱd⟩ := hϱ
  obtain ⟨⟨hα1, hα4, hα5⟩, ⟨-, hα8⟩, hα6, hα7, hα9⟩ := hαs
  intro S act data y hy𝔤 hyr hcrit
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 < layerScale L K Ω x :=
    layerScale_pos (NeZero.pos L) x
  obtain ⟨Hl, hHS, hHn, hHs, hHa, hHk, hHf⟩ := H1 N K Mc hN.1.1 ϱ Ω hΩ hϱ1 W α hα hα1 hW
  obtain ⟨σ, hσ, hσn, hσc, hσi⟩ := ScaledSup.exists_starCLM (S := S)
    fun Z ↦ (LatticeGauge.norm_ofFun_star_covariantGradScaling _ W Z).le
  let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
    structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
  obtain ⟨hΦan, hΦ0, hΦb, hΦs⟩ := H6 N K Mc hN.2.1.1 ϱ Ω hΩ hϱd W α hα hα6 hWp _ S hSw
    fun Z ↦ (LatticeGauge.norm_ofFun_star_covariantGradScaling _ W Z).le
  have hΦa := H7 N K Mc hN.2.1.2 ϱ Ω hΩ hϱ7 W α hα hα7 hWp _ S
  obtain ⟨-, -, -, hΦm⟩ := H9 N K Mc hN.2.2.2 ϱ Ω hΩ hϱd W α hα hα9 hWp _ S hSw
  -- the complex span of `𝔤`
  obtain ⟨𝔫, h𝔫⟩ : ∃ 𝔫 : Submodule ℂ A, 𝔫 = Submodule.span ℂ (𝔤 : Set A) := ⟨_, rfl⟩
  rw [← h𝔫] at hHS hHf hπfix hπmem
  have hcl : IsClosed (𝔫 : Set A) := Submodule.isClosed_of_finiteDimensional _
  have hu : ∀ u : unitary A, ∀ n ∈ 𝔫, (u : A) * n * star (u : A) ∈ 𝔫 := fun u n hn ↦ by
    rw [h𝔫] at hn ⊢
    exact Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hn
  have hl : ∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫 := fun a n hn ↦
    Submodule.lie_mem_of_unitary_conj_mem hcl hu a hn
  have hm := hΦm 𝔫 hl fun g n hn ↦ Submodule.units_conj_mem_of_unitary hcl hl hu g hn
  have h𝔤𝔫 : ∀ x ∈ 𝔤, x ∈ 𝔫 := fun x hx ↦ h𝔫 ▸ Submodule.subset_span hx
  let 𝒮 : Submodule ℂ (ScaledSup S) :=
    { carrier := {x | ∀ l, ScaledSup.toFun x l ∈ 𝔫}
      add_mem' := fun hx hy l ↦ Submodule.add_mem _ (hx l) (hy l)
      zero_mem' := fun _ ↦ Submodule.zero_mem _
      smul_mem' := fun t _ hx l ↦ Submodule.smul_mem _ t (hx l) }
  let 𝒮' : Submodule ℂ ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :=
    { carrier := {X | ∀ j i, X j i ∈ 𝔫}
      add_mem' := fun hx hy j i ↦ Submodule.add_mem _ (hx j i) (hy j i)
      zero_mem' := fun _ _ ↦ Submodule.zero_mem _
      smul_mem' := fun t _ hx j i ↦ Submodule.smul_mem _ t (hx j i) }
  have hright : ∀ w, fderiv ℂ Φ 0 (Hl w) = w := fun w ↦
    (hΦa (Hl w)).trans (funext fun j ↦ funext fun i ↦ hHa w j i)
  have hsub₆ : ball (0 : ScaledSup S) ρ ⊆ ball 0 ρ₆ :=
    ball_subset_ball (by rw [hρd]; exact min_le_left _ _)
  have hsub₉ : ball (0 : ScaledSup S) ρ ⊆ ball 0 ρ₉ :=
    ball_subset_ball (by rw [hρd]; exact min_le_right _ _)
  obtain ⟨s, hs⟩ : ∃ s : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A), ∀ X, s X = star X :=
    ⟨(starL' ℝ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) ≃L[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)).toContinuousLinearMap, fun _ ↦ rfl⟩
  have hHσ (w) : Hl (s w) = σ (Hl w) := by
    rw [hs, hσ, ← hHs w]
    rfl
  -- the chart of the real `𝔤`-valued fields
  obtain ⟨hDan, -, hD𝒮, hχ1, hχ2⟩ := linearizingMap_real_chart_of_fderiv Hl hρ
    (hΦan.mono hsub₆) (fun z hz ↦ hΦb z (hsub₆ hz)) hΦ0 hright hHn (hr₀b.trans hb₁.le) σ s hσn
    (fun X ↦ by rw [hs, norm_star]) (fun z hz ↦ by rw [hσ, hs]; exact hΦs z (hsub₆ hz)) hHσ
    (𝒮 := 𝒮) (𝒮' := 𝒮') 𝒮'.isClosed_of_finiteDimensional (fun v hv ↦ (hm v hv).2.1)
    (fun v hv hvρ ↦ (hm v hv).1 (hsub₉ hvρ)) (fun X hX ↦ hHS X hX)
  obtain ⟨D, hD⟩ : ∃ D : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
      D = linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) Hl := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ScaledSup S → ScaledSup S, χ = fun x ↦ x - Hl (D x) := ⟨_, rfl⟩
  replace hDan : AnalyticOnNhd ℂ D (ball 0 r₀) := by
    rw [hD]
    exact hDan
  replace hD𝒮 : ∀ X ∈ ball (0 : ScaledSup S) r₀, X ∈ 𝒮 → D X ∈ 𝒮' := by
    rw [hD]
    exact hD𝒮
  replace hχ1 : ∀ X ∈ ball (0 : ScaledSup S) r₀, X ∈ 𝒮 → σ X = X →
      χ X ∈ 𝒮 ∧ σ (χ X) = χ X ∧ Φ (χ X) = fderiv ℂ Φ 0 X ∧ ‖χ X‖ ≤ 2 * ‖X‖ := by
    rw [hχ, hD]
    exact hχ1
  replace hχ2 : ∀ Z ∈ ball (0 : ScaledSup S) r₀, Z ∈ 𝒮 → σ Z = Z →
      ∃ X ∈ 𝒮, σ X = X ∧ fderiv ℂ Φ 0 X = Φ Z ∧ ‖X‖ ≤ 2 * ‖Z‖ ∧ χ X = Z := by
    rw [hχ, hD]
    exact hχ2
  -- the field in the chart
  obtain ⟨Y, hY⟩ : ∃ Y : ScaledSup S, Y = ScaledSup.ofFun S fun l ↦ (y l : A) := ⟨_, rfl⟩
  rw [← hY] at hyr
  have hYt : ScaledSup.toFun Y = fun l ↦ (y l : A) := by rw [hY, ScaledSup.toFun_ofFun]
  have hYr : ‖Y‖ < r₀ / 2 := hyr.trans_le (min_le_left _ _)
  have hY1 : ‖Y‖ ≤ 1 := hyr.le.trans (min_le_right _ _)
  have hY𝒮 : Y ∈ 𝒮 := fun l ↦ by
    rw [hYt]
    exact h𝔤𝔫 _ (hy𝔤 l)
  have hYσ : σ Y = Y := by
    rw [hσ, hYt, hY]
    exact congrArg _ (funext fun l ↦ selfAdjoint.mem_iff.1 (y l).2)
  obtain ⟨x, hx𝒮, hxσ, hxF, hxn, hxY⟩ := hχ2 Y (mem_ball_zero_iff.2 (by linarith)) hY𝒮 hYσ
  have hxr : ‖x‖ < r₀ := by linarith
  have hxb : x ∈ ball (0 : ScaledSup S) r₀ := mem_ball_zero_iff.2 hxr
  obtain ⟨T, hT⟩ : ∃ T : A →L[ℂ] ℂ, T = PositiveContinuousLinearMap.ofClass τ := ⟨_, rfl⟩
  have hTs : ∀ u, T (star u) = star (T u) := by
    rw [hT]
    exact map_star_of_forall_mul_star_nonneg _ fun z ↦ map_nonneg τ (mul_star_self_nonneg z)
  obtain ⟨f, hf⟩ : ∃ f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ, f =
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) fun l ↦ (y l : A) :=
    ⟨_, rfl⟩
  -- the values of the logarithmic averages at a real field
  have hcoord (v : FineField ι A L N K) (Z : ScaledSup S)
      (hZ : ScaledSup.toFun Z = fun l ↦ (v l : A)) (hZn : ‖Z‖ ≤ τ₈) (i : Fin (K + 1))
      (c : retainedBonds L N K Ω i) : Φ Z i c = (data v i c : A) := by
    have h := (H8 hN.2.2.1 hϱ8 hΩ W v τ₈ hτ₈.le le_rfl
      (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hα8 (sq_nonneg _))) (fun l ↦ ?_) i c).2.1
    · change towerNewCoordC contourFamily W i (ScaledSup.toFun Z) c.1 = _
      rw [hZ]
      exact h
    · refine (mul_le_mul_of_nonneg_right (hSw l) (norm_nonneg _)).trans ?_
      have h1 := ScaledSup.weight_mul_norm_le Z l
      rw [hZ] at h1
      exact h1.trans hZn
  -- criticality along the lines of the chart in the kernel of the averages
  have hker (d : ScaledSup S) (hd𝒮 : d ∈ 𝒮) (hdσ : σ d = d) (hd0 : fderiv ℂ Φ 0 d = 0) :
      f (ScaledSup.toFun (d - Hl (fderiv ℂ D x d))) = 0 := by
    have hχd : HasFDerivAt χ (ContinuousLinearMap.id ℂ (ScaledSup S) -
        Hl.comp (fderiv ℂ D x)) x := by
      rw [hχ]
      exact (hasFDerivAt_id x).sub (Hl.hasFDerivAt.comp x (hDan x hxb).differentiableAt.hasFDerivAt)
    have hχt : HasFDerivAt (fun X ↦ ScaledSup.toFun (χ X))
        ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
            (ContinuousLinearMap.id ℂ (ScaledSup S) - Hl.comp (fderiv ℂ D x))) x :=
      (ScaledSup.equiv S : ScaledSup S →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).hasFDerivAt.comp x hχd
    have hχx : ScaledSup.toFun (χ x) = fun l ↦ (y l : A) := by
      rw [← hYt, ← hxY]
    have hcrit' : IsCriticalConfiguration id (fun v : FineField ι A L N K ↦
        plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L T.restrictScalars ℝ) univ
          (twistField W v)) data {z | ∀ l, (z l : A) ∈ 𝔤} (data y) y := by
      rw [hT]
      exact hcrit
    have h := hcrit'.fderiv_wilsonActionC_comp_eq_zero (Pi.single · 1) W T hTs
      (fun X ↦ ScaledSup.toFun (χ X)) hχt.differentiableAt hχx d ?_
    · have h0 : HasFDerivAt (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) f
          (ScaledSup.toFun (χ x)) := by
        rw [hχx, hf]
        exact (analyticAt_wilsonActionC (Pi.single · 1) T W _).differentiableAt.hasFDerivAt
      have h1 : HasFDerivAt (fun X ↦ weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W
          (ScaledSup.toFun (χ X))) (f.comp ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
            (ContinuousLinearMap.id ℂ (ScaledSup S) - Hl.comp (fderiv ℂ D x)))) x :=
        h0.comp x hχt
      rw [h1.fderiv] at h
      exact h
    · have hline : Tendsto (fun t : ℝ ↦ x + (t : ℂ) • d) (𝓝 0) (𝓝 x) := by
        have h2 : Continuous fun t : ℝ ↦ x + (t : ℂ) • d := by fun_prop
        exact h2.tendsto' 0 x (by simp)
      filter_upwards [hline.eventually (isOpen_ball.mem_nhds hxb)] with t ht
      have ht𝒮 : x + (t : ℂ) • d ∈ 𝒮 := 𝒮.add_mem hx𝒮 (𝒮.smul_mem _ hd𝒮)
      have htσ : σ (x + (t : ℂ) • d) = x + (t : ℂ) • d := by
        rw [map_add, hxσ, hσc, Complex.conj_ofReal, hdσ]
      obtain ⟨k1, k2, k3, k4⟩ := hχ1 _ ht ht𝒮 htσ
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = χ (x + (t : ℂ) • d) := ⟨_, rfl⟩
      rw [← hZ] at k1 k2 k3 k4
      have hZs (l) : star (ScaledSup.toFun Z l) = ScaledSup.toFun Z l := by
        have h2 := congrArg (fun a ↦ ScaledSup.toFun a l) k2
        rw [hσ] at h2
        exact h2
      have hZ𝔤 (l) : ScaledSup.toFun Z l ∈ 𝔤 :=
        Submodule.mem_of_mem_span_complex_of_star_eq b h𝔤 τ htr hb (h𝔫 ▸ k1 l) (hZs l)
      refine ⟨fun l ↦ ⟨ScaledSup.toFun Z l, selfAdjoint.mem_iff.2 (hZs l)⟩, hZ𝔤,
        funext fun i ↦ funext fun c ↦ Subtype.ext ?_, ?_⟩
      · rw [← hcoord _ Z rfl (k4.trans (by linarith [mem_ball_zero_iff.1 ht])),
          ← hcoord y Y hYt (by linarith), k3, map_add, map_smul, hd0, smul_zero, add_zero, hxF]
      · rw [← hZ]
  -- the derivative of `D` keeps the `𝔫`-valued fields
  have hD𝔫 (v : ScaledSup S) (hv : v ∈ 𝒮) : fderiv ℂ D x v ∈ 𝒮' := by
    have hcl' : IsClosed (𝒮' : Set ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)) :=
      𝒮'.isClosed_of_finiteDimensional
    have hz : ∀ X, 𝒮'.mkQL X = 0 ↔ X ∈ 𝒮' := fun X ↦ by
      simp [Submodule.mkQL_apply, Submodule.Quotient.mk_eq_zero]
    have h1 : HasDerivAt (fun t : ℂ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have h2 : HasFDerivAt D (fderiv ℂ D x) (x + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]
      exact (hDan x hxb).differentiableAt.hasFDerivAt
    have h3 := 𝒮'.mkQL.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (h2.comp_hasDerivAt (0 : ℂ) h1)
    have hline : Tendsto (fun t : ℂ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
      have h4 : Continuous fun t : ℂ ↦ x + t • v := by fun_prop
      exact h4.tendsto' 0 x (by simp)
    have h5 : (fun t : ℂ ↦ 𝒮'.mkQL (D (x + t • v))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hline.eventually (isOpen_ball.mem_nhds hxb)] with t ht
      exact (hz _).2 (hD𝒮 _ ht (𝒮.add_mem hx𝒮 (𝒮.smul_mem _ hv)))
    exact (hz _).1 (h3.unique ((hasDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq h5))
  -- the averages commute with the adjoint
  have hQs (v : ScaledSup S) : fderiv ℂ Φ 0 (σ v) = star (fderiv ℂ Φ 0 v) := by
    have h := fderiv_apply_semiconj (𝕜 := ℂ) (σ := σ) (τ := s) hσc
      (fun c X ↦ by rw [hs, hs, star_smul]; rfl) hσi (fun X ↦ by rw [hs, hs, star_star])
      (f₁ := Φ) (f₂ := Φ) (x := 0)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₆)) fun Z hZ ↦ by
        rw [hσ, hs]
        exact hΦs Z hZ) v
    rwa [map_zero, hs] at h
  have hQσ (v : ScaledSup S) (hv : σ v = v) : star (fderiv ℂ Φ 0 v) = fderiv ℂ Φ 0 v := by
    rw [← hQs, hv]
  -- the functional on the lifts of single rows
  have hfl (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A) (hw : w ∈ 𝔫) :
      ‖f (ScaledSup.toFun (Hl fun j i ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, i⟩))‖ ≤
          C₀ * (α + ‖Y‖) * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖ := by
    rw [hf, hT]
    exact hHf (fun l ↦ (y l : A)) ‖Y‖ hY1 (by rw [hY]) p w hw
  -- the functional at one link
  have hbound (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (hu𝔤 : u ∈ 𝔤) :
      ‖f (Pi.single l u)‖ ≤
      C₅ * ‖π‖ * (C₀ * (α + ‖Y‖)) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    have h5 := H5 N K Mc hN.1.2.2 ϱ Ω hΩ hϱ5 W α hα hα5 hWp S hSw Hl hHa hHn hHk x
      (hxr.trans_le (hr₀45.trans (min_le_right _ _))) 𝔫 π hπmem hπfix hHS (fun v hv ↦ (hm v hv).2.1)
      (fun v hv ↦ by rw [← hD]; exact hD𝔫 v hv) f (M := C₀ * (α + ‖Y‖)) (by positivity)
      hfl l u (h𝔤𝔫 u hu𝔤)
    refine h5 ?_
    intro v z
    have hvσ : σ v = v := by
      rw [hσ, ScaledSup.toFun_ofFun]
      refine congrArg _ (funext fun l' ↦ ?_)
      rw [Pi.star_apply]
      by_cases h : l' = l
      · rw [h, Pi.single_eq_same]
        exact h𝔤 hu𝔤
      · rw [Pi.single_eq_of_ne h, star_zero]
    have hv𝒮 : v ∈ 𝒮 := fun l' ↦ by
      rw [ScaledSup.toFun_ofFun]
      by_cases h : l' = l
      · rw [h, Pi.single_eq_same]
        exact h𝔤𝔫 u hu𝔤
      · rw [Pi.single_eq_of_ne h]
        exact 𝔫.zero_mem
    have hz𝒮 : z ∈ 𝒮 := 𝒮.sub_mem hv𝒮 (hHS _ (hm v hv𝒮).2.1)
    have hzσ : σ z = z := by
      change σ (v - Hl (fderiv ℂ Φ 0 v)) = v - Hl (fderiv ℂ Φ 0 v)
      rw [map_sub, hvσ, ← hHσ, hs, hQσ v hvσ]
    have hz0 : fderiv ℂ Φ 0 z = 0 := by
      change fderiv ℂ Φ 0 (v - Hl (fderiv ℂ Φ 0 v)) = 0
      rw [map_sub, hright, sub_self]
    have h := hker z hz𝒮 hzσ hz0
    rw [hD] at h
    exact h
  rw [← hT, ← hf, ← hY, ← h𝔫]
  have hαY : 0 ≤ α + ‖Y‖ := add_nonneg hα (norm_nonneg _)
  have h3 (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (hℓ _).le 3)
  refine ⟨fun l u hu ↦ (hbound l u hu).trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (h3 l)) (norm_nonneg _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hαY
  -- the functional of the second order
  obtain ⟨Λ, hΛb, hfH⟩ := exists_clm_family_apply_toFun_eq_sum S Hl hπmem hπfix f
    (mul_nonneg hC₀ hαY) hfl
  refine ⟨f.comp ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
    (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp (Hl.comp ((fderiv ℂ D x).comp
      ((ScaledSup.equiv S).symm :
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ScaledSup S)))),
    fun l u hu ↦ ?_, fun d hd hd0 ↦ ?_⟩
  · have hu𝒮 : ScaledSup.ofFun S (Pi.single l u) ∈ 𝒮 := fun l' ↦ by
      rw [ScaledSup.toFun_ofFun]
      by_cases h : l' = l
      · rw [h, Pi.single_eq_same]
        exact hu
      · rw [Pi.single_eq_of_ne h]
        exact 𝔫.zero_mem
    have h4 := H4 N K Mc hN.1.2.1 ϱ Ω hΩ hϱ4 W α hα hα4 hWp S hSw Hl hHa hHn hHk x
      (hxr.trans_le (hr₀45.trans (min_le_left _ _))) Λ (by positivity) hΛb l u
    rw [← hD, ← hfH _ (hD𝔫 _ hu𝒮)] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (h3 l))
      (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hxn (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg hαY (norm_nonneg Y)))
    ring
  -- a complex variation is a combination of two real ones
  obtain ⟨Z, hZ⟩ : ∃ Z : ScaledSup S, Z = ScaledSup.ofFun S d := ⟨_, rfl⟩
  have hZd : ScaledSup.toFun Z = d := by rw [hZ, ScaledSup.toFun_ofFun]
  have hZ𝒮 : Z ∈ 𝒮 := fun l ↦ by
    rw [hZd]
    exact hd l
  have hZ0 : fderiv ℂ Φ 0 Z = 0 := (hΦa Z).trans (funext fun j ↦ funext fun i ↦ by
    rw [hZd]
    exact hd0 j i)
  have hσ𝒮 : σ Z ∈ 𝒮 := fun l ↦ by
    rw [hσ, ScaledSup.toFun_ofFun]
    have h := hZ𝒮 l
    rw [h𝔫] at h ⊢
    exact Submodule.star_mem_span_complex_of_le_selfAdjoint h𝔤 h
  have hσ0 : fderiv ℂ Φ 0 (σ Z) = 0 := by
    rw [hQs Z, hZ0, star_zero]
  have hreal (c : ScaledSup S) (hc : c ∈ 𝒮) (hcσ : σ c = c) (hc0 : fderiv ℂ Φ 0 c = 0) :
      f (ScaledSup.toFun c) = f (ScaledSup.toFun (Hl (fderiv ℂ D x c))) := by
    have h := hker c hc hcσ hc0
    rwa [ScaledSup.toFun_sub, map_sub, sub_eq_zero] at h
  have h1 := hreal (Z + σ Z) (𝒮.add_mem hZ𝒮 hσ𝒮) (by rw [map_add, hσi, add_comm])
    (by rw [map_add, hZ0, hσ0, add_zero])
  have h2 := hreal (Complex.I • (Z - σ Z)) (𝒮.smul_mem _ (𝒮.sub_mem hZ𝒮 hσ𝒮))
    (by rw [hσc, map_sub, hσi, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
    (by rw [map_smul, map_sub, hZ0, hσ0, sub_zero, smul_zero])
  have h : f (ScaledSup.toFun Z) = f (ScaledSup.toFun (Hl (fderiv ℂ D x Z))) := by
    simp only [map_add, map_sub, map_smul, ScaledSup.toFun_add, ScaledSup.toFun_sub,
      ScaledSup.toFun_smul, smul_eq_mul] at h1 h2
    linear_combination (h1 + mul_left_cancel₀ Complex.I_ne_zero h2) / 2
  rw [hZd] at h
  rw [h, hZ]
  rfl

include htr in
/-- **The second-order bound at a critical field of a fibre, on a colour subspace, every `L ≥ 2`**
(T. Bałaban, CMP 102 (1985), 277, (123)–(140), pp. 296–299): `𝔤` is a real subspace of the
self-adjoint elements invariant under the conjugations. There are `r > 0`, `C ≥ 0`, `α_* > 0`,
`ϱ_*`, `ν_*`, all bound before the volume, the depth, the domain sequence and the background, with
the following property at every background `W` of the class of (14), p. 280, `α ≤ α_*`. Let `y` be a
`𝔤`-valued field of norm (43) `‖y‖ < r` which is critical for the action of `exp(i y) W` among the
`𝔤`-valued fields with the logarithmic averages of `y`. Then
`‖(D⋆ D y)(l)‖ ≤ C (α + ‖y‖) ℓ(l)⁻³` at every link, `ℓ(l)` the scale of the layer of the link.

AGAINST THE PRINT: the averages have any value and `y` is in no gauge; criticality is that of (127),
on the whole fibre, which the print derives from the Landau gauge by gauge transformations, (123) to
(126), and which is a premise here. The action and the class of `W` are on the whole torus also when
`Ω₀` is smaller; in the print the action (5) is on `Ω₀`. The operator `Δ_a⁻¹` of (128)–(133) is not
used. Only `D⋆ D` is estimated, not the covariant Laplacian of (136). -/
theorem exists_norm_curlAdjointCurl_le_of_isCriticalConfiguration_subrepresentation [Nontrivial A]
    [Nonempty ι] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r C αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 ≤ C ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let act := fun y : FineField ι A L N K ↦
      plaquetteAction (Pi.single · 1) τᵣ univ (twistField W y)
    let data := fun (y : FineField ι A L N K) (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦
      towerNewCoord contourFamily W i y c.1
    ∀ y : FineField ι A L N K, (∀ l, (y l : A) ∈ 𝔤) →
      ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ < r →
      IsCriticalConfiguration id act data {z | ∀ l, (z l : A) ∈ 𝔤} (data y) y →
      ∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (y l : A)) l‖ ≤
        C * (α + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖) *
          levelSpacing L (linkLayer (Pi.single · 1) K Ω l) ^ 3 := by
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨κ, _, _, b, hb⟩ := Submodule.exists_basis_of_trace_mul_self_pos (𝔤 := 𝔤) (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) fun x hx h ↦
      hτ0 ⟨x, h𝔤 hx⟩ fun hh ↦ h (congrArg Subtype.val hh)
  obtain ⟨r, C₁, αs, ϱs, νs, hr, hC₁, hαs, H1⟩ :=
    exists_fderiv_action_of_isCriticalConfiguration_subrepresentation (ι := ι) τ htr h𝔤 hτ0 hL
  obtain ⟨C₄, hC₄, H4⟩ := exists_norm_fderiv_weightedWilsonActionC_single_sub_curlAdjointCurl_le
    (ι := ι) (L := L) τ htr
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = C₁ + C₄ := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨min r 1, (∑ i, ‖(b i : A)‖ ^ 2) * C₂ * (L : ℝ) ^ 3, min αs 1, max ϱs (4 * L), νs,
    lt_min hr one_pos, by positivity, lt_min hαs one_pos,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hα1 hW ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  simp only [le_min_iff] at hα1
  obtain ⟨hϱ1, hϱL⟩ := hϱ
  obtain ⟨hαs, hαone⟩ := hα1
  intro S act data y hy𝔤 hyr hcrit l
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 < layerScale L K Ω x :=
    layerScale_pos (NeZero.pos L) x
  have hu : ∀ u : unitary A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A),
      (u : A) * n * star (u : A) ∈ Submodule.span ℂ (𝔤 : Set A) := fun u n hn ↦
    Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hn
  have hbound := (H1 N K Mc hN ϱ Ω hΩ hϱ1 W α hα hαs hW y hy𝔤 (hyr.trans_le (min_le_left _ _))
    hcrit).1 l
  obtain ⟨Y, hY⟩ : ∃ Y : ScaledSup S, Y = ScaledSup.ofFun S fun l ↦ (y l : A) := ⟨_, rfl⟩
  rw [← hY] at hyr ⊢
  have hY1 : ‖Y‖ ≤ 1 := hyr.le.trans (min_le_right _ _)
  obtain ⟨T, hT⟩ : ∃ T : A →L[ℂ] ℂ, T = PositiveContinuousLinearMap.ofClass τ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ, f =
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) fun l ↦ (y l : A) :=
    ⟨_, rfl⟩
  simp only [← hT, ← hf] at hbound
  -- the curl-curl from its trace coordinates
  obtain ⟨Z, hZ⟩ : ∃ Z : A, Z = curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (y l : A)) l :=
    ⟨_, rfl⟩
  have hZ𝔫 : Z ∈ Submodule.span ℂ (𝔤 : Set A) := by
    rw [hZ]
    exact curlAdjointCurl_mem_of_unitary_conj_mem _ W hu
      (fun l ↦ Submodule.subset_span (hy𝔤 l)) l
  have hαY : 0 ≤ α + ‖Y‖ := add_nonneg hα (norm_nonneg _)
  have h3 : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (hℓ _).le 3)
  have htr' (i : κ) : ‖τ ((b i : A) * Z)‖ ≤
      C₂ * (α + ‖Y‖) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖(b i : A)‖ := by
    have h1 := (H4 hΩ hϱL W hα hαone hW
      (w := fun l ↦ (L : ℝ) ^ linkLayer
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun d ↦ ((L : ℝ) ^ linkLayer
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω d.1) ^ 2)
      (fun _ ↦ sq_nonneg _) hSw
      (fun k ↦ pow_le_pow_left₀ (hℓ _).le (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2)
      (fun l ↦ (y l : A)) hY1 (by rw [hY]) l (b i : A)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (show ‖Y‖ ^ 2 ≤ ‖Y‖ from (sq ‖Y‖).trans_le (mul_le_of_le_one_left (norm_nonneg _) hY1)))
            hC₄) h3) (norm_nonneg _))
    rw [← hT, ← hf, ← hZ] at h1
    have h2 := hbound (b i : A) (b i).2
    rw [← hY] at h2
    have h4 := norm_sub_le (f (Pi.single l (b i : A)))
      (f (Pi.single l (b i : A)) - τ ((b i : A) * Z))
    rw [sub_sub_cancel] at h4
    refine h4.trans ((add_le_add h2 h1).trans_eq ?_)
    rw [hC₂]
    ring
  have hsum : ‖Z‖ ≤ (∑ i, ‖(b i : A)‖ ^ 2) * C₂ * (α + ‖Y‖) *
      (layerScale L K Ω l.site ^ 3)⁻¹ := by
    rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
      (fun i j ↦ htr (b i) (b j)) hb hZ𝔫]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul, sum_mul, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (htr' i) (norm_nonneg _)).trans_eq ?_
    ring
  -- the scale of the link
  have hlink : (layerScale L K Ω l.site ^ 3)⁻¹ ≤
      (L : ℝ) ^ 3 * levelSpacing L (linkLayer (Pi.single · 1) K Ω l) ^ 3 := by
    have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 NeZero.one_le
    have h1 : (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l ≤ L * layerScale L K Ω l.site := by
      have h2 := layerScale_le_mul_of_torusDist_le_two NeZero.one_le
        hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱL
        (x := l.site + Pi.single l.dir 1) (y := l.site)
        ((torusDist_comm _ _).trans_le ((torusDist_add_single_le _ _).trans one_le_two))
      rcases le_total (layer K Ω l.site) (layer K Ω (l.site + Pi.single l.dir 1)) with h | h
      · rw [linkLayer, max_eq_right h]
        exact h2
      · rw [linkLayer, max_eq_left h]
        exact le_mul_of_one_le_left (hℓ _).le hL1
    have h4 : 0 < (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l := by positivity
    have h5 := inv_le_mul_inv_of_le_mul h4 (hℓ l.site) h1
    rw [levelSpacing, ← mul_pow, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hℓ _).le) h5 3
  rw [← hZ]
  refine hsum.trans ((mul_le_mul_of_nonneg_left hlink (by positivity)).trans_eq ?_)
  ring

include htr in
/-- **A small critical field of a fibre gives a regular configuration, on a colour subspace, every
`L ≥ 2`** (T. Bałaban, CMP 102 (1985), 277, p. 299, before Proposition 7): under the hypotheses of
`exists_norm_curlAdjointCurl_le_of_isCriticalConfiguration_subrepresentation`, `exp(i y) W` is in
the class (2), p. 278, with the threshold `C (α + ‖y‖)`, `C` bound before the volume, the depth, the
domain sequence and the background. The remarks AGAINST THE PRINT are the same. -/
theorem exists_twistField_mem_domainRegularSet_of_isCriticalConfiguration_subrepresentation
    [Nontrivial A] [Nonempty ι] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r C αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 ≤ C ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let act := fun y : FineField ι A L N K ↦
      plaquetteAction (Pi.single · 1) τᵣ univ (twistField W y)
    let data := fun (y : FineField ι A L N K) (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦
      towerNewCoord contourFamily W i y c.1
    ∀ y : FineField ι A L N K, (∀ l, (y l : A) ∈ 𝔤) →
      ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ < r →
      IsCriticalConfiguration id act data {z | ∀ l, (z l : A) ∈ 𝔤} (data y) y →
      twistField W y ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ C * (α + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖))
        (fun _ ↦ C * (α + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖)) Ω K Set.univ := by
  obtain ⟨r, C, αs, ϱs, νs, hr, hC, hαs, H⟩ :=
    exists_norm_curlAdjointCurl_le_of_isCriticalConfiguration_subrepresentation (ι := ι) τ htr h𝔤
      hτ0 hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 3 + 18 * (L : ℝ) ^ 2 + C + 96 * Fintype.card ι * (L : ℝ) ^ 3 :=
    ⟨_, rfl⟩
  have e1 : 0 ≤ 18 * (L : ℝ) ^ 2 := by positivity
  have e3 : 0 ≤ 96 * Fintype.card ι * (L : ℝ) ^ 3 := by positivity
  refine ⟨min r (1 / (4 * L)), E, min αs 1, max ϱs (4 * L), νs, lt_min hr (by positivity),
    by rw [hE]; positivity, lt_min hαs one_pos,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs' hW ↦ ?_⟩
  obtain ⟨hα1, hα2⟩ := le_min_iff.1 hαs'
  obtain ⟨hϱ1, hϱ2⟩ := max_le_iff.1 hϱ
  intro S act data y hy hyr hc
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  have h := H N K Mc hN ϱ Ω hΩ hϱ1 W α hα hα1 hW y hy (hyr.trans_le (min_le_left _ _)) hc
  have h1 := LargeField.twistField_mem_domainRegularSet_of_curlAdjointCurl hΩ hϱ2 hα hα2 hW
    (w := fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
    (fun _ ↦ pow_pos hL0 _)
    (v := fun d ↦ ((L : ℝ) ^ linkLayer
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    (fun l ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l)
    (fun k ↦ pow_le_pow_left₀ (layerScale_pos (NeZero.pos L) _).le
      (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2) y (t := t) ht.ge (by
        have h2 := hyr.trans_le (min_le_right _ _)
        rw [← ht, lt_div_iff₀ (by positivity)] at h2
        linarith) h
  rw [← ht] at h1 ⊢
  refine domainRegularSet_mono (fun _ ↦ ?_) (fun _ ↦ ?_) _ h1
  · rw [hE]
    nlinarith [mul_nonneg e1 hα, mul_nonneg hC hα, mul_nonneg hC ht0, mul_nonneg e3 hα,
      mul_nonneg e3 ht0]
  · rw [hE]
    nlinarith [mul_nonneg e1 hα, mul_nonneg e1 ht0, mul_nonneg e3 hα, mul_nonneg hC hα]

end Multiscale

end LatticeGauge
