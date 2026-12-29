/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOperatorSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.GradientField
public import GibbsMeasure.Model.LatticeGauge.LargeField.FirstVariationJetBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauIdentitySubspace

/-!
# The a priori bound of the Landau gauge on a colour subspace

The linear estimate of T. Bałaban, CMP 99 (1985), 75, Proposition 3, (1.59), for the value and the
gradient, at a real subspace `𝔤` of the self-adjoint elements invariant under the conjugations by
all unitaries and for every `L ≥ 2`: a `𝔤`-valued field in
the Landau gauge of a background of the class is bounded in the norm (43) of CMP 102 (1985), 277,
by its averages and by `D⋆ D` of it.

* `exists_norm_le_of_landau_of_curlAdjointCurl_subrepresentation`.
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
/-- **The a priori bound of the Landau gauge on a colour subspace, every `L ≥ 2`** (T. Bałaban,
CMP 99 (1985), 75, Proposition 3, (1.59), for the value and the gradient only, in the norms (43)
and (115) of CMP 102 (1985), 277; `𝔤` is invariant under the conjugations by all unitaries). There
are `B₀ ≥ 0` and thresholds, chosen before the volume, the depth, the domain sequence and the
background, such that at a background `W` of the class (14) of CMP 102 of threshold `α ≤ α_*`, on a
domain sequence whose first domain is the torus, every `𝔤`-valued field `Y` in the Landau gauge
`R Dᴴ c(Y) = 0` with averages at most `B` on the retained bonds and `‖(D⋆ D Y)(l)‖ ≤ E ℓ(l)⁻³` has
`‖Y‖ ≤ B₀ (B + E)`.

With `H` the lift of the constrained minimiser and `X` the averages of `Y`, `Y - H X` is a
constrained field, equal to `𝔊₀` of the source `𝒜″(0) Y`, which is `D⋆ D Y` up to `O(α) ‖Y‖ ℓ⁻³`. -/
theorem exists_norm_le_of_landau_of_curlAdjointCurl_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    ∀ (Y : FineField ι A L N K) (B E : ℝ), (∀ l, (Y l : A) ∈ 𝔤) →
      (R * Dᴴ) *ᵥ (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        τ ((b p.2 : A) * Y ⟨p.1.1, p.1.2⟩)) = 0 →
      0 ≤ B → (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
        ‖(towerBlockSumAverage contourFamily W i Y l.1 : A)‖ ≤ B) →
      0 ≤ E → (∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (Y l : A)) l‖ ≤
        E * (layerScale L K Ω l.site ^ 3)⁻¹) →
      ‖ScaledSup.ofFun S fun l ↦ (Y l : A)‖ ≤ B₀ * (B + E) := by
  obtain ⟨_, η₁, α₁, ϱ₁, ν₁, -, hη₁, hα₁, H1⟩ :=
    exists_minimizer_lift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨C₀, α₂, ϱ₂, ν₂, hC₀, hα₂, -, H2⟩ :=
    exists_constrainedGreen_lift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨ε₃, ϱ₃, ν₃, hε₃, H3⟩ :=
    exists_pullbackGauge_constrained_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨α₄, hα₄, ν₄, ϱ₄, H4⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₅, hα₅, ν₅, ϱ₅, H5⟩ :=
    exists_fderiv_structureNewCoordC_eq_sum_of_mulVec_eq_subrepresentation (ι := ι) b τ htr hb h𝔤
      hτ0 hL
  obtain ⟨α₆, hα₆, ν₆, ϱ₆, H6⟩ :=
    exists_mulVec_eq_zero_iff_fderiv_structureNewCoordC_eq_zero_subrepresentation (ι := ι) b τ htr
      hb h𝔤 hτ0 hL
  obtain ⟨α₇, hα₇, _, -, _, -, ν₇, H7⟩ :=
    exists_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  obtain ⟨tn, htn⟩ : ∃ tn : ℝ, tn = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ :=
    ⟨_, rfl⟩
  have htn0 : 0 ≤ tn := htn ▸ norm_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have h : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 14 * (Fintype.card ι - 1) * (L : ℝ) ^ 3 *
      (τ (star (1 : A) * 1)).re := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    have h := τ.re_map_star_mul_self_nonneg 1
    rw [hC₁]
    positivity
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ∑ i, ‖(b i : A)‖ ^ 2 := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨2 * (η₁ + C₀ * β * tn), min (min (min α₁ α₂) (min ε₃ α₄)) (min (min α₅ α₆)
      (min α₇ (1 / (2 * (C₀ * β * C₁) + 1)))),
    max (max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄)) (max (max ϱ₅ ϱ₆)
      (max (2 * (Fintype.card ι + 1) * L) (4 * L))),
    max (max (max ν₁ ν₂) (max ν₃ ν₄)) (max (max ν₅ ν₆) ν₇), by positivity,
    lt_min (lt_min (lt_min hα₁ hα₂) (lt_min hε₃ hα₄)) (lt_min (lt_min hα₅ hα₆)
      (lt_min hα₇ (by positivity))),
    fun N K Mc _ hN ϱ Ω hΩ hΩ0 hϱ W α hα hαs hW ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨⟨hα1, hα2⟩, hα3, hα4⟩, ⟨hα5, hα6⟩, hα7, hαβ⟩ := hαs
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  obtain ⟨Hl, hHf, hHn, -, hHq, hHR, hHo, -⟩ :=
    H1 N K Mc hN.1.1.1 ϱ Ω hΩ hϱ.1.1.1 W α hα hα1 hW _ rfl
  obtain ⟨𝔊₀, hcon, hinv, hnd, hn₀⟩ := H2 N K Mc hN.1.1.2 ϱ Ω hΩ hϱ.1.1.2 W α hα hα2 hW _ rfl
  obtain ⟨hQr, hsymm, hRr, -⟩ := H3 N K Ω hΩ.isMultiscaleGeometry hN.1.2.1 ϱ hϱ.1.2.1
    hΩ.separated_of_one_le W
      (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hα3 (sq_nonneg _))) _ rfl
  intro Q' D R S Y B E hY hdiv hB hYB hE hYE
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  obtain ⟨x, hx⟩ : ∃ x : ScaledSup S, x = ScaledSup.ofFun S fun l ↦ (Y l : A) := ⟨_, rfl⟩
  have hxf : ScaledSup.toFun x = fun l ↦ (Y l : A) := by rw [hx, ScaledSup.toFun_ofFun]
  have hYs (l) : (Y l : A) ∈ Submodule.span ℂ (𝔤 : Set A) := Submodule.subset_span (hY l)
  -- the coordinates and the two forms
  let cl : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →ₗ[ℂ]
      (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :=
    { toFun := fun Z p ↦ τ ((b p.2 : A) * Z ⟨p.1.1, p.1.2⟩)
      map_add' := fun x y ↦ funext fun p ↦ by simp only [Pi.add_apply, mul_add, map_add]
      map_smul' := fun t x ↦ funext fun p ↦ by
        simp only [Pi.smul_apply, mul_smul_comm, map_smul, RingHom.id_apply] }
  obtain ⟨Δπ, hΔd⟩ : ∃ Δπ, Δπ = (1 - D * multiscaleLandauGauge univ L K Ω
      (fun l ↦ ρ𝔤 (W l)) Q' a)ᴴ * torusHessianMatrixOfFamily
        (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W * (1 - D * multiscaleLandauGauge univ L K Ω
          (fun l ↦ ρ𝔤 (W l)) Q' a) := ⟨_, rfl⟩
  have hΔs : Δπᵀ = Δπ := by
    rw [hΔd]
    exact hsymm
  obtain ⟨P, hP⟩ := exists_clm_bilinear_eq_dotProduct_mulVec cl Δπ
  have hPs (Z Z') : P Z Z' = P Z' Z := by
    rw [hP, hP, dotProduct_mulVec, ← mulVec_transpose, hΔs, dotProduct_comm]
  obtain ⟨F, hF⟩ : ∃ F, F = fderiv ℂ (fderiv ℂ (weightedWilsonActionC
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 := ⟨_, rfl⟩
  have hFs (Z Z') : F Z Z' = F Z' Z := by
    rw [hF]
    exact ((analyticAt_weightedWilsonActionC (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W 0).contDiffAt
        (n := ⊤)).isSymmSndFDerivAt_of_omega.eq Z Z'
  -- the forms agree on the fields in the Landau gauge
  have hself (Z) (hZ : ∀ l, Z l ∈ 𝔤) (hZd : (R * Dᴴ) *ᵥ cl Z = 0) : F Z Z = P Z Z := by
    rw [hP, hΔd, hF]
    exact fderiv_fderiv_wilsonActionC_zero_apply_self_eq_of_landau_subrepresentation b τ htr hb
      h𝔤 L K Ω W Q' a Z hZ hZd
  have hYd : (R * Dᴴ) *ᵥ cl (fun l ↦ (Y l : A)) = 0 := hdiv
  have hpol (Z) (hZ : ∀ l, Z l ∈ 𝔤) (hZd : (R * Dᴴ) *ᵥ cl Z = 0) :
      F (fun l ↦ (Y l : A)) Z = P (fun l ↦ (Y l : A)) Z := by
    have h1 := hself ((fun l ↦ (Y l : A)) + Z) (fun l ↦ 𝔤.add_mem (hY l) (hZ l))
      (by rw [map_add, mulVec_add, hYd, hZd, add_zero])
    simp only [map_add, _root_.add_apply] at h1
    rw [hself _ hY hYd, hself Z hZ hZd, hFs Z, hPs Z (fun l ↦ (Y l : A))] at h1
    linear_combination h1 / 2
  have hτs : ∀ u : A, τ (star u) = starRingEnd ℂ (τ u) :=
    map_star_of_forall_mul_star_nonneg τ fun y ↦ map_nonneg τ (mul_star_self_nonneg y)
  have hbs (i : κ) : star (b i : A) = b i := h𝔤 (b i).2
  have hcs (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) : cl (star Z) = star (cl Z) :=
    funext fun p ↦ by
      have h1 := hτs ((b p.2 : A) * Z ⟨p.1.1, p.1.2⟩)
      rw [star_mul, hbs, htr] at h1
      exact h1
  have hspan (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hZ : ∀ l, Z l ∈ Submodule.span ℂ (𝔤 : Set A)) (l) :
      star (Z l) ∈ Submodule.span ℂ (𝔤 : Set A) := by
    rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
      (fun i j ↦ htr (b i) (b j)) hb (hZ l), star_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [star_smul, hbs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  have hpolC (Z) (hZ : ∀ l, Z l ∈ Submodule.span ℂ (𝔤 : Set A)) (hZd : (R * Dᴴ) *ᵥ cl Z = 0) :
      F (fun l ↦ (Y l : A)) Z = P (fun l ↦ (Y l : A)) Z := by
    have hZs : (R * Dᴴ) *ᵥ cl (star Z) = 0 := by
      rw [hcs, mulVec_star_of_map_starRingEnd_eq hRr, hZd, star_zero]
    obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁, Z₁ = (1 / 2 : ℂ) • (Z + star Z) := ⟨_, rfl⟩
    obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂, Z₂ = (-(Complex.I / 2)) • (Z - star Z) := ⟨_, rfl⟩
    have h1 := hpol Z₁ (fun l ↦ Submodule.mem_of_mem_span_complex_of_star_eq b h𝔤 τ htr hb
        (by rw [hZ₁]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hZ l) (hspan Z hZ l)))
        (by
          rw [hZ₁]
          simp only [Pi.smul_apply, Pi.add_apply, Pi.star_apply, star_smul, star_add, star_star]
          rw [show star (1 / 2 : ℂ) = 1 / 2 by simp, add_comm]))
      (by rw [hZ₁, map_smul, map_add, mulVec_smul, mulVec_add, hZd, hZs, add_zero, smul_zero])
    have h2 := hpol Z₂ (fun l ↦ Submodule.mem_of_mem_span_complex_of_star_eq b h𝔤 τ htr hb
        (by rw [hZ₂]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hZ l) (hspan Z hZ l)))
        (by
          rw [hZ₂]
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.star_apply, star_smul, star_sub, star_star]
          rw [show star (-(Complex.I / 2)) = Complex.I / 2 by simp; ring,
            ← neg_sub (Z l) (star (Z l)), smul_neg, neg_smul]))
      (by rw [hZ₂, map_smul, map_sub, mulVec_smul, mulVec_sub, hZd, hZs, sub_zero, smul_zero])
    have h3 : Z = Z₁ + Complex.I • Z₂ := by
      rw [hZ₁, hZ₂, smul_smul, show Complex.I * -(Complex.I / 2) = 1 / 2 by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add, add_add_sub_cancel,
        ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [h3, map_add, map_add, map_smul, map_smul, h1, h2]
  -- the averages of the field and of its lift
  obtain ⟨X, hX⟩ : ∃ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
    X = fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
      (towerBlockSumAverage contourFamily W j Y c.1 : A) := ⟨_, rfl⟩
  have hXn : ‖X‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).2 fun j ↦
    (pi_norm_le_iff_of_nonneg hB).2 fun c ↦ by
      rw [hX]
      exact hYB j c
  have hΦx := H4 N K Mc hN.1.2.2 ϱ Ω hΩ hϱ.1.2.2 W α hα hα4 hWp _ S x
  replace hΦx := hΦx.trans (show _ = X from funext fun j ↦ funext fun c ↦ by
    have h1 : (fun l ↦ realPart (ScaledSup.toFun x l)) = Y := funext fun l ↦ by
      rw [hxf, selfAdjoint.realPart_coe]
    have h2 : (fun l ↦ imaginaryPart (ScaledSup.toFun x l)) = 0 := funext fun l ↦ by
      rw [hxf, selfAdjoint.imaginaryPart_coe]
      rfl
    rw [h1, h2, map_zero, Pi.zero_apply, ZeroMemClass.coe_zero, smul_zero, add_zero, hX])
  have hcl : IsClosed (Submodule.span ℂ (𝔤 : Set A) : Set A) :=
    Submodule.isClosed_of_finiteDimensional _
  have hu : ∀ u : unitary A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A),
      (u : A) * n * star (u : A) ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun u n hn ↦ Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hn
  have hl : ∀ a : A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A), ⁅a, n⁆ ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun a n hn ↦ Submodule.lie_mem_of_unitary_conj_mem hcl hu a hn
  have hXs (j c) : X j c ∈ Submodule.span ℂ (𝔤 : Set A) := by
    have h := ((H7 N K Mc hN.2.2 ϱ Ω hΩ hϱ.2.2.1 W α hα hα7 hWp _ S hSw).2.2.2 _ hl
      (fun g n hn ↦ Submodule.units_conj_mem_of_unitary hcl hl hu g hn) x
        (fun l ↦ by rw [hxf]; exact hYs l)).2.1 j c
    rwa [hΦx] at h
  have hHs (l) : ScaledSup.toFun (Hl X) l ∈ Submodule.span ℂ (𝔤 : Set A) := by
    rw [hHf]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  have hΦH := (funext fun j ↦ funext fun c ↦ (H5 N K Mc hN.2.1.1 ϱ Ω hΩ hϱ.2.1.1 W α hα hα5 hWp _
    rfl S hSw (Hl X) hHs X (hHq X) j c).trans (PositiveLinearMap.sum_map_mul_smul_of_mem_span
      (b := b) h𝔤 (fun i j ↦ htr (b i) (b j)) hb (hXs j c)) :
        fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC contourFamily W (retainedBonds L N K Ω)
          (ScaledSup.toFun Z)) 0 (Hl X) = X)
  -- the difference is a constrained field
  have hzs (l) : ScaledSup.toFun (x - Hl X) l ∈ Submodule.span ℂ (𝔤 : Set A) := by
    rw [ScaledSup.toFun_sub, Pi.sub_apply, hxf]
    exact Submodule.sub_mem _ (hYs l) (hHs l)
  have hzc : levelBondAverageMatrix b τᵣ h𝔤 W K Ω *ᵥ cl (ScaledSup.toFun (x - Hl X)) = 0 ∧
      (R * Dᴴ) *ᵥ cl (ScaledSup.toFun (x - Hl X)) = 0 := by
    refine ⟨(H6 N K Mc hN.2.1.2 ϱ Ω hΩ hΩ0 hϱ.2.1.2 W α hα hα6 hWp S hSw (x - Hl X) hzs).2 ?_, ?_⟩
    · rw [map_sub, hΦx, hΦH, sub_self]
    · rw [ScaledSup.toFun_sub, map_sub, mulVec_sub, hxf, hYd]
      exact sub_eq_zero.2 (hHR X).symm
  -- the source
  obtain ⟨f, hf⟩ : ∃ f : ScaledSup S →L[ℂ] ℂ,
    f = (F (fun l ↦ (Y l : A))).comp (ScaledSup.equiv S : ScaledSup S →L[ℂ] _) := ⟨_, rfl⟩
  have hfa (δ : ScaledSup S) : f δ = F (fun l ↦ (Y l : A)) (ScaledSup.toFun δ) := by
    rw [hf]
    rfl
  have hfn (l) (u : A) : ‖f (ScaledSup.ofFun S (Pi.single l u))‖ ≤
      (tn * E + C₁ * α * ‖x‖) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    have h1 := norm_fderiv_fderiv_weightedWilsonActionC_sub_curlAdjointCurl_single_le hΩ hϱ.2.2.2 W
      hα hWp τ htr (w := fun l ↦ (L : ℝ) ^ linkLayer
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun d ↦ ((L : ℝ) ^ linkLayer
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω d.1) ^ 2)
      (fun _ ↦ sq_nonneg _) hSw
      (fun k ↦ pow_le_pow_left₀ (layerScale_pos (NeZero.pos L) _).le
        (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2)
      (fun l ↦ (Y l : A)) (r := ‖x‖) (by rw [hx]) l u
    rw [← hF, ← hC₁] at h1
    have h2 : ‖τ (u * curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (Y l : A)) l)‖ ≤
        tn * (‖u‖ * (E * (layerScale L K Ω l.site ^ 3)⁻¹)) := by
      rw [htn]
      refine ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left (hYE l) (norm_nonneg _)
    rw [hfa, ScaledSup.toFun_ofFun]
    have h3 := norm_add_le (F (fun l ↦ (Y l : A)) (Pi.single l u) -
      τ (u * curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (Y l : A)) l))
        (τ (u * curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (Y l : A)) l))
    rw [sub_add_cancel] at h3
    refine h3.trans ((add_le_add h1 h2).trans_eq ?_)
    ring
  have hc0 : 0 ≤ tn * E + C₁ * α * ‖x‖ := by positivity
  have hwn := ScaledSup.norm_dualGradient_ofScale_le (s := fun l : LatticeLink _ ι ↦
    layerScale L K Ω l.site) (hs := fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site)
      (m := 3) (s' := fun _ : Empty ↦ (0 : ℝ)) (hs' := fun _ ↦ le_rfl) (m' := 0) (der := 0)
        S (fun i ↦ (b i : A)) f hc0 hfn
  rw [← hβ] at hwn
  -- the difference is `𝔊₀` of the source
  have hz𝔊 := hnd (x - Hl X - 𝔊₀ (ScaledSup.dualGradient S _ (fun i ↦ (b i : A)) f)) ⟨by
      rw [ScaledSup.toFun_sub]
      refine (congrArg (_ *ᵥ ·) (map_sub cl _ _)).trans ?_
      rw [mulVec_sub, hzc.1]
      exact sub_eq_zero.2 (hcon _).1.symm, by
      rw [ScaledSup.toFun_sub]
      refine (congrArg (_ *ᵥ ·) (map_sub cl _ _)).trans ?_
      rw [mulVec_sub, hzc.2]
      exact sub_eq_zero.2 (hcon _).2.1.symm, fun l ↦ by
      rw [ScaledSup.toFun_sub, Pi.sub_apply]
      exact Submodule.sub_mem _ (hzs l) ((hcon _).2.2 l)⟩ fun δ hδ ↦ by
    have h1 := hinv δ hδ (ScaledSup.dualGradient S _ (fun i ↦ (b i : A)) f)
    have h2 := hHo δ hδ X
    have h3 := sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S
      (ScaledSupData.ofScale (fun l : LatticeLink _ ι ↦ layerScale L K Ω l.site)
        (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0) f δ hδ.2.2
    have h4 := (hfa δ).trans ((hpolC _ hδ.2.2 hδ.2.1).trans (hPs _ _))
    have h5 : P (ScaledSup.toFun δ) (ScaledSup.toFun (Hl X)) = 0 := by
      rw [hP, hΔd]
      exact h2
    have h6 := (h3.trans h4).symm.trans h1.symm
    have h7 : P (ScaledSup.toFun δ) (ScaledSup.toFun
        (𝔊₀ (ScaledSup.dualGradient S _ (fun i ↦ (b i : A)) f))) =
          P (ScaledSup.toFun δ) (fun l ↦ (Y l : A)) := by
      rw [h6, hP, hΔd]
      rfl
    have h8 : P (ScaledSup.toFun δ) (ScaledSup.toFun
        (x - Hl X - 𝔊₀ (ScaledSup.dualGradient S _ (fun i ↦ (b i : A)) f))) = 0 := by
      rw [ScaledSup.toFun_sub, ScaledSup.toFun_sub, map_sub, map_sub, h5, h7, hxf, sub_zero,
        sub_self]
    rw [hP, hΔd] at h8
    exact h8
  -- the bound
  have hxe : x = Hl X + 𝔊₀ (ScaledSup.dualGradient S _ (fun i ↦ (b i : A)) f) := by
    rw [sub_sub, sub_eq_zero] at hz𝔊
    exact hz𝔊
  have h1 : ‖x‖ ≤ η₁ * B + C₀ * ((tn * E + C₁ * α * ‖x‖) * β) :=
    (congrArg norm hxe).trans_le ((norm_add_le _ _).trans (add_le_add
      ((Hl.le_opNorm _).trans (mul_le_mul hHn hXn (norm_nonneg _) hη₁))
      ((hn₀ _).trans (mul_le_mul_of_nonneg_left hwn hC₀))))
  have h2 : C₀ * β * C₁ * α ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity)).1 hαβ
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
  have h4 : 0 ≤ η₁ * E := mul_nonneg hη₁ hE
  have h5 : 0 ≤ C₀ * β * tn * B := by positivity
  rw [← hx]
  linarith

end LatticeGauge.Multiscale
