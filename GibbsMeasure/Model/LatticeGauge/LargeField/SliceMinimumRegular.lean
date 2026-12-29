/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FibreCriticalRegularity
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRegular
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRegularity
public import GibbsMeasure.Model.LatticeGauge.LargeField.SliceMinimumSubspace

/-!
# The minimum on the Landau slice of `SU(n)` is regular

T. Bałaban, CMP 102 (1985), 277, Propositions 5 to 7, pp. 294–299, at the zero datum of (13), for
the group `SU(n)`, every `n` and `L ≥ 2`: at a background `W` of the class of (14) with threshold
`α`, the minimum `y₀` of the action on the Landau slice is critical on the whole fibre, satisfies
the second-order bound, and `exp(i y₀) W` belongs to the class of (14) with the threshold `E α`,
with `E` fixed before the volume, the depth, the domain sequence and the background.

* `LargeField.exists_structureNewCoordC_coe_eq_zero_iff`: the two forms of the zero datum;
* `LargeField.exists_regular_minimum_landauSlice`.
-/

@[expose] public section

open Finset Filter Topology Matrix Metric Complex NormedSpace ScaledSup
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]

omit [Nonempty ι] in
/-- **The two forms of the zero datum are the same near `0`**: at a self-adjoint field `y` of small
norm the holomorphic averages of the retained rows vanish if and only if the logarithmic averages
of `exp(i y) W` do. -/
theorem exists_structureNewCoordC_coe_eq_zero_iff (A : Type*) [CStarAlgebra A]
    [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, ν ≤ N → ϱ₀ ≤ ϱ →
      IsDomainSequence L N K M ϱ Ω →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
    ∀ {P : Type*} [Fintype P]
      (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
    ∀ y : FineField ι A L N K, ‖ofFun S fun l ↦ (y l : A)‖ ≤ τ →
      (structureNewCoordC contourFamily W (retainedBonds L N K Ω)
          (toFun (ofFun S fun l ↦ (y l : A))) = 0 ↔
        (fun (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦
          towerNewCoord contourFamily W i y c.1) = 0) := by
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, _, _, H⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) A hL
  refine ⟨ν, ϱ₀, ε, hε, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ W hW P _ S hS y hy
  have h (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) :
      structureNewCoordC contourFamily W (retainedBonds L N K Ω)
        (toFun (ofFun S fun l ↦ (y l : A))) i c = (towerNewCoord contourFamily W i y c.1 : A) :=
    (H hN hϱ hΩ W y τ hτ.le le_rfl hW (fun l ↦
      (mul_le_mul_of_nonneg_right (hS l) (norm_nonneg _)).trans
        ((weight_mul_norm_le (ofFun S fun l ↦ (y l : A)) l).trans hy)) i c).2.1
  refine ⟨fun h0 ↦ funext fun i ↦ funext fun c ↦ Subtype.ext ?_, fun h0 ↦
    funext fun i ↦ funext fun c ↦ ?_⟩
  · rw [← h, h0]
    rfl
  · rw [h, congrFun (congrFun h0 i) c]
    rfl

local notation "A" => Matrix n n ℂ

/-- **The minimum on the Landau slice of `SU(n)` is regular, every `L ≥ 2`** (T. Bałaban, CMP 102
(1985), 277, Propositions 5 to 7, pp. 294–299, at the datum `B = 0` of (13)): `b` is a basis of the
traceless self-adjoint matrices orthonormal for the trace form, which exists for every `n`
(`Matrix.exists_basis_tracelessSelfAdjoint_trace_mul`). There are `r₀ > 0`, `E ≥ 0`, `α_* > 0`,
`ϱ_*`, `ν_*`, all bound before the volume, the depth, the domain sequence and the background, with
the following property at every background `W` of the class of (14), p. 280, `α ≤ α_*`, on a domain
sequence whose first domain is the torus. Among the traceless fields `y` with zero logarithmic
averages in the Landau gauge of `W` there is `y₀` of norm (43) at most `E α` and less than `r₀` such
that
* the action of `exp(i y₀) W` is at most that of `exp(i y) W` for `‖y‖ < r₀`, with equality only at
  `y₀`;
* `y₀` is critical among all traceless fields with zero logarithmic averages, in any gauge;
* `‖(D⋆ D y₀)(l)‖ ≤ E α ℓ(l)⁻³` at every link;
* `exp(i y₀) W` is in the class of (14) with the threshold `E α`;
* `y₀` is the only field of the slice with `‖y‖ < r₀` which is critical in the sense of the second
  item.

AGAINST THE PRINT: the minimum is on a ball of the slice, not on the class (6). -/
theorem exists_regular_minimum_landauSlice (b : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ))
        ((b i : A) * b j) = if i = j then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let σ := Submodule.invariantColour b
      (fun x y ↦ congrArg Complex.re (tracePositiveLinearMap_mul_comm x y)) hb
    ∃ r₀ E αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 ≤ E ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ → ϱs ≤ ϱ →
    ∀ (U : LevelField ι n L N K) (α : ℝ), 0 ≤ α → α ≤ αs →
    let W := toUnitaryLevelField U
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q' a
    let jet := fun y : FineField ι A L N K ↦ ‖ofFun S fun l ↦ (y l : A)‖
    let div := fun y : FineField ι A L N K ↦ R *ᵥ fun q ↦
      ((b q.1.2 : A) * backgroundDivergence (Pi.single · 1) W y q.1.1).trace
    let act := fun y : FineField ι A L N K ↦
      plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W y)
    let data := fun (y : FineField ι A L N K) (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦
      towerNewCoord contourFamily W i y c.1
    let C := {y : FineField ι A L N K | ∀ l, (y l : A) ∈ tracelessSelfAdjoint n}
    ∃ y₀ ∈ C, div y₀ = 0 ∧ data y₀ = 0 ∧ jet y₀ ≤ E * α ∧ jet y₀ < r₀ ∧
      (∀ y ∈ C, div y = 0 → data y = 0 → jet y < r₀ →
        act y₀ ≤ act y ∧ (act y ≤ act y₀ → y = y₀)) ∧
      IsCriticalConfiguration id act data C 0 y₀ ∧
      (∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (y₀ l : A)) l‖ ≤
        E * α * levelSpacing L (linkLayer (Pi.single · 1) K Ω l) ^ 3) ∧
      twistField W y₀ ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ E * α) (fun _ ↦ E * α) Ω K Set.univ ∧
      ∀ y ∈ C, div y = 0 → data y = 0 → jet y < r₀ →
        IsCriticalConfiguration id act data C 0 y → y = y₀ := by
  intro σ
  have h𝔤 : tracelessSelfAdjoint n ≤ selfAdjoint.submodule ℝ A := fun _ hx ↦ hx.1
  have htr : ∀ x y : A, tracePositiveLinearMap n ℂ ℂ (x * y) =
      tracePositiveLinearMap n ℂ ℂ (y * x) := tracePositiveLinearMap_mul_comm
  have hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass
        (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ)) ((x : A) * x) := fun x hx ↦
    Matrix.re_map_mul_self_pos_of_tracial (tracePositiveLinearMap n ℂ ℂ) htr (fun _ h ↦ by
      have h1 : (1 : A).trace = 0 := congrArg (fun f ↦ f (1 : A)) h
      rw [Matrix.trace_one] at h1
      exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h1) x hx
  obtain ⟨hC0, hp, hpb, hσ, hU⟩ := Submodule.invariantColour_trace_coordinates b
    (tracePositiveLinearMap n ℂ ℂ) h𝔤 htr hb
  obtain ⟨r₁, B, α₁, ϱ₁, ν₁, hr₁, hB, hα₁, H1⟩ :=
    exists_minimum_landauSlice_subrepresentation (ι := ι) b (tracePositiveLinearMap n ℂ ℂ) htr hb
      h𝔤 hτ0 hL ha
  obtain ⟨r₂, C₂, α₂, ϱ₂, ν₂, hr₂, hC₂, hα₂, H2⟩ :=
    exists_norm_curlAdjointCurl_le_of_isCriticalConfiguration_subrepresentation (ι := ι)
      (𝔤 := tracelessSelfAdjoint n) (tracePositiveLinearMap n ℂ ℂ) htr h𝔤 hτ0 hL
  obtain ⟨η, hη, ε₃, hε₃, α₃, hα₃, ϱ₃, ν₃, H3⟩ :=
    exists_relativeLandauRetraction_on_jetBall_of_regular (ι := ι) b le_rfl le_rfl _ hp hpb σ hC0
      hσ hU hL ha
  obtain ⟨ν₄, ϱ₄, ε₄, hε₄, τ₄, hτ₄, H4⟩ := exists_structureNewCoordC_coe_eq_zero_iff (ι := ι) A hL
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = η * α₃ / (4 * Fintype.card ι) := ⟨_, rfl⟩
  have hx₀0 : 0 < x₀ := by rw [hx₀]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min r₁ τ₄) (min r₂ (2 * x₀)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (lt_min hr₁ hτ₄) (lt_min hr₂ (by positivity))
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 3 + 18 * (L : ℝ) ^ 2 * B + C₂ * (1 + B) +
      96 * Fintype.card ι * (L : ℝ) ^ 3 * B + B := ⟨_, rfl⟩
  have e1 : 0 ≤ 18 * (L : ℝ) ^ 2 * B := by positivity
  have e2 : 0 ≤ C₂ * (1 + B) := by positivity
  have e3 : 0 ≤ 96 * Fintype.card ι * (L : ℝ) ^ 3 * B := by positivity
  refine ⟨min r₁ τ₄, E, min (min (min α₁ α₂) (min ε₃ ε₄)) (min (min 1 (m / (B + 1)))
      (1 / (4 * (L * B) + 1))),
    max (max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄)) (4 * L), max (max ν₁ ν₂) (max ν₃ ν₄), lt_min hr₁ hτ₄,
    by rw [hE]; positivity, lt_min (lt_min (lt_min hα₁ hα₂) (lt_min hε₃ hε₄))
      (lt_min (lt_min one_pos (by positivity)) (by positivity)),
    fun N K Mc _ hN ϱ Ω hΩ hΩ0 hϱ U α hα hαs ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨⟨hα1, hα2⟩, hα3, hα4⟩, ⟨hαone, hαm⟩, hαL⟩ := hαs
  intro W hW S Q' R jet div act data C
  have hBα : B * α < m := by
    have h1 := (le_div_iff₀ (by positivity : 0 < B + 1)).1 hαm
    rcases hα.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact hm0
    · linarith
  have hBr : B * α < min r₁ τ₄ := hBα.trans_le (by rw [hm]; exact min_le_left _ _)
  have hB2 : B * α < r₂ := hBα.trans_le (by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_left _ _))
  have hB3 : B * α < 2 * x₀ := hBα.trans_le (by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_right _ _))
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  -- the two readings of the data, the gauge condition and the action
  have hcoord (v : FineField ι A L N K) (hv : jet v < min r₁ τ₄) :
      (structureNewCoordC contourFamily W (retainedBonds L N K Ω)
        (toFun (ofFun S fun l ↦ (v l : A))) = 0 ↔ data v = 0) :=
    H4 hN.2.2 hϱ.1.2.2 hΩ W
      (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hα4 (sq_nonneg _))) S hSw v
        (hv.le.trans (min_le_right _ _))
  have hdiv (v : FineField ι A L N K) := mulVec_trace_mul_backgroundDivergence_eq b
    (tracePositiveLinearMap n ℂ ℂ) htr hb h𝔤 W R v
  have hTs : ∀ u : A, (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) :
      A →L[ℂ] ℂ) (star u) = star ((PositiveContinuousLinearMap.ofClass
        (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ) u) :=
    map_star_of_forall_mul_star_nonneg _ fun z ↦
      map_nonneg (tracePositiveLinearMap n ℂ ℂ) (mul_star_self_nonneg z)
  have hact (v : FineField ι A L N K) := re_weightedWilsonActionC_coe_eq_plaquetteAction
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (PositiveContinuousLinearMap.ofClass (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ) hTs W v
  -- the minimum on the slice
  obtain ⟨Y₀, ⟨hY𝔤, hYΦ, hYdiv⟩, hYn, hYmin, hYcr, -⟩ :=
    H1 N K Mc hN.1.1 ϱ Ω hΩ hΩ0 hϱ.1.1.1 W α hα hα1 hW
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : FineField ι A L N K, ∀ l, (y₀ l : A) = toFun Y₀ l :=
    ⟨fun l ↦ ⟨toFun Y₀ l, h𝔤 (hY𝔤 l)⟩, fun _ ↦ rfl⟩
  have hYy : ofFun S (fun l ↦ (y₀ l : A)) = Y₀ := by
    rw [show (fun l ↦ (y₀ l : A)) = toFun Y₀ from funext hy₀, ofFun_toFun]
  have hj₀ : jet y₀ ≤ B * α := (congrArg norm hYy).trans_le hYn
  have hy₀C : y₀ ∈ C := fun l ↦ by
    rw [hy₀]
    exact hY𝔤 l
  have hdiv₀ : div y₀ = 0 := by
    refine (hdiv y₀).trans ?_
    rw [show (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ tracePositiveLinearMap n ℂ ℂ
      ((b p.2 : A) * (y₀ ⟨p.1.1, p.1.2⟩ : A))) = fun p ↦ tracePositiveLinearMap n ℂ ℂ
        ((b p.2 : A) * toFun Y₀ ⟨p.1.1, p.1.2⟩) from funext fun p ↦ by rw [hy₀]]
    exact hYdiv
  have hdata₀ : data y₀ = 0 := (hcoord y₀ (hj₀.trans_lt hBr)).1 (by
    rw [hYy]
    exact hYΦ)
  have hmin (v : FineField ι A L N K) (hv : v ∈ C) (hv1 : div v = 0) (hv2 : data v = 0)
      (hv3 : jet v < min r₁ τ₄) : act y₀ ≤ act v ∧ (act v ≤ act y₀ → v = y₀) := by
    have h := hYmin (ofFun S fun l ↦ (v l : A)) ⟨hv, (hcoord v hv3).2 hv2, (hdiv v).symm.trans hv1⟩
      (hv3.trans_le (min_le_left _ _))
    have h0 : (weightedWilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass
        (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ) (fun _ ↦ 1) W (toFun Y₀)).re = act y₀ := by
      rw [← hYy]
      exact hact y₀
    have h1 : (weightedWilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass
        (tracePositiveLinearMap n ℂ ℂ) : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          (toFun (ofFun S fun l ↦ (v l : A)))).re = act v := hact v
    refine ⟨h0.symm.trans_le (h.1.trans_eq h1), fun hle ↦ funext fun l ↦ Subtype.ext ?_⟩
    have h2 := h.2 (h1.trans_le (hle.trans_eq h0.symm))
    have h3 := congrArg (fun z ↦ toFun z l) h2
    exact h3.trans (hy₀ l).symm
  -- a critical field of the fibre in the Landau gauge is critical on the slice
  have hcr (v : FineField ι A L N K) (hv : v ∈ C) (hv1 : div v = 0) (hv2 : data v = 0)
      (hv3 : jet v < min r₁ τ₄) (hvc : IsCriticalConfiguration id act data C 0 v) : v = y₀ := by
    have hT := (⟨hv, (hcoord v hv3).2 hv2, (hdiv v).symm.trans hv1⟩ :
      (∀ l, toFun (ofFun S fun l ↦ (v l : A)) l ∈ tracelessSelfAdjoint n) ∧ _ ∧ _)
    have h := hYcr (ofFun S fun l ↦ (v l : A)) hT (hv3.trans_le (min_le_left _ _))
      ⟨hT, rfl, fun γ hγ0 hγ hγd ↦ ?_⟩
    · exact funext fun l ↦ Subtype.ext ((congrArg (fun z ↦ toFun z l) h).trans (hy₀ l).symm)
    obtain ⟨β, hβ⟩ : ∃ β : ℝ → FineField ι A L N K,
        β = fun t l ↦ selfAdjointPart ℝ (toFun (γ t) l) := ⟨_, rfl⟩
    have hβγ (t : ℝ) (ht : ∀ l, toFun (γ t) l ∈ tracelessSelfAdjoint n) :
        (fun l ↦ (β t l : A)) = toFun (γ t) := funext fun l ↦ by
      rw [hβ]
      exact IsSelfAdjoint.coe_selfAdjointPart_apply (R := ℝ) (h𝔤 (ht l))
    have hβ0 : β 0 = v := funext fun l ↦ Subtype.ext (by
      have h1 := hβγ 0 (by rw [hγ0]; exact hv)
      rw [hγ0] at h1
      exact congrFun h1 l)
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t‖ < min r₁ τ₄ :=
      (show DifferentiableAt ℝ γ 0 from hγd).continuousAt.norm.eventually
        (gt_mem_nhds ((congrArg norm hγ0).trans_lt hv3))
    have hβd : DifferentiableAt ℝ (fun t ↦ id (β t)) 0 := by
      have h1 : DifferentiableAt ℝ (fun t ↦ toFun (γ t)) 0 :=
        (((ScaledSup.equiv S).toContinuousLinearMap.restrictScalars ℝ).differentiableAt).comp 0
          (show DifferentiableAt ℝ γ 0 from hγd)
      rw [hβ]
      exact differentiableAt_pi.2 fun l ↦ (selfAdjointPartL ℝ A).differentiableAt.comp 0
        (differentiableAt_pi.1 h1 l)
    refine (hvc.2.2 β hβ0 ?_ hβd).congr_of_eventuallyEq ?_
    · filter_upwards [hγ, hsmall] with t ht hts
      have h1 := hβγ t ht.1.1
      have h2 : ofFun S (fun l ↦ (β t l : A)) = γ t := by rw [h1, ofFun_toFun]
      exact ⟨fun l ↦ (congrFun h1 l) ▸ ht.1.1 l,
        (hcoord (β t) ((congrArg norm h2).trans_lt hts)).1 (by rw [h2]; exact ht.1.2.1)⟩
    · filter_upwards [hγ] with t ht
      have h1 := hact (β t)
      rw [hβγ t ht.1.1] at h1
      exact h1
  -- criticality on the slice, then on the fibre
  obtain ⟨O, hO⟩ : ∃ O : Set (FineField ι A L N K), O = {v | jet v < min r₁ τ₄} := ⟨_, rfl⟩
  have hjc : Continuous jet := by
    have h1 : Continuous fun v : FineField ι A L N K ↦ (ScaledSup.equiv S).symm
        (fun l ↦ (v l : A)) :=
      (ScaledSup.equiv S).symm.continuous.comp
        (continuous_pi fun l ↦ continuous_subtype_val.comp (continuous_apply l))
    exact h1.norm
  have hOn : O ∈ 𝓝[C] y₀ := by
    rw [hO]
    exact mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt hjc continuous_const).mem_nhds (hj₀.trans_lt hBr))
  have hcrit : IsCriticalConfiguration id act data C (data y₀) y₀ := by
    obtain ⟨-, -, l, r, -, h3⟩ := H3 hN.2.1 hϱ.1.2.1 hΩ hΩ0 U
      (plaquetteDivergence (Pi.single · 1) 1) α hα hα3 hW α₃ hα₃ le_rfl
    have hx1 : 2 * (η * α₃ / (4 * Fintype.card ι)) = 2 * x₀ := by rw [hx₀]
    have h4 := (h3 (y₀, 0) ⟨⟨hy₀C, hj₀.trans (hB3.le.trans_eq hx1.symm)⟩,
      ⟨mulVec_zero _, star_zero _, le_trans (le_of_eq norm_zero) (hx₀0.trans_eq hx₀).le⟩⟩).2.2
        (hj₀.trans_lt (hB3.trans_eq hx1.symm)) hdiv₀ O hOn (reTrace n) reTrace_mul_comm univ
    refine h4.1.1 (IsMinimalConfiguration.isCriticalConfiguration (S' := act) (fun _ ↦ rfl)
      (analyticAt_plaquetteAction_twistField _ (reTrace n) univ W y₀).differentiableAt
      ⟨⟨hy₀C, hdiv₀, by rw [hO]; exact hj₀.trans_lt hBr⟩, rfl, fun v hv hvd ↦ ?_⟩)
    obtain ⟨hvC, hv1, hv3⟩ := hv
    rw [hO] at hv3
    exact (hmin v hvC hv1 (hvd.trans hdata₀) hv3).1
  have hcurl : ∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (y₀ l : A)) l‖ ≤
      C₂ * (1 + B) * α * levelSpacing L (linkLayer (Pi.single · 1) K Ω l) ^ 3 := fun l ↦ by
    refine (H2 N K Mc hN.1.2 ϱ Ω hΩ hϱ.1.1.2 W α hα hα2 hW y₀ hy₀C (hj₀.trans_lt hB2) hcrit
      l).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (levelSpacing_pos (NeZero.pos L) _).le 3)
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj₀) hC₂).trans_eq ?_
    ring
  have hle {c : ℝ} (hc : c ≤ E) : c * α ≤ E * α := mul_le_mul_of_nonneg_right hc hα
  refine ⟨y₀, hy₀C, hdiv₀, hdata₀, hj₀.trans (hle (by rw [hE]; linarith)), hj₀.trans_lt hBr, hmin,
    hdata₀ ▸ hcrit, fun l ↦ (hcurl l).trans (mul_le_mul_of_nonneg_right
      (hle (by rw [hE]; linarith)) (pow_nonneg (levelSpacing_pos (NeZero.pos L) _).le 3)), ?_, hcr⟩
  -- the class of the twist
  have h5 := twistField_mem_domainRegularSet_of_curlAdjointCurl hΩ hϱ.2 hα hαone hW
    (w := fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
    (fun _ ↦ pow_pos hL0 _)
    (v := fun d ↦ ((L : ℝ) ^ linkLayer
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    hSw (fun k ↦ pow_le_pow_left₀ (layerScale_pos (NeZero.pos L) _).le (hSw k.1) 2) y₀ hj₀ (by
      have h6 := (le_div_iff₀ (by positivity : 0 < 4 * (L * B) + 1)).1 hαL
      have h7 : 4 * (L * (B * α)) = α * (4 * (L * B)) := by ring
      rw [h7]
      linarith) hcurl
  refine domainRegularSet_mono (fun _ ↦ ?_) (fun _ ↦ ?_) _ h5
  · have h6 : 3 * α + 18 * (L : ℝ) ^ 2 * (B * α) = (3 + 18 * (L : ℝ) ^ 2 * B) * α := by ring
    rw [h6]
    exact hle (by rw [hE]; linarith)
  · have h6 : α + C₂ * (1 + B) * α + 96 * Fintype.card ι * (L : ℝ) ^ 3 * (B * α) =
        (1 + C₂ * (1 + B) + 96 * Fintype.card ι * (L : ℝ) ^ 3 * B) * α := by ring
    rw [h6]
    exact hle (by rw [hE]; linarith)

end LatticeGauge.LargeField
