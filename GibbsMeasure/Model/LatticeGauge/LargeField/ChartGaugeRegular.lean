/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeDepth

/-!
# The normalised Landau step under regularity at a deeper truncation

One choice of constants works at every shallower depth. The incoming jet and
the distance of the prescribed quotient to the identity control the solution.
The branch and contraction estimates are consequences of these data.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- Solve the retained unitary equation and the projected divergence equation
on the same ball for any small special unitary target. This includes the
displaced target of the depth induction and the constant identity target. -/
theorem existsUnique_normalisedLandauStep_truncatedDomains {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ δ₀ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A)
      (α : ℝ) (U : LevelField ι n L N K) (W : LatticeLink X ι → unitary A) (k : ℕ),
    0 ≤ α → α ≤ ε → toUnitaryLevelField U = W →
    let Δ := truncatedDomains Ω
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) (Δ k) K Set.univ →
    ∀ (x s r : ℝ), 0 ≤ x → x ≤ τ → 0 ≤ s → s ≤ τ → 0 ≤ r → r < δ₀ →
    ∀ j ≤ k, ∀ (V : LevelField ι n L N K) (v : X → SU) (Y : FineField ι A L N K),
    toUnitaryLevelField V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y) →
    let Ω' := Δ j
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω' l
    ‖ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖ ≤ x →
    let g := layerScale L K Ω'
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let U' := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω' (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω' W c z σ)
    let R := multiscaleLandauProjection univ L K Ω' U' Q a
    let D := (torusDiffMatrix U').submatrix id (Subtype.val : J → X × κ)
    let hg := fun x ↦ layerScale_pos (k := K) (Ω := Ω') (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ g q.1.1) (fun _ ↦ hg _) 0
      (fun j ↦ g j.1.1) (fun _ ↦ (hg _).le) 1 D.mulVecLin
    let G : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ g q.1.1) (fun _ ↦ hg _) 2 0 (fun _ ↦ le_rfl) 0 0
    ∀ f : ScaledSup G, R *ᵥ toFun f = toFun f → star (toFun f) = toFun f →
    let B := ∑ i, ‖(b i : A)‖
    let P := ∑ i, ‖p i‖
    let x₁ := Fintype.card ι * x
    let t := x₁ + 2 * P * r + ‖f‖
    t ≤ η * s →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W (twistField W Y) i z ∈
          (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) ∧
    ∀ R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A,
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
      R₀ i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i, ‖(R₀ i z : A) - 1‖ ≤ r) →
    let u := fun (l : ScaledSup E) (z : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(z, i), mem_univ z⟩).re)
      selfAdjoint.expUnitary (-(⟨y, (htr y.2).1⟩ : selfAdjoint A))
    let ball := closedBall (0 : ScaledSup E) s
    ∃! l : ScaledSup E, l ∈ ball ∧ star (toFun l) = toFun l ∧ ‖l‖ ≤ t / η ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
        towerNormalizerQuotient contourFamily W (u l) (twistField W Y) i z = R₀ i z) ∧
      ∃ V' : FineField ι A L N K,
        twistField W V' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u l) (twistField W Y) ∧
        (∀ e : LatticeLink X ι, g e.site * ‖(V' e : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) ∧
        R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W V' q.1.1)) = toFun f := by
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := fun _ hy ↦ (htr hy).1
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (htr (b j).2).1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨η, hη, δ, hδ, ε₁, hε₁, ϱ₁, ν₁, step⟩ :=
    existsUnique_normalisedLandauStep (ι := ι) b h𝔤 p hp hpb σ hCσ hσ hreal hL ha
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, τ, hτ, δ₀, hδ₀, normal⟩ :=
    exists_normalisedLandauStep_truncatedDomains_bounds (ι := ι) b htr hge p hp hpb σ hU hL hδ hη
  refine ⟨η, hη, max ν₁ ν₂, max ϱ₁ ϱ₂, min ε₁ ε₂, by positivity, min η τ, by positivity,
    min δ δ₀, by positivity, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 X H α U W k hα hε hW Δ hreg x s r hx hxτ hs hsτ hr hrδ j hj
    V v Y hV Ω' w hjet g J U' Q R D hg E G f hf hfr B P x₁ t ht
  obtain ⟨htarg, estimate⟩ := normal (le_of_max_le_right hN) (le_of_max_le_right hϱ)
    hΩ h0 H α U W k hα (le_of_le_min_right hε) hW hreg x s r (le_of_le_min_right hxτ)
    (le_of_le_min_right hsτ) (hrδ.trans_le (min_le_right _ _)) j hj V v Y hV hjet
  refine ⟨htarg, ?_⟩
  intro R₀ hSU hR u ball
  obtain ⟨hbranch, hlip⟩ := estimate R₀ hSU hR
  have hΩ' := isDomainSequence_truncatedDomains hΩ j
  have hu : W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Ω' K Set.univ := by
    refine domainRegularSet_subset_of_le NeZero.one_le hα le_rfl (fun i ↦ ?_) le_rfl hreg
    unfold Ω' Δ truncatedDomains
    split_ifs <;> first | exact le_rfl | exact empty_subset _ | omega
  have hpl := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    NeZero.one_le hε₁.le (fun _ _ ↦ le_of_le_min_left hε) hu
  have hy (l : LatticeLink X ι) : g l.site * ‖(Y l : A)‖ ≤ x₁ := by
    have hh := weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W
      (w := w) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _) (fun l ↦ (Y l : A)) l
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (Nat.one_le_cast.mpr (NeZero.pos L)) (le_max_left _ _)) (norm_nonneg _)).trans
        (hh.trans (hjet.trans (le_mul_of_one_le_left hx (Nat.one_le_cast.mpr Fintype.card_pos))))
  exact step N K (le_of_max_le_left hN) Ω' contourFamily W hΩ'.isMultiscaleGeometry
    ((truncatedDomains_of_le (Nat.zero_le j)).trans h0) isContourChoice_contourFamily
    (fun i _ hi y hy z hz ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_of_max_le_left hϱ) (by positivity)) (hΩ'.separated i hi y hy z hz))
    (fun l _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) (htr hy)))
    (fun l ↦ hU (W l)) hpl Y R₀ f s x₁ r hs (le_of_le_min_left hsτ)
    (mul_nonneg (Nat.cast_nonneg _) hx) hr (hrδ.trans_le (min_le_left _ _)) ht hy
    (fun z ↦ (norm_backgroundDivergence_le_covariantGradScaling_linkLayer
      (Pi.single · 1) W Y (L := L) K Ω' z).trans (mul_le_mul_of_nonneg_left hjet
        (Nat.cast_nonneg _))) hf hfr hR hbranch hlip

end LatticeGauge.LargeField
