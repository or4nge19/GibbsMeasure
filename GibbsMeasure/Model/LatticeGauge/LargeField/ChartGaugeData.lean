/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeDepth
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSliceTrace
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataSubmersion

/-!
# The Landau step with independently prescribed data

The input logarithm, the coarse target and the forcing may vary independently.
Only the weighted link and divergence bounds are needed on the input.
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

/-- The special unitary solution has a traceless link logarithm. Its
bounds and the admissible data thresholds are uniform in depth and volume. -/
theorem existsUnique_normalisedLandauStep_of_regular {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∃ ε > 0, ∃ α₀ > 0, ∃ δ > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U₀ : LevelField ι n L N K)
      (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (β : ℝ),
    let W := toUnitaryLevelField U₀
    0 ≤ β → β ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ β) (fun _ ↦ β) Ω K Set.univ →
    let F := contourFamily (ι := ι)
    let w := layerScale L K Ω
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω U Q a
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ w q.1.1) (fun _ ↦ hw _) 2 0 (fun _ ↦ le_rfl) 0 0
    ∀ (A₁ : FineField ι A L N K) (f : ScaledSup Y) (α x₁ r : ℝ)
      (R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A),
    let t := x₁ + 2 * (∑ i, ‖p i‖) * r + ‖f‖
    let B := ∑ i, ‖(b i : A)‖
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, (htr y.2).1⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let V₁ := twistField W A₁
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) V₁
    let ball := closedBall (0 : ScaledSup E) α
    0 ≤ α → α ≤ α₀ → 0 ≤ x₁ → 0 ≤ r → r < δ → t ≤ η * α →
    (∀ l, (A₁ l : A) ∈ 𝔤) →
    (∀ l : LatticeLink X ι, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
    (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W A₁ x‖ ≤ x₁) →
    R *ᵥ toFun f = toFun f → star (toFun f) = toFun f →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      R₀ i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, ‖(R₀ i z : A) - 1‖ ≤ r) →
    ∃! l : ScaledSup E, l ∈ ball ∧ star (toFun l) = toFun l ∧ ‖l‖ ≤ t / η ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, TN l i z = R₀ i z) ∧
      ∃ V' : FineField ι A L N K, (∀ e, (V' e : A) ∈ 𝔤) ∧
        twistField W V' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u l) V₁ ∧
        (∀ e : LatticeLink X ι, w e.site * ‖(V' e : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) ∧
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
    exists_normalisedLandauStep_specialUnitary_bounds (ι := ι) b htr p hpb σ
      (exists_tracelessCoordinates_unitaryConj b htr hge p hpb σ hU) hreal hL hδ hη
  let B₀ := ∑ i, ‖(b i : A)‖
  let c := 2 * (η + B₀) + η
  have hc : 0 < c := by unfold c B₀; positivity
  let ρ := Real.pi / (Fintype.card n * c)
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨η, hη, min ε₁ ε₂, by positivity, min (min η τ) (min (τ / η) ρ),
    by positivity, min δ δ₀, by positivity, max ϱ₁ ϱ₂, max ν₁ ν₂, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U₀ H β W hβ hε hreg F w U Q J R D hw E Y
    A₁ f α x₁ r R₀ t B s u V₁ TN ball hα hα₀ hx hr₀ hrδ ht htrA hA hdA hf hfr hR₀ hR
  have hW (l) : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) (htr hy))
  have hpl := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    NeZero.one_le hε₁.le (fun _ _ ↦ le_of_le_min_left hε) hreg
  have hxη : x₁ ≤ η * α := by
    refine le_trans ?_ ht
    unfold t
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hxτ : x₁ ≤ τ := hxη.trans (by
    rw [mul_comm]
    exact (le_div_iff₀ hη).mp (le_of_le_min_left (le_of_le_min_right hα₀)))
  let Z : LatticeLink X ι → tracelessSelfAdjoint n := fun l ↦ ⟨A₁ l, htr (htrA l)⟩
  let V₀ : LevelField ι n L N K := fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart
    (Matrix.tracelessToSelfAdjoint n (Z l)) * U₀ l
  have heq : toUnitaryLevelField V₀ = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘
        (1 : X → SU)) V₁ := by
    rw [show Matrix.specialUnitaryGroup.toUnitary ∘ (1 : X → SU) = 1 from
      funext fun _ ↦ map_one _, gaugeTransform_one]
    exact toUnitaryLevelField_expTracelessPart_mul U₀ Z
  have hh := normal (le_of_max_le_right hN) (le_of_max_le_right hϱ) hg hΩ H β
    U₀ V₀ W A₁ 1 α hβ (le_of_le_min_right hε) rfl hreg heq hW
    (fun l ↦ (hA l).trans hxτ) (le_of_le_min_right (le_of_le_min_left hα₀))
  obtain ⟨hbranch, hlip⟩ := hh.2 R₀ hR₀
    (fun i hi z hz ↦ (hR i hi z hz).trans_lt (hrδ.trans_le (min_le_right _ _)))
  obtain ⟨l, ⟨hl, hlr, hlη, hq, Z', he, hn, hd⟩, uniq⟩ :=
    step N K (le_of_max_le_left hN) Ω F W hg.isMultiscaleGeometry hΩ
      isContourChoice_contourFamily
      (fun j _ hj x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (le_of_max_le_left hϱ) (by positivity)) (hg.separated j hj x hx y hy))
      hW (fun l ↦ hU (W l)) hpl A₁ R₀ f α x₁ r hα
      (le_of_le_min_left (le_of_le_min_left hα₀)) hx hr₀ (hrδ.trans_le (min_le_left _ _))
      ht hA hdA hf hfr hR (fun m hm i hi y hy ↦
        ⟨(hbranch m hm i hi y hy).1, hge (hbranch m hm i hi y hy).2⟩) hlip
  refine ⟨l, ⟨hl, hlr, hlη, hq, Z', ?_, he, hn, hd⟩, ?_⟩
  case refine_2 =>
    rintro m ⟨hm, hm', hη', hq', V', _, hV⟩
    exact uniq m ⟨hm, hm', hη', hq', V', hV⟩
  refine (mem_iff_of_twistField_eq_gaugeTransform htr hge (Pi.single · 1) W (s l)
    (fun _ ↦ (b.equivFun.symm _).2) A₁ Z' he ?_).mpr htrA
  intro j
  have hw₁ : 1 ≤ w j.site := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
  have hY := (le_mul_of_one_le_left (norm_nonneg _) hw₁).trans (hn j)
  have hX := (le_mul_of_one_le_left (norm_nonneg _) hw₁).trans (hA j)
  have hB : 0 ≤ B := by unfold B; positivity
  have hsize : ‖(Z' j : A) - (A₁ j : A)‖ ≤ c * α := by
    refine (norm_sub_le _ _).trans ((add_le_add hY hX).trans ?_)
    change _ ≤ (2 * (η + B) + η) * α
    linarith only [hxη, mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB]
  have hπ := (le_div_iff₀ (by positivity : 0 < (Fintype.card n : ℝ) * c)).mp
    (le_of_le_min_right (le_of_le_min_right hα₀))
  refine (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)).trans_lt ?_
  rw [← mul_assoc, mul_comm]
  exact hπ.trans_lt (by linarith [Real.pi_pos])

end LatticeGauge.LargeField
