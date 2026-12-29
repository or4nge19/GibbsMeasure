/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeDepth
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRelative
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSliceTrace
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataSubmersion

/-!
# The relative Landau step for regular special unitary backgrounds

The identity target has zero logarithm. The uniform retained-site estimate
then gives both hypotheses of the relative step on the entire parameter ball.
The same smallness threshold keeps the transformed field in the trace branch.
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

/-- Existence and uniqueness throughout the real site ball, with trace,
retained coordinates and action preserved. All thresholds precede the geometry. -/
theorem existsUnique_relativeLandauStep_of_regular {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∃ ε > 0, ∃ α₀ > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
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
    ∀ (A₁ : FineField ι A L N K) (f : ScaledSup Y) (α x₁ : ℝ),
    let B := ∑ i, ‖(b i : A)‖
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, (htr y.2).1⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let V₁ := twistField W A₁
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) V₁
    let ball := closedBall (0 : ScaledSup E) α
    0 ≤ α → α ≤ α₀ → 0 ≤ x₁ → x₁ + ‖f‖ ≤ η * α →
    (∀ l, (A₁ l : A) ∈ 𝔤) →
    (∀ l : LatticeLink X ι, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
    (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W A₁ x‖ ≤ x₁) →
    R *ᵥ toFun f = toFun f → star (toFun f) = toFun f →
    let V := fun l ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u l) V₁
    let Y' := fun l j ↦ Unitary.argSelfAdjoint (V l j * (W j)⁻¹)
    let div := fun Z ↦ R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W Z q.1.1))
    let sol := fun l ↦ l ∈ ball ∧ star (toFun l) = toFun l ∧
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, TN l i y = 1) ∧ div (Y' l) = toFun f
    ∃ l, sol l ∧ (∀ m, sol m → m = l) ∧ ‖l‖ ≤ (x₁ + ‖f‖) / η ∧
      twistField W (Y' l) = V l ∧ (∀ j, (Y' l j : A) ∈ 𝔤) ∧
      (∀ j, w j.site * ‖(Y' l j : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) ∧
      (div A₁ = toFun f → l = 0 ∧ Y' l = A₁) ∧
      (∀ (i : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω i)),
        towerNewCoord F W i (Y' l) c.1 = towerNewCoord F W i A₁ c.1) ∧
      ∀ (τ : A →L[ℝ] ℝ), (∀ a b, τ (a * b) = τ (b * a)) →
      ∀ P, plaquetteAction (Pi.single · 1) τ P (twistField W (Y' l)) =
        plaquetteAction (Pi.single · 1) τ P V₁ := by
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := fun _ hy ↦ (htr hy).1
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (htr (b j).2).1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨η, hη, δ, hδ, ε₁, hε₁, α₁, hα₁, ϱ₁, ν₁, step⟩ :=
    existsUnique_relativeLandauStep (ι := ι) b h𝔤 p hp hpb σ hCσ hσ hreal hL ha
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, τ, hτ, δ₀, hδ₀, normal⟩ :=
    exists_normalisedLandauStep_specialUnitary_bounds (ι := ι) b htr p hpb σ
      (exists_tracelessCoordinates_unitaryConj b htr hge p hpb σ hU) hreal hL hδ hη
  let B₀ := ∑ i, ‖(b i : A)‖
  let c := 2 * (η + B₀) + η
  have hc : 0 < c := by unfold c B₀; positivity
  let r := Real.pi / (Fintype.card n * c)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨η, hη, min ε₁ ε₂, by positivity, min (min α₁ τ) (min (τ / η) r),
    by positivity, max ϱ₁ ϱ₂, max ν₁ ν₂, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U₀ H β W hβ hε hreg F w U Q J R D hw E Y
    A₁ f α x₁ B s u V₁ TN ball hα hα₀ hx ht htrA hA hdA hf hfr V Y' div sol
  have hW (l) : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) (htr hy))
  have hpl := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    NeZero.one_le hε₁.le (fun _ _ ↦ le_of_le_min_left hε) hreg
  have hxη := (le_add_of_nonneg_right (norm_nonneg f)).trans ht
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
  obtain ⟨hbranch, hlip⟩ := hh.2 (fun _ _ ↦ 1) (fun _ _ _ _ ↦ one_mem _)
    (fun _ _ _ _ ↦ by simpa using hδ₀)
  obtain ⟨l, hl, hu, hlη, he, hn, rest⟩ := step (le_of_max_le_left hN)
    (le_of_max_le_left hϱ) hg hΩ F W isContourChoice_contourFamily hW (fun l ↦ hU (W l))
    hpl A₁ f α x₁ hα (le_of_le_min_left (le_of_le_min_left hα₀)) hx ht hA hdA hf hfr
    (fun l hl i hi y hy ↦ by
      have h := hbranch l hl i hi y hy
      refine ⟨h.1, hge ?_⟩
      simpa only [OneMemClass.coe_one, (localLog_spec ℂ A).2.1, smul_zero, sub_zero] using h.2)
    (fun l hl m hm ↦ by
      simpa only [OneMemClass.coe_one, (localLog_spec ℂ A).2.1, smul_zero, sub_zero]
        using hlip l hl m hm)
  refine ⟨l, hl, hu, hlη, he, ?_, hn, rest⟩
  refine (mem_iff_of_twistField_eq_gaugeTransform htr hge (Pi.single · 1) W (s l)
    (fun _ ↦ (b.equivFun.symm _).2) A₁ (Y' l) he ?_).mpr htrA
  intro j
  have hw₁ : 1 ≤ w j.site := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
  have hY := (le_mul_of_one_le_left (norm_nonneg _) hw₁).trans (hn j)
  have hX := (le_mul_of_one_le_left (norm_nonneg _) hw₁).trans (hA j)
  have hB : 0 ≤ B := by unfold B; positivity
  have hsize : ‖(Y' l j : A) - (A₁ j : A)‖ ≤ c * α := by
    refine (norm_sub_le _ _).trans ((add_le_add hY hX).trans ?_)
    change _ ≤ (2 * (η + B) + η) * α
    linarith only [hxη, mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl.1) hB]
  have hπ := (le_div_iff₀ (by positivity : 0 < (Fintype.card n : ℝ) * c)).mp
    (le_of_le_min_right (le_of_le_min_right hα₀))
  refine (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)).trans_lt ?_
  rw [← mul_assoc, mul_comm]
  exact hπ.trans_lt (by linarith [Real.pi_pos])

end LatticeGauge.LargeField
