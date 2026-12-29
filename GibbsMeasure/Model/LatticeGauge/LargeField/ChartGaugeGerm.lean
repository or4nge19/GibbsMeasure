/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeUniform
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSlice

/-!
# Analytic solutions with a moving normaliser target

The data can be analytic functions of any complete real parameter space.
Only the pullback of the uniform ball to the parameter space needs to shrink.
The bounds on the data may be discontinuous, so we take them to vanish at zero.
-/

@[expose] public section

open Filter Topology Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- Joint analytic dependence of a real, traceless solution near the
background. The background threshold is uniform. The analytic neighbourhood
can depend on the geometry and the parametrisation. -/
theorem exists_analyticWithinAt_normalisedLandauStep_of_regular {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ε > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U₀ : LevelField ι n L N K)
      (D : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (β : ℝ),
    let W := toUnitaryLevelField U₀
    0 ≤ β → β ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) D L (fun _ ↦ β) (fun _ ↦ β) Ω K Set.univ →
    let F := contourFamily (ι := ι)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let H := J → ℂ
    let Y := FineField ι A L N K
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q a
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (Z : E → Y) (f : E → H)
      (R₀ : E → (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A),
    let s := fun (y : H) x ↦
      let v := b.equivFun.symm (fun i ↦ (y ⟨(x, i), mem_univ x⟩).re)
      (⟨v, (htr v.2).1⟩ : selfAdjoint A)
    let u := fun y x ↦ selfAdjoint.expUnitary (-s y x)
    AnalyticAt ℝ Z 0 → Z 0 = 0 → AnalyticAt ℝ f 0 → f 0 = 0 →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun x ↦ (R₀ x i z : A)) 0 ∧ R₀ 0 i z = 1) →
    ∀ S : Set E,
    (∀ᶠ x in 𝓝[S] 0, (∀ e, (Z x e : A) ∈ 𝔤) ∧ R *ᵥ f x = f x ∧ star (f x) = f x ∧
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        R₀ x i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) →
    ∃ (l : E → H) (V : E → Y), l 0 = 0 ∧ V 0 = 0 ∧
      ∀ᶠ x in 𝓝[S] 0, AnalyticWithinAt ℝ l S x ∧ AnalyticWithinAt ℝ V S x ∧
        star (l x) = l x ∧ (∀ e, (V x e : A) ∈ 𝔤) ∧
        twistField W (V x) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u (l x)) (twistField W (Z x)) ∧
        R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (V x) q.1.1)) = f x ∧
        ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
          towerNormalizerQuotient F W (u (l x)) (twistField W (Z x)) i z = R₀ x i z := by
  classical
  obtain ⟨c, hc, _, _, _, _, ε, hε', ϱ₀, ν, run⟩ :=
    exists_analyticWithinAt_normalisedLandauStep_uniform (ι := ι) b htr hge p hp hpb σ
      hCσ hσ hU hL ha
  refine ⟨ε, hε', ϱ₀, ν, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U₀ D β W hβ hε hreg F J H Y Q R E _ _ _
    Z f R₀ s u hZ hZ₀ hf hf₀ hR S Hadm
  let w := layerScale L K Ω
  let G : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
    (fun q ↦ w q.1.1) (fun _ ↦ layerScale_pos (NeZero.pos L) _) 2 0 (fun _ ↦ le_rfl) 0 0
  let r := c / 3
  have hr : 0 < r := by unfold r; positivity
  have small {g : E → A} (hc : ContinuousAt g 0)
      (hz : g 0 = 0) (c : ℝ) : ∀ᶠ x in 𝓝 (0 : E), c * ‖g x‖ ≤ r :=
    ((continuousAt_const.mul hc.norm).eventually
      (gt_mem_nhds (by simpa [hz] using hr))).mono fun _ h ↦ le_of_lt h
  have hlink : ∀ᶠ x in 𝓝 (0 : E), ∀ e : LatticeLink X ι, w e.site * ‖(Z x e : A)‖ ≤ r := by
    refine eventually_all.mpr fun e ↦ ?_
    exact small (g := fun x ↦ (Z x e : A))
      (((coordL A e).continuous.continuousAt).comp hZ.continuousAt)
      (by rw [hZ₀]; rfl) _
  have hzero (e) : ((0 : Y) e : A) = 0 := rfl
  have hd : ∀ᶠ x in 𝓝 (0 : E), ∀ z, w z ^ 2 *
      ‖backgroundDivergence (Pi.single · 1) W (Z x) z‖ ≤ r := by
    refine eventually_all.mpr fun z ↦ small (g := fun x ↦
      backgroundDivergence (Pi.single · 1) W (Z x) z) ?_ ?_ _
    · exact (analyticAt_backgroundDivergence (Pi.single · 1) W hZ z).continuousAt
    · simp [hZ₀, backgroundDivergence_apply, hzero]
  have hforce : ∀ᶠ x in 𝓝 (0 : E), ‖ofFun G (f x)‖ ≤ r := by
    have hc : ContinuousAt (fun x ↦ ofFun G (f x)) 0 :=
      (ScaledSup.equiv G).symm.continuous.continuousAt.comp hf.continuousAt
    have hz : ofFun G (f 0) = 0 := by rw [hf₀]; rfl
    exact (hc.norm.eventually (gt_mem_nhds (by simpa only [hz, norm_zero] using hr))).mono
      fun _ h ↦ le_of_lt h
  have htarg : ∀ᶠ x in 𝓝 (0 : E), ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      ‖(R₀ x i z : A) - 1‖ ≤ r := by
    refine (eventually_all_finite (Set.finite_Iic K)).mpr fun i hi ↦
      (eventually_all_finset _).mpr fun z hz ↦ ?_
    obtain ⟨hc, hz'⟩ := hR i hi z hz
    simpa only [one_mul] using small (g := fun x ↦ (R₀ x i z : A) - 1)
      (hc.continuousAt.sub continuousAt_const) (by simp [hz']) 1
  let d := fun x : E ↦ if x = 0 then 0 else r
  let T := {x | d x + d x + ‖ofFun G (f x)‖ ≤ c ∧
    (∀ e, (Z x e : A) ∈ 𝔤) ∧ (∀ e, w e.site * ‖(Z x e : A)‖ ≤ d x) ∧
    (∀ z, w z ^ 2 * ‖backgroundDivergence (Pi.single · 1) W (Z x) z‖ ≤ d x) ∧
    R *ᵥ f x = f x ∧ star (f x) = f x ∧
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      R₀ x i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) ∧
    ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, ‖(R₀ x i z : A) - 1‖ ≤ d x}
  have hz : ofFun G (f 0) = 0 := by rw [hf₀]; rfl
  have h₀ : (0 : E) ∈ T := by
    refine ⟨by simpa [d, hz] using hc.le, fun e ↦ ?_, fun e ↦ ?_, fun z ↦ ?_,
      by rw [hf₀, mulVec_zero], by rw [hf₀, star_zero], ?_, ?_⟩
    · rw [hZ₀]
      exact 𝔤.zero_mem
    · simp [d, hZ₀, hzero]
    · simp [d, hZ₀, backgroundDivergence_apply, hzero]
    · intro i hi z hz'
      exact ⟨1, (map_one _).trans (hR i hi z hz').2.symm⟩
    · intro i hi z hz'
      simp [d, (hR i hi z hz').2]
  have hT : ∀ᶠ x in 𝓝[S] 0, x ∈ T := by
    filter_upwards [Hadm, hlink.filter_mono nhdsWithin_le_nhds,
      hd.filter_mono nhdsWithin_le_nhds, hforce.filter_mono nhdsWithin_le_nhds,
      htarg.filter_mono nhdsWithin_le_nhds] with x hx h₁ h₂ h₃ h₄
    by_cases h : x = 0
    · exact h.symm ▸ h₀
    have he : d x = r := ite_eq_right h
    refine ⟨?_, hx.1, he.symm ▸ h₁, he.symm ▸ h₂, hx.2.1, hx.2.2.1, hx.2.2.2, he.symm ▸ h₄⟩
    rw [he]
    unfold r at h₃ ⊢
    linarith only [h₃]
  have hd' (x) : 0 ≤ d x := by unfold d; split <;> first | exact hr.le | exact le_rfl
  obtain ⟨l, V, hs⟩ := run hN hϱ hg hΩ U₀ D β hβ hε hreg Z f R₀ d d T
    (fun x hx ↦ ⟨hd' x, hd' x, hx⟩)
  obtain ⟨_, _, hbound, _, _, _, hn, _⟩ := hs 0 h₀
  have hz' (G' : ScaledSupData ℂ J Empty ℂ) : ofFun G' (f 0) = 0 := by rw [hf₀]; rfl
  simp only [d, ite_true, hz', norm_zero, mul_zero, add_zero, zero_div] at hbound
  have hl := norm_le_zero_iff.mp hbound
  refine ⟨l, V, congrArg toFun hl, ?_, ?_⟩
  · funext j
    have h := hn j
    rw [hl, norm_zero, mul_zero, add_zero, show d 0 = 0 from ite_eq_left rfl, mul_zero] at h
    exact Subtype.ext (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h
      (layerScale_pos (NeZero.pos L) _)))
  have ht : ∀ᶠ x in 𝓝 (0 : E), ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun d ↦ (R₀ d i z : A)) x :=
    (eventually_all_finite (Set.finite_Iic K)).mpr fun i hi ↦
      (eventually_all_finset _).mpr fun z hz' ↦ (hR i hi z hz').1.eventually_analyticAt
  filter_upwards [hT, eventually_eventually_nhdsWithin.mpr hT,
    hZ.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, ht.filter_mono nhdsWithin_le_nhds]
      with x hx hm h₁ h₂ h₃
  obtain ⟨⟨_, hr', hq, hv⟩, _, _, he, htr, hw, _, han⟩ := hs x hx
  obtain ⟨hl', hV'⟩ := han h₁ h₂ h₃
  refine ⟨hl'.mono_of_mem_nhdsWithin hm, hV'.mono_of_mem_nhdsWithin hm, hr', htr, hw, ?_, hq⟩
  rw [he]
  exact hv

end LatticeGauge.LargeField
