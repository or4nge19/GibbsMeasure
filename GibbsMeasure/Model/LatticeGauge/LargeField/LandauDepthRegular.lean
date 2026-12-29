/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeRelative
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeUniform
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthBall

/-!
# The relative retraction at regular special unitary backgrounds

The real solution is defined throughout the uniform covariant jet ball.
The closed site ball lies inside the uniqueness ball for the analytic step.
Hence every local solution agrees with the same analytic selection, even at
a boundary point. Fixed points in the interior transfer the variational tests.
-/

@[expose] public section

open Finset Filter Topology Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- Existence and uniqueness throughout the real site ball, with
retained coordinates and action preserved. All thresholds precede the geometry. -/
theorem exists_relativeLandauRetraction_on_jetBall_of_regular {𝔤 : Submodule ℝ A}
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
      (D₀ : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (β : ℝ),
    let W := toUnitaryLevelField U₀
    0 ≤ β → β ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) D₀ L (fun _ ↦ β) (fun _ ↦ β) Ω K Set.univ →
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
    let H := J → ℂ
    let G := FineField ι A L N K
    let d := (Fintype.card ι : ℝ)
    let B := ∑ i, ‖(b i : A)‖
    let v := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    let jet := fun y : G ↦ ‖ofFun (covariantGradScaling (Pi.single · 1) W v
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ v z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (y l : A))‖
    let s := fun (l : H) (x : X) ↦
      let g := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      (⟨g, (htr g.2).1⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let V := twistField W
    let TN := fun y l ↦ towerNormalizerQuotient F W (u l) (V y)
    let div := fun y : G ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let data := fun (y : G) (i : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i y c.1
    ∀ (α : ℝ), 0 < α → α ≤ α₀ →
    let xL := η * α / (4 * d)
    let ball := closedBall (0 : ScaledSup E) α
    let T := {f : H | R *ᵥ f = f ∧ star f = f ∧ ‖ofFun Y f‖ ≤ xL}
    let out := {z : G | ∀ j, ‖(z j : A)‖ ≤ 2 * ((η + B) * α)}
    let sol := fun (B' : Set G) (t : G × H) (l : H) (z : G) ↦
      ofFun E l ∈ ball ∧ star l = l ∧ z ∈ B' ∧ V z = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (u l) (V t.1) ∧ div z = t.2 ∧
      (∀ i ≤ K, ∀ a ∈ levelSites L N K Ω i, TN t.1 l i a = 1) ∧ ∀ a ∉ Ω 0, u l a = 1
    let C := {y : G | ∀ j, (y j : A) ∈ 𝔤}
    let inputs := {y ∈ C | jet y ≤ 2 * xL}
    0 < xL ∧ 2 * ((η + B) * α) < Real.pi ∧ ∃ (l : G × H → H) (r : G × H → G),
    (∀ t ∈ inputs ×ˢ T, sol out t (l t) (r t) ∧ r t ∈ C ∧
      (∀ m z, sol {y | ∀ j, ‖(y j : A)‖ < Real.pi} t m z →
        m = l t ∧ z = r t) ∧
      ‖ofFun E (l t)‖ ≤ (d * jet t.1 + ‖ofFun Y t.2‖) / η ∧
      (∀ j, w j.site * ‖(r t j : A)‖ ≤ 2 * (d * jet t.1 + B * ‖ofFun E (l t)‖)) ∧
      (div t.1 = t.2 → l t = 0 ∧ r t = t.1) ∧ data (r t) = data t.1 ∧
      ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) →
      ∀ P, plaquetteAction (Pi.single · 1) τ P (V (r t)) =
        plaquetteAction (Pi.single · 1) τ P (V t.1)) ∧
    ∀ t ∈ inputs ×ˢ T,
    AnalyticWithinAt ℝ l (inputs ×ˢ T) t ∧ AnalyticWithinAt ℝ r (inputs ×ˢ T) t ∧
    (jet t.1 < 2 * xL → div t.1 = t.2 →
      ∀ O ∈ 𝓝[C] t.1, ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) → ∀ P,
      let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (V y)
      let slice := {y ∈ C | div y = t.2 ∧ y ∈ O}
      let fibre := {y | data y = data t.1}
      (IsCriticalConfiguration id S data slice (data t.1) t.1 ↔
        IsCriticalConfiguration id S data C (data t.1) t.1) ∧
      (IsLocalMinOn S (slice ∩ fibre) t.1 ↔ IsLocalMinOn S (C ∩ fibre) t.1)) := by
  classical
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := fun _ hy ↦ (htr hy).1
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (htr (b j).2).1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨η, hη, δ, hδ, ε₁, hε₁, α₁, hα₁, ϱ₁, ν₁, step⟩ :=
    exists_relativeLandauRetraction (ι := ι) b h𝔤 p hp hpb σ hCσ hσ hreal hL ha
  have hcoord := exists_tracelessCoordinates_unitaryConj b htr hge p hpb σ hU
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, τ, hτ, δ₀, hδ₀, normal⟩ :=
    exists_normalisedLandauStep_specialUnitary_bounds (ι := ι) b htr p hpb σ hcoord hreal hL hδ hη
  obtain ⟨c, hc, ρ, hρ, _, _, ε₃, hε₃, ϱ₃, ν₃, graph⟩ :=
    exists_analyticWithinAt_normalisedLandauStep_uniform (ι := ι) b htr hge p hp hpb σ
      hCσ hσ hU hL ha
  let B₀ := ∑ i, ‖(b i : A)‖
  let r := Real.pi / (2 * (η + B₀) + η)
  have hr : 0 < r := by unfold r B₀; positivity
  refine ⟨η, hη, min (min ε₁ ε₂) ε₃, by positivity,
    min (min α₁ τ) (min (min τ c / η) (min ρ r)),
    by positivity, max (max ϱ₁ ϱ₂) ϱ₃, max (max ν₁ ν₂) ν₃, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U₀ D₀ β W hβ hε hreg F w U Q J R D hw E Y H G d B v jet
    s u V TN div data α hα hα₀ xL ball T out sol C inputs
  have hW (l) : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) (htr hy))
  have hpl := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    NeZero.one_le hε₁.le (fun _ _ ↦ le_of_le_min_left (le_of_le_min_left hε)) hreg
  have hd : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hx : 2 * xL ≤ η * α := by
    unfold xL
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [le_mul_of_one_le_right (mul_pos hη hα).le hd, mul_pos hη hα]
  have hατ : η * α ≤ min τ c := by
    rw [mul_comm]
    exact (le_div_iff₀ hη).mp (le_of_le_min_left (le_of_le_min_right hα₀))
  have hy (y : G) (j : LatticeLink X ι) :
      w j.site * ‖(y j : A)‖ ≤ jet y :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr (NeZero.pos L)) (le_max_left _ _))
      (norm_nonneg _)).trans
        (weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W (w := v)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (w' := fun z ↦ v z.1 ^ 2) (fun _ ↦ sq_nonneg _) (fun j ↦ (y j : A)) j)
  have hstep := step (le_of_max_le_left (le_of_max_le_left hN))
    (le_of_max_le_left (le_of_max_le_left hϱ)) hg hΩ F W isContourChoice_contourFamily hW
    (fun l ↦ hU (W l)) hpl α hα (le_of_le_min_left (le_of_le_min_left hα₀)) C
  obtain ⟨hxL, l, z, hs, ht⟩ := hstep (by
    intro y h
    let Z : LatticeLink X ι → tracelessSelfAdjoint n := fun j ↦ ⟨y j, htr (h.1 j)⟩
    let V₀ : LevelField ι n L N K := fun j ↦ Matrix.specialUnitaryGroup.expTracelessPart
      (Matrix.tracelessToSelfAdjoint n (Z j)) * U₀ j
    have heq : toUnitaryLevelField V₀ = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘
          (1 : X → SU)) (V y) := by
      rw [show Matrix.specialUnitaryGroup.toUnitary ∘ (1 : X → SU) = 1 from
        funext fun _ ↦ map_one _, gaugeTransform_one]
      exact toUnitaryLevelField_expTracelessPart_mul U₀ Z
    have hh := normal (le_of_max_le_right (le_of_max_le_left hN))
      (le_of_max_le_right (le_of_max_le_left hϱ)) hg hΩ D₀ β U₀ V₀ W y 1 α hβ
      (le_of_le_min_right (le_of_le_min_left hε)) rfl hreg heq hW
      (fun j ↦ (hy y j).trans (h.2.trans (hx.trans (le_of_le_min_left hατ))))
      (le_of_le_min_right (le_of_le_min_left hα₀))
    obtain ⟨hbranch, hlip⟩ := hh.2 (fun _ _ ↦ 1) (fun _ _ _ _ ↦ one_mem _)
      (fun _ _ _ _ ↦ by simpa using hδ₀)
    refine ⟨?_, ?_⟩
    · intro m hm i hi a ha'
      have h := hbranch m hm i hi a ha'
      refine ⟨h.1, hge ?_⟩
      simpa only [OneMemClass.coe_one, (localLog_spec ℂ A).2.1, smul_zero, sub_zero] using h.2
    · intro l hl m hm
      simpa only [OneMemClass.coe_one, (localLog_spec ℂ A).2.1, smul_zero, sub_zero]
        using hlip l hl m hm)
  have hπ : 2 * ((η + B) * α) < Real.pi := by
    have hh := (le_div_iff₀ (by unfold B₀; positivity : 0 < 2 * (η + B₀) + η)).mp
      (le_of_le_min_right (le_of_le_min_right (le_of_le_min_right hα₀)))
    change 2 * ((η + B₀) * α) < Real.pi
    linarith only [hh, mul_pos hη hα]
  have hαρ : α ≤ ρ := le_of_le_min_left (le_of_le_min_right (le_of_le_min_right hα₀))
  obtain ⟨m, y, hgph⟩ := graph (le_of_max_le_right hN) (le_of_max_le_right hϱ) hg hΩ
    U₀ D₀ β hβ (le_of_le_min_right hε) hreg (Prod.fst : G × H → G) Prod.snd
    (fun _ _ _ ↦ 1) (fun q ↦ d * jet q.1) (fun _ ↦ 0) (inputs ×ˢ T) (by
      intro q hq
      refine ⟨mul_nonneg hd'.le (norm_nonneg _), le_rfl, ?_, hq.1.1, fun j ↦
        (hy _ j).trans (le_mul_of_one_le_left (norm_nonneg _) hd),
        norm_backgroundDivergence_le_covariantGradScaling_linkLayer
          (Pi.single · 1) W q.1 (L := L) K Ω, hq.2.1, hq.2.2.1,
        fun _ _ _ _ ↦ one_mem _, fun _ _ _ _ ↦ by simp⟩
      have hx' : xL * (4 * d) = η * α := div_mul_cancel₀ _ (by positivity)
      change d * jet q.1 + 0 + ‖ofFun Y q.2‖ ≤ c
      linarith only [hx', hxL.le, mul_le_mul_of_nonneg_left hq.1.2 hd'.le,
        hq.2.2.2, le_mul_of_one_le_left hxL.le hd, le_of_le_min_right hατ])
  have agree (q : G × H) (hq : q ∈ inputs ×ˢ T) (m' : H) (y' : G)
      (hs' : sol out q m' y') : m' = m q ∧ y' = y q := by
    obtain ⟨hl, hstar, hout, hv, heq, hn, -⟩ := hs'
    obtain ⟨-, hu, -, hy', -⟩ := hgph q hq
    let arg := fun (l : H) j ↦ Unitary.argSelfAdjoint
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u l) (V q.1) j * (W j)⁻¹)
    have harg : arg m' = y' := by
      funext j
      unfold arg
      rw [← hv, show V = twistField W from rfl, twistField, mul_inv_cancel_right]
      exact argSelfAdjoint_expUnitary (x := y' j) ((hout j).trans_lt hπ)
    have hm : m' = m q := congrArg toFun (hu (ofFun E m')
      ⟨closedBall_subset_closedBall hαρ hl, hstar, hn, by
        change div (arg m') = q.2
        rwa [harg]⟩)
    exact ⟨hm, harg.symm.trans ((congrArg arg hm).trans hy'.symm)⟩
  refine ⟨hxL, hπ, l, z, ?_, ?_⟩
  · intro t h
    obtain ⟨hsol, rest⟩ := hs t h
    refine ⟨hsol, ?_, rest⟩
    rw [(agree t h _ _ hsol).2]
    exact (hgph t h).2.2.2.2.1
  intro t h
  have hN16 (m' : G × H → H) (y' : G × H → G)
      (hm : ∀ᶠ q in 𝓝[inputs ×ˢ T] t, sol out q (m' q) (y' q)) :
      AnalyticWithinAt ℝ m' (inputs ×ˢ T) t ∧ AnalyticWithinAt ℝ y' (inputs ×ˢ T) t := by
    obtain ⟨-, -, -, -, -, -, -, han⟩ := hgph t h
    obtain ⟨ha, hb⟩ := han analyticAt_fst analyticAt_snd (fun _ _ _ _ ↦ analyticAt_const)
    have he : ∀ᶠ q in 𝓝[inputs ×ˢ T] t, m' q = m q ∧ y' q = y q := by
      filter_upwards [self_mem_nhdsWithin, hm] with q hq hs' using agree q hq _ _ hs'
    have hc := he.self_of_nhdsWithin h
    exact ⟨ha.congr_of_eventuallyEq (he.mono fun _ h ↦ h.1) hc.1,
      hb.congr_of_eventuallyEq (he.mono fun _ h ↦ h.2) hc.2⟩
  obtain ⟨hl, hz, hvar⟩ := ht t h hN16
  refine ⟨hl, hz, fun hi heq ↦ hvar hi heq ?_⟩
  filter_upwards [eventually_mem_iff_of_twistField_eq_gaugeTransform htr hge (Pi.single · 1)
    W t.1] with q hq hq' g hgm he'
  exact (hq g hgm he').mpr hq'

end LatticeGauge.LargeField
