/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeGerm
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSlice

/-!
# Analytic relative gauge fixing near a regular background

The data set is the product of traceless link fields and real projected
forcings. At every sufficiently small point of that set the analytic graph
and existence theorems give the two local inputs to the slice retraction.
This identifies criticality and local minimality on the full retained fibre
with their restrictions to a prescribed divergence.
-/

@[expose] public section

open Filter Topology Finset Matrix Metric
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The traceless relative slice through a small field, for a fixed regular
background and arbitrary depth. The neighbourhood of the data may depend
on the finite system. -/
theorem exists_analyticWithinAt_relativeLandauRetraction_of_regular {𝔤 : Submodule ℝ A}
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
    let u := fun (l : H) (x : X) ↦
      let v := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨v, (htr v.2).1⟩ : selfAdjoint A))
    let C := {y : Y | ∀ e, (y e : A) ∈ 𝔤}
    let T := {f : H | R *ᵥ f = f ∧ star f = f}
    let V := twistField W
    let div := fun y : Y ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let Q' := fun y (i : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i y c.1
    ∃ r > 0, ∀ᶠ t₀ in 𝓝[C ×ˢ T] (0 : Y × H),
    let x := t₀.1
    let f := t₀.2
    let Λ := ball (0 : H) r
    let B := ball (0 : Y) r
    let sol := fun (t : Y × H) (l : H) (y : Y) ↦
      l ∈ Λ ∧ star l = l ∧ y ∈ B ∧ V y = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (u l) (V t.1) ∧ div y = t.2 ∧
      (∀ i ≤ K, ∀ a ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W (u l) (V t.1) i a = 1) ∧ ∀ a ∉ Ω 0, u l a = 1
    ∀ O ∈ 𝓝[C] x,
    ∃ (l : Y × H → H) (r : Y × H → Y),
      AnalyticWithinAt ℝ l (C ×ˢ T) (x, f) ∧ AnalyticWithinAt ℝ r (C ×ˢ T) (x, f) ∧
      (AccPt (x, f) (𝓟 (C ×ˢ T)) → ∃! q : H × Y, sol (x, f) q.1 q.2) ∧
      (∀ᶠ t in 𝓝[C ×ˢ T] (x, f), sol t (l t) (r t) ∧ r t ∈ C ∧
        (div t.1 = t.2 → l t = 0 ∧ r t = t.1) ∧ Q' (r t) = Q' t.1 ∧
        ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) →
        ∀ P, plaquetteAction (Pi.single · 1) τ P (V (r t)) =
          plaquetteAction (Pi.single · 1) τ P (V t.1)) ∧
      (div x = f → l (x, f) = 0 ∧ r (x, f) = x ∧
      ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) → ∀ P,
      let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (V y)
      let s := {y ∈ C | div y = f ∧ y ∈ O}
      let D := {y | Q' y = Q' x}
      (IsCriticalConfiguration id S Q' s (Q' x) x ↔ IsCriticalConfiguration id S Q' C (Q' x) x) ∧
      (IsLocalMinOn S (s ∩ D) x ↔ IsLocalMinOn S (C ∩ D) x)) := by
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := fun _ hy ↦ (htr hy).1
  obtain ⟨p', he, hinter⟩ := exists_tracelessCoordinates_unitaryConj b htr hge p hpb σ hU
  have hpb' (i j) := (he i _ (htr (b j).2)).trans (hpb i j)
  obtain ⟨ν₁, ϱ₁, ε₁, hε₁, graph⟩ :=
    analyticWithinAt_relativeLandauStep_of_regular b h𝔤 p hpb σ hCσ hσ
      ⟨p', hpb', hinter⟩ hL ha (F := contourFamily (ι := ι)) isContourChoice_contourFamily
  obtain ⟨ε₂, hε₂, ϱ₂, ν₂, germ⟩ :=
    exists_analyticWithinAt_normalisedLandauStep_of_regular (ι := ι) b htr hge p hp hpb σ
      hCσ hσ hU hL ha
  refine ⟨min ε₁ ε₂, by positivity, max (max ϱ₁ ϱ₂) (2 * Fintype.card ι * L),
    max ν₁ ν₂, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U₀ D β W hβ hε hreg F J H Y Q R u C T V div Q'
  have hW (l) : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) (htr hy))
  have hu : u 0 = 1 := by
    funext x
    have hx : b.equivFun.symm (fun i ↦ ((0 : H) ⟨(x, i), mem_univ x⟩).re) = 0 :=
      map_zero _
    dsimp only [u]
    rw [hx]
    change selfAdjoint.expUnitary (-(0 : selfAdjoint A)) = 1
    rw [neg_zero, selfAdjoint.expUnitary_zero]
  have hϱ' := le_of_max_le_left hϱ
  obtain ⟨r, hr, hgraph⟩ := graph (le_of_max_le_left hN) (le_of_max_le_left hϱ') hg hΩ W
    D β hW hβ (le_of_le_min_left hε) hreg
  obtain ⟨l, v, hl, hv, hs⟩ := germ (le_of_max_le_right hN) (le_of_max_le_right hϱ') hg hΩ
    U₀ D β hβ (le_of_le_min_right hε) hreg (E := Y × H) Prod.fst Prod.snd
    (fun _ _ _ ↦ 1) analyticAt_fst rfl analyticAt_snd rfl
    (fun _ _ _ _ ↦ ⟨analyticAt_const, rfl⟩) (C ×ˢ T)
    (eventually_nhdsWithin_of_forall fun _ ht ↦
      ⟨ht.1, ht.2.1, ht.2.2, fun _ _ _ _ ↦ one_mem _⟩)
  have h₀ : (0 : Y × H) ∈ C ×ˢ T := ⟨fun _ ↦ 𝔤.zero_mem, mulVec_zero _, star_zero _⟩
  have hs₀ := hs.self_of_nhdsWithin h₀
  let Λ := ball (0 : H) r
  let B := ball (0 : Y) r
  have hl' : ∀ᶠ t in 𝓝[C ×ˢ T] (0 : Y × H), l t ∈ Λ :=
    hs₀.1.continuousWithinAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (l 0), y ∈ Λ from by
      rw [hl]; exact ball_mem_nhds _ hr)
  have hv' : ∀ᶠ t in 𝓝[C ×ˢ T] (0 : Y × H), v t ∈ B :=
    hs₀.2.1.continuousWithinAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (v 0), y ∈ B from by
      rw [hv]; exact ball_mem_nhds _ hr)
  have hx : ∀ᶠ t in 𝓝 (0 : Y × H), t.1 ∈ B :=
    (show Tendsto Prod.fst (𝓝 (0 : Y × H)) (𝓝 (0 : Y)) from continuousAt_fst).eventually
      (show ∀ᶠ y in 𝓝 (0 : Y), y ∈ B from ball_mem_nhds _ hr)
  refine ⟨r, hr, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hgraph.filter_mono nhdsWithin_le_nhds,
    hx.filter_mono nhdsWithin_le_nhds,
    eventually_eventually_nhdsWithin.mpr ((hs.and hl').and hv')] with t ht ht' hb hnear
  intro x f Λ' B' sol O hO
  have hB : B ∈ 𝓝[C] x := mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)
  refine exists_analyticWithinAt_relativeLandauRetraction hg (le_of_max_le_right hϱ)
    isContourChoice_contourFamily W u hu R (fun q ↦ p q.1.2) (fun q ↦ q.1.1)
    C B Λ T (mem_ball_self hr) x ht.1 hB f ht.2 ?_ O hO ?_
  · filter_upwards [hnear] with w hw
    obtain ⟨⟨⟨_, _, hrl, htrv, heq, hd, hn⟩, hll⟩, hvv⟩ := hw
    exact ⟨l w, v w, ⟨hll, hrl, hvv, heq, hd, hn, fun z hz ↦
      (hz (by rw [hΩ]; exact mem_univ _)).elim⟩, htrv⟩
  · exact ht' C B Λ T ht.1 ht.2 (fun _ h ↦ mem_ball_zero_iff.mp h)
      (fun y hy e ↦ (norm_le_pi_norm y e).trans_lt (mem_ball_zero_iff.mp hy))

end LatticeGauge.LargeField
