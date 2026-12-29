/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRetraction
public import GibbsMeasure.Model.LatticeGauge.BackgroundGauge
public import GibbsMeasure.Mathlib.Topology.Separation.ContinuousSelection

/-!
# Retraction onto a prescribed projected divergence

For the relative normaliser equation the identity gauge solves the problem
on the slice. We select this solution wherever it applies. Analyticity of all local
selections forces uniqueness at every accumulation point of the data.
The analytic dependence hypothesis concerns the two equations of the gauge
step. The retained coordinates and the action are consequences. The class
can restrict the real colours and the domain can have an exterior.
-/

@[expose] public section

open Finset Filter Topology Matrix

namespace LatticeGauge.LargeField

variable {ι A J : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype J]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "X" => ι → ZMod (towerSize L N K)
local notation "Y" => FineField ι A L N K
local notation "H" => J → ℂ

/-- The gauge step with trivial relative target gives a joint analytic selection
and a retraction for each fixed forcing. The link chart and site ball are kept
separate. Only the germ of the graph at the point under test is needed. -/
theorem exists_analyticWithinAt_relativeLandauRetraction
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W : LatticeLink X ι → unitary A) (u : H → X → unitary A) (hu : u 0 = 1)
    (R : Matrix J J ℂ) (p : J → A →L[ℂ] ℂ) (z : J → X)
    (C B : Set Y) (Λ T : Set H) (hΛ : 0 ∈ Λ)
    (x : Y) (hx : x ∈ C) (hB : B ∈ 𝓝[C] x) (f : H) (hf : f ∈ T) :
    let V := twistField W
    let div := fun y : Y ↦ R *ᵥ fun q ↦ p q (backgroundDivergence (Pi.single · 1) W y (z q))
    let Q := fun y (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i y b.1
    let sol := fun (t : Y × H) (l : H) (y : Y) ↦
      l ∈ Λ ∧ star l = l ∧ y ∈ B ∧ V y = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (u l) (V t.1) ∧ div y = t.2 ∧
      (∀ i ≤ K, ∀ a ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W (u l) (V t.1) i a = 1) ∧ ∀ a ∉ Ω 0, u l a = 1
    (∀ᶠ t in 𝓝[C ×ˢ T] (x, f), ∃ l y, sol t l y ∧ y ∈ C) →
    ∀ O ∈ 𝓝[C] x,
    (∀ (l : Y × H → H) (r : Y × H → Y),
      (∀ᶠ t in 𝓝[C ×ˢ T] (x, f), sol t (l t) (r t)) →
      AnalyticWithinAt ℝ l (C ×ˢ T) (x, f) ∧ AnalyticWithinAt ℝ r (C ×ˢ T) (x, f)) →
    ∃ (l : Y × H → H) (r : Y × H → Y),
      AnalyticWithinAt ℝ l (C ×ˢ T) (x, f) ∧ AnalyticWithinAt ℝ r (C ×ˢ T) (x, f) ∧
      (AccPt (x, f) (𝓟 (C ×ˢ T)) → ∃! q : H × Y, sol (x, f) q.1 q.2) ∧
      (∀ᶠ t in 𝓝[C ×ˢ T] (x, f), sol t (l t) (r t) ∧ r t ∈ C ∧
        (div t.1 = t.2 → l t = 0 ∧ r t = t.1) ∧ Q (r t) = Q t.1 ∧
        ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) →
        ∀ P, plaquetteAction (Pi.single · 1) τ P (V (r t)) =
          plaquetteAction (Pi.single · 1) τ P (V t.1)) ∧
      (div x = f → l (x, f) = 0 ∧ r (x, f) = x ∧
      ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) → ∀ P,
      let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (V y)
      let s := {y ∈ C | div y = f ∧ y ∈ O}
      let D := {y | Q y = Q x}
      (IsCriticalConfiguration id S Q s (Q x) x ↔ IsCriticalConfiguration id S Q C (Q x) x) ∧
      (IsLocalMinOn S (s ∩ D) x ↔ IsLocalMinOn S (C ∩ D) x)) := by
  classical
  intro V div Q sol hstep O hO hN16
  let G := fun t ↦ ∃ q : H × Y, sol t q.1 q.2 ∧ q.2 ∈ C
  let g (t : Y × H) := if div t.1 = t.2 then (0, t.1)
    else if h : G t then h.choose else (0, x)
  let l := fun t ↦ (g t).1
  let r := fun t ↦ (g t).2
  have fix (t : Y × H) (h : div t.1 = t.2) : l t = 0 ∧ r t = t.1 := by
    simp [l, r, g, h]
  have hb : ∀ᶠ t in 𝓝[C ×ˢ T] (x, f), t.1 ∈ B := by
    have hp : Tendsto Prod.fst (𝓝[C ×ˢ T] (x, f)) (𝓝[C] x) :=
      continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ ht ↦ ht.1)
    exact hp.eventually (show ∀ᶠ y in 𝓝[C] x, y ∈ B from hB)
  have hsol : ∀ᶠ t in 𝓝[C ×ˢ T] (x, f), sol t (l t) (r t) ∧ r t ∈ C := by
    filter_upwards [hstep, hb, self_mem_nhdsWithin] with t ht htB htC
    by_cases he : div t.1 = t.2
    · rw [(fix t he).1, (fix t he).2]
      refine ⟨⟨hΛ, star_zero _, htB, by rw [hu, gaugeTransform_one], he, ?_, ?_⟩, htC.1⟩
      · intro i hi a _
        rw [hu, towerNormalizerQuotient, gaugeTransform_one, Pi.mul_apply, Pi.mul_apply,
          Pi.inv_apply, levelGaugeN_eq _ hi, Pi.one_apply, mul_one, inv_mul_cancel]
      · simp [hu]
    · obtain ⟨m, y, hm⟩ := ht
      have h : G t := ⟨(m, y), hm⟩
      dsimp only [l, r, g]
      rw [ite_eq_right he, dite_eq_left h]
      exact h.choose_spec
  have hs := hsol.mono fun _ h ↦ h.1
  have hc := hsol.mono fun _ h ↦ h.2
  obtain ⟨hl, hr⟩ := hN16 l r hs
  refine ⟨l, r, hl, hr, ?_, ?_, ?_⟩
  · intro ha
    refine ha.existsUnique_of_continuousWithinAt_selection
      (R := fun t (q : H × Y) ↦ sol t q.1 q.2)
      (f := g) ⟨hx, hf⟩ hs ?_
    intro k he hcentre
    have hk : ∀ᶠ t in 𝓝[C ×ˢ T] (x, f), sol t (k t).1 (k t).2 := by
      filter_upwards [hs] with t ht
      by_cases h : t = (x, f)
      · exact h ▸ hcentre
      · rw [he t h]
        exact ht
    obtain ⟨h₁, h₂⟩ := hN16 (fun t ↦ (k t).1) (fun t ↦ (k t).2) hk
    exact (h₁.prod h₂).continuousWithinAt
  · filter_upwards [hs, hc] with t ht htC
    refine ⟨ht, htC, fix t, ?_, ?_⟩
    · obtain ⟨-, -, -, he, -, hn, ho⟩ := ht
      funext i b
      have ha := towerNewAverage_gaugeTransform_eq_of_relative_normalizer F W hΩ hϱ hF
        (u (l t)) (V t.1) hn (levelGaugeN_eq_one_of_exterior hΩ _ ho) i b
      rw [← he] at ha
      exact congrArg (fun v ↦ Unitary.argSelfAdjoint (v * (levelFieldN A L N K W i b.1)⁻¹)) ha
    · intro τ hτ P
      rw [ht.2.2.2.1, plaquetteAction_gaugeTransform_of_trace _ τ hτ]
  · intro hdiv
    obtain ⟨hl₀, hr₀⟩ := fix (x, f) hdiv
    refine ⟨hl₀, hr₀, ?_⟩
    intro τ hτ P S s D
    let j := fun y : Y ↦ (y, f)
    have hj : AnalyticWithinAt ℝ j C x := analyticWithinAt_id.prod analyticWithinAt_const
    have hjC : Set.MapsTo j C (C ×ˢ T) := fun _ hy ↦ ⟨hy, hf⟩
    have hd := (hr.comp (f := j) hj hjC).differentiableWithinAt
    have hjd := hj.differentiableWithinAt
    rw [Set.insert_eq_of_mem hx] at hd hjd
    apply isCriticalConfiguration_iff_of_relative_normaliser_on hΩ hϱ hF W τ hτ P id
      C s (fun _ hy ↦ hy.1) x hx (r ∘ j) hr₀ (hd.mono Set.inter_subset_left)
    have ht : Tendsto j (𝓝[C] x) (𝓝[C ×ˢ T] (x, f)) :=
      hjd.continuousWithinAt.tendsto_nhdsWithin hjC
    have hnear : ∀ᶠ y in 𝓝[C] x, (r ∘ j) y ∈ O := by
      have ht' : Tendsto (r ∘ j) (𝓝[C] x) (𝓝 (r (x, f))) := hd.continuousWithinAt
      rw [hr₀] at ht'
      have htC : Tendsto (r ∘ j) (𝓝[C] x) (𝓝[C] x) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht', ht.eventually hc⟩
      exact htC.eventually (show ∀ᶠ y in 𝓝[C] x, y ∈ O from hO)
    apply Filter.Eventually.filter_mono (nhdsWithin_mono _ Set.inter_subset_left)
    filter_upwards [ht.eventually hs, ht.eventually hc, hnear] with y hy hyC he
    exact ⟨⟨hyC, hy.2.2.2.2.1, he⟩, u (l (j y)), hy.2.2.2.1, hy.2.2.2.2.2⟩

end LatticeGauge.LargeField
