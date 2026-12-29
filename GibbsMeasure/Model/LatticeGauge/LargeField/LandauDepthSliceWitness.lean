/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSlice
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianZeroStep

/-!
# The relative Landau retraction on every zero-depth domain

The Dirichlet site projection vanishes. The relative condition fixes the
gauge on the root and the boundary condition fixes its complement. This
tests the two solution equations and the analytic graph hypothesis together
on the entire principal ball, for any background and any admissible class.
-/

@[expose] public section

open Finset Filter Topology Matrix Metric

namespace LatticeGauge

/-- The twist chart separates fields in the open principal ball. -/
theorem injOn_twistField {X ι A : Type*} [Fintype X] [Fintype ι] [CStarAlgebra A]
    (W : LatticeLink X ι → unitary A) :
    Set.InjOn (twistField W) (ball 0 Real.pi) := by
  intro y hy z hz he
  funext a
  have hh : selfAdjoint.expUnitary (y a) = selfAdjoint.expUnitary (z a) :=
    mul_right_cancel (show selfAdjoint.expUnitary (y a) * W a =
      selfAdjoint.expUnitary (z a) * W a from congrFun he a)
  have hy' := (norm_le_pi_norm y a).trans_lt (mem_ball_zero_iff.mp hy)
  have hz' := (norm_le_pi_norm z a).trans_lt (mem_ball_zero_iff.mp hz)
  rw [← argSelfAdjoint_expUnitary hy', hh, argSelfAdjoint_expUnitary hz']

/-- info:
'LatticeGauge.injOn_twistField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.injOn_twistField

namespace LargeField

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [Fintype κ] [DecidableEq κ] {L N M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N 0))}

local notation "X" => ι → ZMod (towerSize L N 0)
local notation "Y" => FineField ι A L N 0
local notation "J" => {q : X × κ // Prod.fst q ∈ Ω 0}
local notation "E" => EuclideanSpace ℂ κ

/-- At depth zero the retraction fixes all fields in the principal ball on every
support. In particular no lower bound on the torus size or full root is needed. -/
theorem exists_analyticWithinAt_relativeLandauRetraction_zero_witness
    (hΩ : IsDomainSequence L N 0 M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W : LatticeLink X ι → unitary A) {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (U : LatticeLink X ι → unitary (E →L[ℂ] E)) {a : ℝ} (ha : 0 < a)
    (C : Set Y) (x : Y) (hx : x ∈ C) (hπ : ‖x‖ < Real.pi) (O : Set Y) (hO : O ∈ 𝓝[C] x) :
    let R := multiscaleLandauProjection (Ω 0) L 0 Ω U 1 a
    let div := fun y : Y ↦ R *ᵥ fun q : J ↦
      p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let Q := fun y (i : Fin 1) (c : ↥(retainedBonds L N 0 Ω i)) ↦
      towerNewCoord F W i y c.1
    let D := {y | Q y = Q x}
    (∀ y, div y = 0) ∧
    ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) → ∀ P,
    let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (twistField W y)
    (IsCriticalConfiguration id S Q (C ∩ O) (Q x) x ↔ IsCriticalConfiguration id S Q C (Q x) x) ∧
    (IsLocalMinOn S ((C ∩ O) ∩ D) x ↔ IsLocalMinOn S (C ∩ D) x) := by
  intro R div Q D
  have hd (y) : div y = 0 := by
    unfold div R
    rw [multiscaleLandauProjection_zero L Ω _ U ha, zero_mulVec]
  let s := fun (l : J → ℂ) (z : X) ↦
    if hz : z ∈ Ω 0 then
      let v := b.equivFun.symm (fun i ↦ (l ⟨(z, i), hz⟩).re)
      (⟨v, h𝔤 v.2⟩ : selfAdjoint A)
    else 0
  let u := fun l z ↦ selfAdjoint.expUnitary (-s l z)
  have hs₀ (z) : s 0 z = 0 := by
    unfold s
    split
    · apply Subtype.ext
      simp
    · rfl
  have hu : u 0 = 1 := by funext z; simp [u, hs₀]
  let Λ := {l | ∀ z, ‖s l z‖ < Real.pi}
  have hΛ : 0 ∈ Λ := fun z ↦ by rw [hs₀, norm_zero]; exact Real.pi_pos
  let B : Set Y := ball 0 Real.pi
  have hB : B ∈ 𝓝[C] x := mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hπ))
  let T : Set (J → ℂ) := {0}
  have key (l : J → ℂ) (hl : l ∈ Λ) (hr : star l = l)
      (hn : ∀ z ∈ levelSites L N 0 Ω 0, u l z = 1) : l = 0 := by
    funext q
    obtain ⟨⟨z, i⟩, hz⟩ := q
    have hm := mem_levelSites_towerIndex_iff hΩ le_rfl z
    rw [towerIndex_self] at hm
    have he := hn z (hm.mpr ⟨hz, Nat.eq_zero_of_le_zero (layer_le 0 Ω z)⟩)
    have h := argSelfAdjoint_expUnitary (x := -s l z) (by rw [norm_neg]; exact hl z)
    change selfAdjoint.expUnitary (-s l z) = 1 at he
    rw [he, Unitary.argSelfAdjoint_one] at h
    have hs : s l z = 0 := neg_eq_zero.mp h.symm
    unfold s at hs
    rw [dite_eq_left hz] at hs
    have hy : b.equivFun.symm (fun j ↦ (l ⟨(z, j), hz⟩).re) = 0 :=
      Subtype.ext (congrArg (fun v : selfAdjoint A ↦ (v : A)) hs)
    have h₁ := congrFun (b.equivFun.symm.map_eq_zero_iff.mp hy) i
    have h₂ := congrArg Complex.im (congrFun hr ⟨(z, i), hz⟩)
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_im] at h₂
    exact Complex.ext h₁ (by change (l ⟨(z, i), hz⟩).im = 0; linarith)
  have near : ∀ᶠ t in 𝓝[C ×ˢ T] (x, 0), t.1 ∈ B ∧ t.1 ∈ C ∧ t.2 = 0 := by
    have hp : Tendsto Prod.fst (𝓝[C ×ˢ T] (x, 0)) (𝓝[C] x) :=
      continuousAt_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ ht ↦ ht.1)
    filter_upwards [hp.eventually (show ∀ᶠ y in 𝓝[C] x, y ∈ B from hB),
      self_mem_nhdsWithin] with t hb ht using ⟨hb, ht.1, ht.2⟩
  have uniq (v : Y) (hv : v ∈ B) (l : J → ℂ) (y : Y) (hl : l ∈ Λ) (hr : star l = l)
      (hy : y ∈ B)
      (he : twistField W y = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u l) (twistField W v))
      (hn : ∀ z ∈ levelSites L N 0 Ω 0,
        towerNormalizerQuotient F W (u l) (twistField W v) 0 z = 1) : l = 0 ∧ y = v := by
    have h := key l hl hr fun z hz ↦ by
      simpa only [towerNormalizerQuotient_self] using hn z hz
    rw [h, hu, gaugeTransform_one] at he
    exact ⟨h, injOn_twistField W hy hv he⟩
  have H := exists_analyticWithinAt_relativeLandauRetraction hΩ hϱ hF W u hu R
    (fun q ↦ p q.1.2) (fun q ↦ q.1.1) C B Λ T hΛ x hx hB 0 rfl
  refine ⟨hd, ?_⟩
  refine (H ?_ O hO ?_).elim ?_
  · filter_upwards [near] with t ht
    refine ⟨0, t.1, ⟨hΛ, star_zero _, ht.1, ?_,
      (hd t.1).trans ht.2.2.symm, ?_, ?_⟩, ht.2.1⟩
    · rw [hu, gaugeTransform_one]
    · intro i hi z _
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rw [towerNormalizerQuotient_self]
      exact congrFun hu z
    · exact fun z _ ↦ congrFun hu z
  · intro l r h
    have he : ∀ᶠ t in 𝓝[C ×ˢ T] (x, 0), l t = 0 ∧ r t = t.1 := by
      filter_upwards [near, h] with t ht hh
      obtain ⟨hl, hr, hy, he, -, hn, -⟩ := hh
      exact uniq _ ht.1 _ _ hl hr hy he (hn 0 le_rfl)
    have h₀ := he.self_of_nhdsWithin (show (x, 0) ∈ C ×ˢ T from ⟨hx, rfl⟩)
    exact ⟨analyticWithinAt_const.congr_of_eventuallyEq (he.mono fun _ h ↦ h.1) h₀.1,
      analyticWithinAt_fst.congr_of_eventuallyEq (he.mono fun _ h ↦ h.2) h₀.2⟩
  · rintro l ⟨r, -, -, -, -, H⟩ τ hτ P
    have h : {y ∈ C | div y = 0 ∧ y ∈ O} = C ∩ O := by
      ext y
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hd y, h.2⟩⟩
    have H' := (H (hd x)).2.2 τ hτ P
    change (IsCriticalConfiguration _ _ Q {y ∈ C | div y = 0 ∧ y ∈ O} _ _ ↔ _) ∧
      (IsLocalMinOn _ ({y ∈ C | div y = 0 ∧ y ∈ O} ∩ D) _ ↔ _) at H'
    rw [h] at H'
    exact H'

/-- info:
'LatticeGauge.LargeField.exists_analyticWithinAt_relativeLandauRetraction_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_analyticWithinAt_relativeLandauRetraction_zero_witness

end LargeField

end LatticeGauge
