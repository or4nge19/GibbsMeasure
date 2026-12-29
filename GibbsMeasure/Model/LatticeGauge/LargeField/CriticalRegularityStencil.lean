/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHStencil
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularity
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette

/-!
# From site estimates to the regularity step

One local gauge at each site suffices for the link and plaquette clauses. At small old
caps the monotonicity of the class also handles zero and negative caps.
-/

@[expose] public section

namespace LatticeGauge

open Multiscale

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

local notation "X" => ι → ZMod (towerSize L N K)
local notation "E" => LatticeLink (X) ι
local notation "e" => (fun μ ↦ (Pi.single μ 1 : X))

/-- The two-step stencil supports both observations, with the layer spacing taken
at the original link or plaquette. -/
theorem mem_domainRegularSet_max_of_stencil {Ω : ℕ → Finset (X)}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 8 * (L : ℝ) ≤ ϱ)
    {Y : Set (X)} {U : E → unitary A} {b ε₀ a C : ℝ}
    (hb : 0 < b) (hε : ε₀ ≤ a) (hC : 0 ≤ C) (hq : 16 * (C * a) ≤ 1)
    (hd : 20 * Fintype.card ι * a ≤ 1) (h5 : 5 * a ≤ 1)
    (hU : U ∈ domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) Ω K Y)
    (h : b < ε₀ → ∀ x : X,
    ∃ (u : X → unitary A) (YH YR : E → selfAdjoint A),
      (∀ l : E, torusDist x l.site ≤ 2 →
        gaugeTransform LatticeLink.site (LatticeLink.target e) u U l =
          twistField 1 (YH + YR) l) ∧
      ∀ l : E, torusDist x l.site ≤ 2 →
        ∀ σ : ℝ, (layerScale L K Ω l.site)⁻¹ ≤ L * σ →
        let H := fun l ↦ (YH l : A)
        let R := fun l ↦ (YR l : A)
        let W := (1 : E → unitary A)
        let t := max b (ε₀ / 2) / 4
        ‖H l‖ ≤ t * σ ∧ ‖R l‖ ≤ C * ε₀ ^ 2 * σ ∧
        (∀ ν, ‖covariantGrad e 1 W H ν l‖ ≤ t * σ ^ 2 ∧
          ‖covariantGrad e 1 W R ν l‖ ≤ C * ε₀ ^ 2 * σ ^ 2) ∧
        ‖curlAdjointCurl e W 1 H l‖ ≤ t * σ ^ 3 ∧
        ‖curlAdjointCurl e W 1 R l‖ ≤ C * ε₀ ^ 2 * σ ^ 3) :
    U ∈ domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ max b (ε₀ / 2))
      (fun _ ↦ max b (ε₀ / 2)) Ω K Y := by
  rcases le_or_gt ε₀ b with hle | hle
  · exact domainRegularSet_mono (fun _ ↦ hle.trans (le_max_left _ _))
      (fun _ ↦ hle.trans (le_max_left _ _)) Y hU
  have hsite (p : LatticePlaquette (X) ι) (l : E) (hl : l ∈ p.links e) :
      torusDist p.site l.site ≤ 1 := by
    rcases LatticePlaquette.mem_links.mp hl with rfl | rfl | rfl | rfl
    · simp [torusDist_self]
    · exact torusDist_add_single_le _ _
    · exact torusDist_add_single_le _ _
    · simp [torusDist_self]
  refine mem_domainRegularSet_max_of_decomposedRepresentatives e (NeZero.pos L) hb
    (hb.trans hle).le hε hC hq hd h5 hU fun hlt ↦ ⟨fun l _ ↦ ?_, fun p _ ↦ ?_⟩
  · obtain ⟨u, H, R, he, hw⟩ := h hlt l.site
    have hl : torusDist l.site l.site ≤ 2 := by rw [torusDist_self]; norm_num
    have ht (l' : E) (hs : torusDist l.site l'.site ≤ 2) :=
      hw l' hs _ (inv_layerScale_le_mul_levelSpacing_linkLayer hΩ.isMultiscaleGeometry
        hΩ.separated_of_one_le hϱ l hs)
    refine ⟨u, H, R, {y | torusDist l.site y ≤ 2}, ?_, ?_,
      fun l' hs ↦ ⟨(ht l' hs).1, (ht l' hs).2.1⟩, fun μ l' hs ↦ (ht l' hs).2.2.1 μ,
      (ht l hl).2.2.2⟩
    · intro p hlp l' hl'
      apply he
      have h₁ := hsite p l hlp
      rw [torusDist_comm] at h₁
      linarith [hsite p l' hl', torusDist_triangle l.site p.site l'.site]
    · intro μ
      have hsub (x) : torusDist x (x - e μ) ≤ 1 :=
        (torusDist_comm _ _).trans_le (torusDist_sub_single_le x μ)
      have hadd (ν) : torusDist l.site (l.site + e ν) ≤ 1 := torusDist_add_single_le _ _
      exact ⟨hl, (hadd _).trans (by norm_num), (hadd _).trans (by norm_num),
        (hsub _).trans (by norm_num), (torusDist_triangle _ (l.site + e l.dir) _).trans
          ((add_le_add (hadd _) (hsub _)).trans (by norm_num))⟩
  · obtain ⟨u, H, R, he, hw⟩ := h hlt p.site
    have ht (l : E) (hs : torusDist p.site l.site ≤ 2) :=
      hw l hs _ (inv_layerScale_le_mul_levelSpacing_plaquetteLayer hΩ.isMultiscaleGeometry
        hΩ.separated_of_one_le hϱ p hs)
    have hmem l hl := (hsite p l hl).trans (by norm_num : (1 : ℝ) ≤ 2)
    exact ⟨u, H, R, fun l hl ↦ he l (hmem l hl), fun l hl ↦
      ⟨(ht l (hmem l hl)).1, (ht l (hmem l hl)).2.1⟩, fun ν _ μ _ _ ↦
        (ht ⟨p.site, μ⟩ (by simp [torusDist_self])).2.2.1 ν⟩

end LatticeGauge
