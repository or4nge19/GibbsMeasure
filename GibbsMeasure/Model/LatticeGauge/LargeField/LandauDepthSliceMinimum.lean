/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthCompact
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthReturn

/-!
# Wilson comparison with a minimum on a closed Landau slice

A single radius works at all truncations of a regular tower. The closed
slice has a minimum whose normalised action bounds every regular competitor
with the same mixed data. An interior minimum is critical on the physical
logarithmic fibre. A regular minimum returns to a domain minimiser.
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
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The comparison radius, curvature threshold and geometric lower bounds
are chosen before the tower. In the last implication the returned field
minimises against the entire regular class at layer count `k`. -/
theorem exists_landauSlice_minimum {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B > 0, ∃ r > 0, ∃ ε > 0, B * ε < r ∧ ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K,
    let X := ι → ZMod (towerSize L N K)
    let Δ := truncatedDomains Ω k
    let H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A :=
      plaquetteDivergence (Pi.single · 1) 1
    ∀ α : ℝ, 0 < α → α ≤ ε →
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Δ K Set.univ
    ∀ U : LevelField ι n L N K,
    let W := toUnitaryLevelField U
    W ∈ reg →
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Δ l
    let Y := FineField ι A L N K
    let jet := fun y : Y ↦ ‖ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (y l : A))‖
    let Q := cellKernelMatrix L K Δ (fun c z ↦ gaugeAverageKernel L N K contourFamily K Δ W c z σ)
    let R := multiscaleLandauProjection univ L K Δ (fun l ↦ σ (W l)) Q a
    let div := fun y : Y ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Δ i)) ↦
      towerNewCoord contourFamily W i y l.1
    let C := {y : Y | ∀ l, (y l : A) ∈ 𝔤}
    let act := fun y ↦ plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W y)
    ∀ s : ℝ, B * α ≤ s → s ≤ r →
    let D := {y ∈ C | div y = 0}
    let T := {y ∈ D | jet y ≤ s ∧ data y = 0}
    IsCompact T ∧ (∃ y ∈ T, IsMinOn act T y) ∧
    (∀ V, toUnitaryLevelField V ∈ reg → mixedData Δ V = mixedData Δ U →
      ∃ z ∈ T, jet z ≤ B * α ∧
        domainWilsonAction Set.univ V = (Fintype.card n : ℝ)⁻¹ * act z) ∧
    ∀ y ∈ T, IsMinOn act T y →
      (∀ V, toUnitaryLevelField V ∈ reg → mixedData Δ V = mixedData Δ U →
        (Fintype.card n : ℝ)⁻¹ * act y ≤ domainWilsonAction Set.univ V) ∧
      (jet y < s → IsCriticalConfiguration id act data C 0 y ∧
        IsLocalMinOn act (C ∩ {z | data z = 0}) y) ∧
      ∃ V, domainWilsonAction Set.univ V = (Fintype.card n : ℝ)⁻¹ * act y ∧
        (toUnitaryLevelField V ∈ reg ↔ twistField W y ∈ reg) ∧
        (twistField W y ∈ reg → IsDomainMinimiser H (fun _ ↦ α) (fun _ ↦ α)
          Δ k Set.univ (mixedData Δ U) V) := by
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨B, hB, γ, hγ, _, _, -, ϱ₁, ν₁, compare⟩ :=
    exists_landauGauge_and_variational_of_mixedData (ι := ι) b htr hge p hp hpb σ hCσ hσ hU hL ha
  obtain ⟨ν₂, ϱ₂, a₂, ha₂, t₂, ht₂, compact⟩ := exists_isCompact_landauSlice (ι := ι) A hL₂
  obtain ⟨ν₃, ϱ₃, a₃, ha₃, t₃, ht₃, back⟩ :=
    exists_mixedData_eq_of_towerNewCoord_eq_zero (ι := ι) (n := n) hL₂
  obtain ⟨η, hη, a₄, ha₄, ρ, hρ, ϱ₄, ν₄, step⟩ :=
    exists_relativeLandauRetraction_on_jetBall_of_regular (ι := ι) b htr hge p hp hpb σ
      hCσ hσ hU hL₂ ha
  let x := η * ρ / (4 * (Fintype.card ι : ℝ))
  let r := min t₂ (min t₃ x)
  let ε := min (min γ a₂) (min (min a₃ a₄) (r / (2 * B)))
  have hr : 0 < r := by unfold r x; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hBr : B * ε < r := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp
      (show ε ≤ r / (2 * B) from (min_le_right _ _).trans (min_le_right _ _))
    linarith only [hh, hr]
  refine ⟨B, hB, r, hr, ε, hε, hBr, max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄),
    max (max ν₁ ν₂) (max ν₃ ν₄), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg h0 k hk X Δ H α hα hsmall reg U W hW w Y jet Q R div data
    C act s hs hsr D T
  simp only [max_le_iff] at hN hϱ
  simp only [ε, le_min_iff] at hsmall
  simp only [r, le_min_iff] at hsr
  have hg' := isDomainSequence_truncatedDomains hg k
  have hroot : Δ 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  have hs₀ := (mul_pos hB hα).le.trans hs
  let S := covariantGradScaling (Pi.single · 1) W w
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
    (fun _ ↦ sq_nonneg _)
  have hc : IsClosed C := by
    unfold C
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun l ↦ 𝔤.isClosed_of_finiteDimensional.preimage
      (continuous_subtype_val.comp (continuous_apply l))
  have hd : Continuous div := by
    refine R.mulVecLin.toContinuousLinearMap.continuous.comp (continuous_pi fun q ↦
      (p q.1.2).continuous.comp (continuous_iff_continuousAt.mpr fun y ↦ ?_))
    exact (analyticAt_backgroundDivergence (Pi.single · 1) W
      (analyticAt_id (𝕜 := ℝ) (z := y)) q.1.1).continuousAt
  have hcompact : IsCompact T := compact hN.1.2 hϱ.1.2 hg' W
    (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le
      ha₂.le (fun _ _ ↦ hsmall.1.2) hW) S (fun _ ↦
        pow_le_pow_right₀ (Nat.one_le_cast.mpr (NeZero.pos L)) (le_max_left _ _))
    s hs₀ hsr.1 D (hc.inter (isClosed_eq hd continuous_const)) 0
  have hzero : (0 : Y) ∈ T := by
    refine ⟨⟨fun _ ↦ 𝔤.zero_mem, ?_⟩, ?_, ?_⟩
    · have hlink (j : LatticeLink X ι) : ((0 : Y) j : A) = 0 := rfl
      simp only [div, backgroundDivergence_apply, hlink, map_zero, sub_self, sum_const_zero]
      exact Matrix.mulVec_zero R
    · change ‖(0 : ScaledSup S)‖ ≤ s
      simpa using hs₀
    · funext i l
      exact congrFun (towerNewCoord_zero contourFamily W i) l.1
  have hana (y : Y) : AnalyticAt ℝ act y :=
    analyticAt_plaquetteAction_twistField (Pi.single · 1) (reTrace n) univ W y
  have rep (V) (hv : toUnitaryLevelField V ∈ reg) (hV : mixedData Δ V = mixedData Δ U) :
      ∃ z ∈ T, jet z ≤ B * α ∧
        domainWilsonAction Set.univ V = (Fintype.card n : ℝ)⁻¹ * act z := by
    obtain ⟨_, z, hz, hzdiv, hj, -, -, hd, ha, -⟩ := compare hN.1.1 hϱ.1.1 hg h0 k hk
      α 0 hα.le le_rfl (by simpa using hα) (by simpa using hsmall.1.1) U V hW hv
      (fun i l ↦ by
        have he : mixedData Δ V i l = mixedData Δ U i l := congrFun (congrFun hV i) l
        rw [he, sub_self, norm_zero])
    rw [add_zero] at hj
    refine ⟨z, ⟨⟨hz, hzdiv⟩, hj.trans hs, ?_⟩, hj, ha⟩
    funext i l
    apply Subtype.ext
    apply norm_le_zero_iff.mp
    simpa only [mul_zero] using (hd i l).2
  refine ⟨hcompact, hcompact.exists_isMinOn ⟨0, hzero⟩
    (fun y _ ↦ (hana y).continuousAt.continuousWithinAt), rep, ?_⟩
  intro y hy hmin
  have lower (V) (hv : toUnitaryLevelField V ∈ reg) (hV : mixedData Δ V = mixedData Δ U) :
      (Fintype.card n : ℝ)⁻¹ * act y ≤ domainWilsonAction Set.univ V := by
    obtain ⟨z, hz, -, he⟩ := rep V hv hV
    rw [he]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin z hz) (by positivity)
  refine ⟨lower, ?_, ?_⟩
  · intro hi
    obtain ⟨hx, -, _, _, -, vary⟩ := step hN.2.2 hϱ.2.2 hg' hroot U H α hα.le
      hsmall.2.1.2 hW ρ hρ le_rfl
    change 0 < x at hx
    have hint : jet y < 2 * x := (hi.trans_le hsr.2.2).trans (by linarith only [hx])
    let O := {z | jet z ≤ s}
    have hO : O ∈ 𝓝[C] y := by
      have hj : Continuous jet := continuous_norm_ofFun_covariantGradScaling (Pi.single · 1) W
        (w := w) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (v := fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _)
      exact mem_nhdsWithin_of_mem_nhds
        ((hj.continuousAt.eventually (gt_mem_nhds hi)).mono fun _ hz ↦ hz.le)
    let slice := {z ∈ C | div z = 0 ∧ z ∈ O}
    have hslice : IsMinimalConfiguration act data slice (data y) y :=
      ⟨⟨hy.1.1, hy.1.2, hy.2.1⟩, rfl, fun z hz he ↦ isMinOn_iff.mp hmin z
        ⟨⟨hz.1, hz.2.1⟩, hz.2.2, he.trans hy.2.2⟩⟩
    have hv := (vary (y, 0) ⟨⟨hy.1.1, hint.le⟩, mulVec_zero _, star_zero _,
      (norm_eq_zero.mpr rfl).le.trans hx.le⟩).2.2 hint hy.1.2 O hO (reTrace n)
        reTrace_mul_comm univ
    rw [← hy.2.2]
    refine ⟨hv.1.mp (hslice.isCriticalConfiguration (S' := act) (fun _ ↦ rfl)
      (hana y).differentiableAt), hv.2.mp ?_⟩
    exact IsMinOn.isLocalMinOn (isMinOn_iff.mpr fun z hz ↦ hslice.2.2 z hz.1 hz.2)
  · obtain ⟨V, hact, hreg, he⟩ := back hN.2.1 hϱ.2.1 hg' hroot α hα.le hsmall.2.1.1
      (fun _ ↦ α) U y hW (fun l ↦ htr (hy.1.1 l))
      (fun l ↦ (weight_mul_norm_le (ofFun S (fun j ↦ (y j : A))) l).trans
        (hy.2.1.trans hsr.2.1)) (fun i l ↦ congrFun (congrFun hy.2.2 i) l)
    refine ⟨V, hact, hreg, fun hty ↦ ?_⟩
    apply (isDomainMinimiser_truncatedDomains_iff hk Ω _ _ _).mp
    refine ⟨hreg.mpr hty, he hty, fun Z hz hZ ↦ ?_⟩
    change domainWilsonAction (Δ 0 : Set X) V ≤ domainWilsonAction (Δ 0 : Set X) Z
    rw [hroot, Finset.coe_univ, hact]
    exact lower Z hz hZ

end LatticeGauge.LargeField
