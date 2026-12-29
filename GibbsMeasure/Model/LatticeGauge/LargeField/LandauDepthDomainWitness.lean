/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverCriticalWindow
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthContourWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthDomain
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness

/-!
# A curved minimum on the traceless slice

The trial field has positive action. Its curvature is chosen after the
volume and depth so that the action bound puts the returned field in a
smaller regular class. Comparing in that smaller class gives an interior
representative of the same minimum, with both derivative estimates.
-/

@[expose] public section

open Finset Matrix Filter Topology Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

local notation "A" => Matrix (Fin 2) (Fin 2) ℂ

/-- On every sufficiently large tower, at every truncation, the closed-slice
minimum, the two estimates and the domain minimum coexist at a curved
background. The output factor and slice radius are independent of the tower. -/
theorem exists_curved_landauSlice_minimum {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    let b := Matrix.pauliTracelessBasis
    let p := fun i ↦ (2 : ℂ)⁻¹ • ((traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ
      LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
    let σ := tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
    ∃ B₅ ≥ 1, ∃ s > 0, ∃ ε > 0, ∃ ν : ℕ, ∀ {N K : ℕ} [NeZero N], ν ≤ N → ∀ k ≤ K,
    ∀ e : ℝ, 0 < e → e ≤ ε →
    let X := Fin 2 → ZMod (towerSize L N K)
    let Δ := truncatedDomains (fun _ ↦ (univ : Finset X)) k
    let H : (LatticeLink X (Fin 2) → unitary A) → LatticeLink X (Fin 2) → A :=
      plaquetteDivergence (Pi.single · 1) 1
    ∃ U : LevelField (Fin 2) (Fin 2) L N K,
    let W := toUnitaryLevelField U
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Δ l
    let Y := FineField (Fin 2) A L N K
    let jet := fun y : Y ↦ ‖ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (y l : A))‖
    let Q := cellKernelMatrix L K Δ (fun c z ↦ gaugeAverageKernel L N K contourFamily K Δ W c z σ)
    let R := multiscaleLandauProjection univ L K Δ (fun l ↦ σ (W l)) Q 1
    let div := fun y : Y ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Δ i)) ↦
      towerNewCoord contourFamily W i y l.1
    let C := {y : Y | ∀ l, (y l : A) ∈ tracelessSelfAdjoint (Fin 2)}
    let act := fun y ↦ plaquetteAction (Pi.single · 1) (reTrace (Fin 2)) univ (twistField W y)
    let T := {y ∈ {y ∈ C | div y = 0} | jet y ≤ s ∧ data y = 0}
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ e) (fun _ ↦ e) Δ K Set.univ ∧
    plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
    0 < levelWilsonAction U ∧
    ∃ y ∈ T, IsMinOn act T y ∧ jet y ≤ e ∧ jet y < s ∧
      (∀ l, ‖curlAdjointCurl (Pi.single · 1) W 1 (fun j ↦ (y j : A)) l‖ ≤
        e * levelSpacing L (linkLayer (Pi.single · 1) K Δ l) ^ 3) ∧
      IsCriticalConfiguration id act data C 0 y ∧
      IsLocalMinOn act (C ∩ {z | data z = 0}) y ∧
      ∃ V, IsDomainMinimiser H (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e)
        Δ k Set.univ (mixedData Δ U) V ∧
        domainWilsonAction Set.univ V = (Fintype.card (Fin 2) : ℝ)⁻¹ * act y := by
  intro b p σ
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ :=
    tracelessAdjointColour_trace_coordinates b trace_coe_pauliTracelessBasis_mul two_ne_zero
  obtain ⟨B₅, hB₅, C₁, hC₁, r₁, hr₁, ε, hε, -, ϱ₁, ν₁, domain⟩ :=
    exists_isDomainMinimiser_of_landauSlice (ι := Fin 2) b le_rfl le_rfl p hp hpb σ
      hCσ hσ hU hL (a := 1) one_pos (A₀ := 1) one_pos (D := 1) one_pos
  obtain ⟨B, hB, r, hr, γ, hγ, -, ϱ, ν, minimum⟩ :=
    exists_landauSlice_minimum (ι := Fin 2) b le_rfl le_rfl p hp hpb σ hCσ hσ hU hL
      (a := 1) one_pos
  let s := min r r₁
  have hs : 0 < s := lt_min hr hr₁
  have hC : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨B₅, hB₅, s, hs, min ε (s / (2 * C₁)), lt_min hε (by positivity),
    max 2 (max ν₁ ν), ?_⟩
  intro N K _ hN k hk e he heε X Δ H
  have hes : C₁ * e < s := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * C₁)).mp (le_of_le_min_right heε)
    linarith only [hh, hs]
  have hes' := (le_mul_of_one_le_left he.le hC₁).trans_lt hes
  let q := levelSpacing L K
  have hq : 0 < q := levelSpacing_pos (NeZero.pos L) K
  let α := min (min e γ) (min (e / B) (e * q ^ 3 / (16 * B)))
  have hα : 0 < α := by unfold α; positivity
  have hαe : α ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have hBα : B * α ≤ e := by
    rw [mul_comm, ← le_div_iff₀ hB]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hBq : 16 * (B * α) ≤ e * q ^ 3 := by
    rw [← mul_assoc, mul_comm, ← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let δ := min (α * q ^ 2 / 2) (α * q ^ 3 / 8)
  have hδ : 0 < δ := by unfold δ; positivity
  let m := (Fintype.card (LatticePlaquette X (Fin 2)) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let β := min α (δ / (2 * (m + 1)))
  have hβ : 0 < β := by unfold β; positivity
  have hsize : 1 < towerSize L N K := by
    rw [towerSize_eq]
    exact (le_of_max_le_left hN).trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K))
  obtain ⟨U, _, hu, -, hcurve, -⟩ :=
    exists_curved_pair_mem_domainRegularSet_of_pos (n := Fin 2) hsize
      (by decide : (0 : Fin 2) < 1) Δ hβ hβ
  have henergy : 2 * Fintype.card (Fin 2) * levelWilsonAction U ≤ δ ^ 2 := by
    have hb : β * (2 * (m + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity : 0 < 2 * (m + 1))).mp (min_le_right _ _)
    have hbound : levelWilsonAction U ≤ m * (β ^ 2 / 2) :=
      levelWilsonAction_le_of_mem_domainRegularSet K hu
    rw [Fintype.card_fin]
    norm_num
    have hsq := pow_le_pow_left₀ (by positivity) hb 2
    linarith only [hbound, hsq, sq_nonneg (m * β), sq_nonneg β,
      mul_nonneg hm (sq_nonneg β)]
  refine ⟨U, ?_⟩
  intro W w Y jet Q R div data C act T
  have hβα : β ≤ α := min_le_left _ _
  have huα := domainRegularSet_mono (fun _ ↦ hβα) (fun _ ↦ hβα) Set.univ hu
  have hue := domainRegularSet_mono (fun _ ↦ hαe) (fun _ ↦ hαe) Set.univ huα
  refine ⟨hue, hcurve, lt_of_not_ge (fun h ↦
    hcurve (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero h _)), ?_⟩
  let Ω := fun _ : ℕ ↦ (univ : Finset X)
  have hΩ (a) : IsDomainSequence L N K 1 a Ω := isDomainSequence_univ _ _ _
  have hn := le_of_max_le_right hN
  obtain ⟨-, ⟨y, hy, hmin⟩, rep, result⟩ :=
    minimum (le_of_max_le_right hn) le_rfl (hΩ ϱ) rfl k hk α hα
      ((min_le_left _ _).trans (min_le_right _ _)) U huα s (hBα.trans hes'.le) (min_le_left _ _)
  obtain ⟨lower, -, V, hv, hreg, hret⟩ := result y hy hmin
  have hve : levelWilsonAction V ≤ levelWilsonAction U := by
    have h := hv.trans_le (lower U huα rfl)
    rwa [domainWilsonAction_univ, domainWilsonAction_univ] at h
  have hvα : toUnitaryLevelField V ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α)
      (fun _ ↦ α) Δ K Set.univ := by
    refine mem_domainRegularSet_of_levelWilsonAction hδ.le (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      ((mul_le_mul_of_nonneg_left hve (by positivity)).trans henergy)
    · exact (show δ < α * q ^ 2 from (min_le_left _ _).trans_lt (half_lt_self (by positivity)))
        |>.trans_le (antitone_const_mul_levelSpacing_pow NeZero.one_le hα.le 2 hj)
    · refine lt_of_lt_of_le ?_ (antitone_const_mul_levelSpacing_pow NeZero.one_le hα.le 3 hj)
      rw [Fintype.card_fin]
      norm_num
      change 2 * (2 * δ) < α * q ^ 3
      linarith only [show δ ≤ α * q ^ 3 / 8 from min_le_right _ _, hδ]
  have hV := hret (hreg.mp hvα)
  obtain ⟨z, hz, hzj, hzact⟩ := rep V hvα hV.2.1
  have hze : act z = act y := mul_left_cancel₀ (by positivity :
      (Fintype.card (Fin 2) : ℝ)⁻¹ ≠ 0) (hzact.symm.trans hv)
  have hzm : IsMinOn act T z :=
    isMinOn_iff.mpr fun w hw ↦ hze.trans_le (isMinOn_iff.mp hmin w hw)
  have hcurl (l) : ‖curlAdjointCurl (Pi.single · 1) W 1 (fun j ↦ (z j : A)) l‖ ≤
      e * levelSpacing L (linkLayer (Pi.single · 1) K Δ l) ^ 3 := by
    have hlink (j) : ‖(z j : A)‖ ≤ B * α := by
      have hw : 1 ≤ w j := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
      exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans
        ((weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W (w := w)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (w' := fun t ↦ w t.1 ^ 2)
          (fun _ ↦ sq_nonneg _) (fun j ↦ (z j : A)) j).trans hzj)
    refine (norm_curlAdjointCurl_le_of_bound (Pi.single · 1) W hlink l).trans ?_
    refine le_trans ?_ (antitone_const_mul_levelSpacing_pow NeZero.one_le he.le 3
      (linkLayer_le _ _ _ _))
    rw [Fintype.card_fin]
    norm_num
    change 2 * (8 * (B * α)) ≤ e * q ^ 3
    linarith only [hBq]
  have hu' : W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ 1 * e) (fun _ ↦ 1 * e)
      Ω k (Ω 0 : Set X) := by
    change W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ e) (fun _ ↦ e)
      (truncatedDomains Ω k) K Set.univ at hue
    rw [domainRegularSet_truncatedDomains hk, domainRegularSet_truncatedDomains_self] at hue
    simpa only [one_mul, Ω, Finset.coe_univ] using hue
  have hh := domain (le_of_max_le_left hn) le_rfl (hΩ ϱ₁) rfl k hk e he
    (le_of_le_min_left heε) U hu' s hes (min_le_right _ _)
  obtain ⟨hcrit, hlocal, back⟩ := hh.2.2 z hz hzm (by simpa only [one_mul] using hzj.trans hBα)
  refine ⟨z, hz, hzm, hzj.trans hBα, (hzj.trans hBα).trans_lt hes', hcurl, hcrit, hlocal, ?_⟩
  simpa only [Ω, Finset.coe_univ] using back (by simpa only [one_mul] using hcurl)

/-- info:
'LatticeGauge.LargeField.exists_curved_landauSlice_minimum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_curved_landauSlice_minimum

end LatticeGauge.LargeField
