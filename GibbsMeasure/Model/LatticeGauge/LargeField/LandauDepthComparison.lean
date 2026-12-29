/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRegular
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRetained

/-!
# Regular representatives of the mixed fibre

The normaliser converts the special unitary datum into the retained logarithm,
including the two endpoint corrections. The depth estimate puts the representative
inside the uniform retraction chart. Its action is the original domain action
with the normalised matrix trace.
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

omit [Nonempty ι] in
/-- At each retained bond, the group datum determines the physical logarithm
in normalised gauge. The twist is measured in the weighted value norm.
The observable in the regularity class is arbitrary. -/
theorem exists_towerNewCoord_eq_correctedDatum_of_regular (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ δ > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U V : LevelField ι n L N K) (v : X → unitary A) (Y : FineField ι A L N K)
      (α e : ℝ), 0 ≤ α → α ≤ ε → 0 ≤ e → e < δ →
    ∀ (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (εl : ℕ → ℝ),
    let W := toUnitaryLevelField U
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) εl Ω K Set.univ
    W ∈ reg → toUnitaryLevelField V ∈ reg →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
      ‖(mixedData Ω V i l : A) - mixedData Ω U i l‖ ≤ e) →
    toUnitaryLevelField V = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) v (twistField W Y) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      v (towerLift L N K i z) * towerNewNormalizer contourFamily W (twistField W Y) i z = 1) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ τ) →
    ∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
      let D := fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ω V j c)
      (towerNewCoord contourFamily W i Y l.1 : A) = correctedDatum contourFamily W Ω D i l ∧
      ‖(towerNewCoord contourFamily W i Y l.1 : A)‖ ≤ 2 * Fintype.card ι * L * e := by
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, _, _, HQ⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) A hL
  obtain ⟨δ, hδ, HD⟩ := exists_norm_correctedDatum_lt_of_normaliser (ι := ι) A hL
  obtain ⟨a, ha, HU⟩ := exists_toUnitary_mixedData_eq_levelFieldN_of_plaquette
    (ι := ι) (n := n) hL
  refine ⟨ν, max ϱ₀ (2 * Fintype.card ι * L), min ε a, lt_min hε ha, δ, hδ, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hroot X U V v Y α e hα hαε he heδ H εl W reg hW hV hd
    heq hn hY i l D
  have hr := le_of_max_le_right hϱ
  have cmp (Z : LevelField ι n L N K) (hz : toUnitaryLevelField Z ∈ reg) :=
    HU hg hr Z α hα (le_of_le_min_right hαε) (fun p ↦ by
      have hh := (hz.1 p (LatticePlaquette.meets_univ _ p)).le
      rw [plaquetteHolonomy_toUnitaryLevelField] at hh
      exact hh)
  have heD : (fun (j : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω j)) ↦
      levelFieldN A L N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        v (twistField W Y)) j c.1) = D := by
    rw [← heq]
    exact funext fun j ↦ funext fun c ↦ (cmp V hV j c).symm
  have hbound (t : ℝ) (ht : e < t) (htδ : t ≤ δ) :=
    HD hg hroot hr contourFamily isContourChoice_contourFamily W (twistField W Y) v t
      (he.trans ht.le) htδ hn (fun j c ↦ by
        dsimp only
        rw [← heq, ← cmp V hV j c, show W = toUnitaryLevelField U from rfl, ← cmp U hW j c]
        exact (hd j c).trans_lt ht) i l
  obtain ⟨hu, hq, -⟩ := HQ hN (le_of_max_le_left hϱ) hg W Y τ hτ.le le_rfl
    (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le
      hε.le (fun _ _ ↦ le_of_le_min_left hαε) hW) hY i l
  have hc : (towerNewCoord contourFamily W i Y l.1 : A) =
      correctedDatum contourFamily W Ω D i l := by
    rw [← hq, towerNewCoordC, ← hu, Unitary.val_toUnits_apply, ← heD]
    exact (hbound δ heδ le_rfl).2
  refine ⟨hc, ?_⟩
  rw [hc, ← heD]
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (Fintype.card ι : ℝ) * L * t) (𝓝[>] e)
      (𝓝 (2 * (Fintype.card ι : ℝ) * L * e)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds heδ)]
    with t ht htδ using (hbound t ht htδ.le).1.le

/-- For sufficiently close retained data, choose a representative inside the
analytic chart. The projected divergence vanishes. The physical logarithms
are exactly the corrected datum, so at zero discrepancy every row vanishes.
Both variational tests are equivalent at the representative. -/
theorem exists_landauGauge_and_variational_of_mixedData {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B > 0, ∃ γ > 0, ∃ r > 0, B * γ < r ∧ ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → ∀ k ≤ K,
    let X := ι → ZMod (towerSize L N K)
    let Δ := truncatedDomains Ω k
    let H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A :=
      plaquetteDivergence (Pi.single · 1) 1
    ∀ α e : ℝ, 0 ≤ α → 0 ≤ e → 0 < α + e → α + e ≤ γ →
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Δ K Set.univ
    ∀ U V : LevelField ι n L N K,
    let W := toUnitaryLevelField U
    W ∈ reg → toUnitaryLevelField V ∈ reg →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Δ i)),
      ‖(mixedData Δ V i l : A) - mixedData Δ U i l‖ ≤ e) →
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
    let D := fun j c ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Δ V j c)
    let C := {y : Y | ∀ l, (y l : A) ∈ 𝔤}
    let act := fun y ↦ plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W y)
    ∃ (v : X → SU) (y : Y), y ∈ C ∧ div y = 0 ∧ jet y ≤ B * (α + e) ∧
      toUnitaryLevelField V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W y) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Δ i,
        Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
          towerNewNormalizer contourFamily W (twistField W y) i z = 1) ∧
      (∀ i l, (data y i l : A) = correctedDatum contourFamily W Δ D i l ∧
        ‖(data y i l : A)‖ ≤ 2 * Fintype.card ι * L * e) ∧
      domainWilsonAction Set.univ V = (Fintype.card n : ℝ)⁻¹ * act y ∧
      ∀ O ∈ 𝓝[C] y,
      let slice := {z ∈ C | div z = 0 ∧ z ∈ O}
      let fibre := {z | data z = data y}
      (IsCriticalConfiguration id act data slice (data y) y ↔
        IsCriticalConfiguration id act data C (data y) y) ∧
      (IsLocalMinOn act (slice ∩ fibre) y ↔ IsLocalMinOn act (C ∩ fibre) y) := by
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨B₀, hB₀, γ₁, hγ₁, ϱ₁, ν₁, depth⟩ :=
    exists_landauGauge_of_regular_plaquette (ι := ι) b htr hge p hp hpb σ hCσ hσ hU hL ha
  obtain ⟨η, hη, ε₂, hε₂, ρ, hρ, ϱ₂, ν₂, step⟩ :=
    exists_relativeLandauRetraction_on_jetBall_of_regular (ι := ι) b htr hge p hp hpb σ
      hCσ hσ hU hL₂ ha
  obtain ⟨ν₃, ϱ₃, ε₃, hε₃, δ, hδ, τ, hτ, coord⟩ :=
    exists_towerNewCoord_eq_correctedDatum_of_regular (ι := ι) (n := n) hL₂
  let d := (Fintype.card ι : ℝ)
  let c := 2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
    (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)
  let B := 5 * d * L * (2 * B₀) * (1 + |c|)
  let xL := η * ρ / (4 * d)
  let r := min xL (min τ (Real.pi / Fintype.card n))
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < B₀ := zero_lt_one.trans_le hB₀
  have hB : 0 < B := by unfold B; positivity
  have hr : 0 < r := by unfold r xL; positivity
  let γ := min (min γ₁ ε₂) (min ε₃ (min (δ / 2) (r / (2 * B))))
  have hγ : 0 < γ := by unfold γ; positivity
  have hBr : B * γ < r := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp
      (show γ ≤ r / (2 * B) from (min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hh, hr]
  refine ⟨B, hB, γ, hγ, r, hr, hBr, max ϱ₁ (max ϱ₂ ϱ₃), max ν₁ (max ν₂ ν₃), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg h0 k hk X Δ H α e hα he hpos hsmall reg U V W hu hv
    hdata w Y jet Q R div data D C act
  simp only [max_le_iff] at hN hϱ
  have hsmall' := hsmall
  simp only [γ, le_min_iff] at hsmall'
  have hg' := isDomainSequence_truncatedDomains hg k
  have hroot : Δ 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  obtain ⟨v, y, heq, hn, hdv, hj⟩ := depth N K M ϱ hN.1 hϱ.1 Ω k hg h0 hk
    α e hα he hpos hsmall'.1.1 U V W rfl hu hv hdata
  have hj' : jet y ≤ B * (α + e) := by
    refine hj.trans ?_
    unfold B
    rw [mul_assoc (5 * d * L * (2 * B₀)), add_mul (1 : ℝ), one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right he)
      (mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le)) (by positivity)
  have hy : jet y < r :=
    hj'.trans_lt ((mul_le_mul_of_nonneg_left hsmall hB.le).trans_lt hBr)
  have hw (l) : w l * ‖(y l : A)‖ ≤ jet y :=
    weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W (w := w)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (w' := fun z ↦ w z.1 ^ 2)
      (fun _ ↦ sq_nonneg _) (fun j ↦ (y j : A)) l
  have hyC : y ∈ C := by
    intro l
    apply hge
    apply mem_tracelessSelfAdjoint_of_gaugeTransform_twistField (Pi.single · 1)
      U V v y l (congrFun heq l)
    have hwl : 1 ≤ w l := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
    have hh := (le_mul_of_one_le_left (norm_nonneg _) hwl).trans_lt ((hw l).trans_lt hy)
    have hπ := (lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card n : ℝ))).mp
      (hh.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hπ, Real.pi_pos]
  refine ⟨v, y, hyC, hdv, hj', heq, hn, ?_, ?_, ?_⟩
  · apply coord hN.2.2 hϱ.2.2 hg' hroot U V (Matrix.specialUnitaryGroup.toUnitary ∘ v)
      y α e hα ((le_add_of_nonneg_right he).trans hsmall'.2.1) he
      (by linarith only [hsmall'.2.2.1, hα, hδ]) H (fun _ ↦ α) hu hv hdata heq hn
    intro l
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr (NeZero.pos L)) (le_max_left _ _))
      (norm_nonneg _)).trans ((hw l).trans (hy.le.trans
        ((min_le_right _ _).trans (min_le_left _ _))))
  · rw [domainWilsonAction_univ, levelWilsonAction_eq]
    change (Fintype.card n : ℝ)⁻¹ * plaquetteAction (Pi.single · 1) (reTrace n) univ
      (toUnitaryLevelField V) = _
    rw [heq, plaquetteAction_gaugeTransform_of_trace _ _ reTrace_mul_comm]
  · obtain ⟨hx, -, _, _, -, hvary⟩ := step hN.2.1 hϱ.2.1 hg' hroot U H α hα
      ((le_add_of_nonneg_right he).trans hsmall'.1.2) hu ρ hρ le_rfl
    have hi : jet y < 2 * xL := (hy.trans_le (min_le_left _ _)).trans (by
      change 0 < xL at hx
      linarith only [hx])
    intro O hO
    exact (hvary (y, 0) ⟨⟨hyC, hi.le⟩, mulVec_zero _, star_zero _, by
      exact (norm_eq_zero.mpr rfl).le.trans hx.le⟩).2.2 hi hdv O hO
      (reTrace n) reTrace_mul_comm univ

end LatticeGauge.LargeField
