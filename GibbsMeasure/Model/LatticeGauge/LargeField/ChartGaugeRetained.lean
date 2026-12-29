/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeCorner
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTrace
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground

/-!
# The branch, colour and corner estimates for special unitary data

A common threshold handles the input link, the gauge and its covariant difference.
The error belongs to the traceless space even if the fine gauge uses fewer colours.
The displaced target is special unitary. The same bounds hold for every small
special unitary target, in particular the identity. The corner row is in cell-sum units.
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

/-- Uniform retained-site and corner hypotheses for the sum-normalised step.
Only the restriction of the coordinate maps to traceless matrices matters.
It suffices that this restriction admits an intertwining extension. -/
theorem exists_normalisedLandauStep_specialUnitary_bounds {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A → unitary (𝔼 →L[ℂ] 𝔼))
    (hσ : ∃ q : κ → A →L[ℂ] ℂ, (∀ i y, y ∈ tracelessSelfAdjoint n → q i y = p i y) ∧
      ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ q i (unitaryConj u y)) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ q i y))
    (hreal : ∀ u i j, starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i)
    (hL : 2 ≤ L) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ δ₀ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A)
      (α : ℝ) (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary A)
      (Y : FineField ι A L N K) (v : X → SU) (α' : ℝ),
    0 ≤ α → α ≤ ε → toUnitaryLevelField U = W →
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    toUnitaryLevelField V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y) →
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    let w := layerScale L K Ω
    (∀ l, w l.site * ‖(Y l : A)‖ ≤ τ) → α' ≤ τ →
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let U' := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let Q' := averageOn univ L K Ω Q
    let D := (torusDiffMatrix U').submatrix id (Subtype.val : J → X × κ)
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W (twistField W Y) i z ∈
          (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) ∧
    ∀ R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A,
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      R₀ i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) →
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, (htr y.2).1⟩ : selfAdjoint A)
    let TN := fun l ↦ towerNormalizerQuotient contourFamily W
      (fun x ↦ selfAdjoint.expUnitary (-s l x)) (twistField W Y)
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let err := fun l i y ↦ r (TN l i y) - r (R₀ i y)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (err l i (towerIndex L N K i q.1.1)) -
        (Q' *ᵥ re l) q
    let ball := closedBall (0 : ScaledSup E) α'
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, ‖(R₀ i z : A) - 1‖ < δ₀) →
    (∀ l ∈ ball, ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      ‖(TN l i z : A) - 1‖ < δ ∧ err l i z ∈ tracelessSelfAdjoint n) ∧
    ∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖ := by
  obtain ⟨p', he, hinter⟩ := hσ
  have hpb' (i j) := (he i _ (htr (b j).2)).trans (hpb i j)
  obtain ⟨ν₁, ϱ₁, ε₁, hε₁, a, ha, δ₀, hδ₀, tr⟩ :=
    exists_towerNormalizerQuotient_mem_range_toUnitary (ι := ι) (n := n) hL
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := fun _ hy ↦ (htr hy).1
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, t, ht, corner⟩ :=
    exists_normalisedLandauStep_corner_bounds (ι := ι) b h𝔤 p' hpb' σ hinter hreal hL
      (lt_min hδ hδ₀) hη
  let B := ∑ i, ‖(b i : A)‖
  have hB : 0 ≤ B := by unfold B; positivity
  let τ := min t (a / (B + 1))
  have hτ : 0 < τ := by unfold τ; positivity
  have hτa : (B + 1) * τ ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hta : τ ≤ a := (le_mul_of_one_le_left hτ.le (by linarith : 1 ≤ B + 1)).trans hτa
  refine ⟨max ν₁ ν₂, max ϱ₁ ϱ₂, min ε₁ ε₂, by positivity, τ, hτ, δ₀, hδ₀, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X H α U V W Y v α' hα hε hU hreg hV hW w hY hα'
    J U' Q Q' D hw E Z
  have hpl := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    NeZero.one_le hε₂.le (fun _ _ ↦ hε.trans (min_le_right _ _)) hreg
  have traceBound := tr ((le_max_left _ _).trans hN) ((le_max_left _ _).trans hϱ) hg hΩ
    H α U V W Y v
  constructor
  · intro i hi z hz
    exact (traceBound 0 hα (hε.trans (min_le_left _ _)) hU hreg hV
      (fun e ↦ (hY e).trans hta) (fun _ ↦ (tracelessSelfAdjoint n).zero_mem)
      (fun _ ↦ by simpa using ha.le) (fun e ↦ by
        simpa [coe_gaugeDirection_apply] using ha.le) i hi z hz).2.1
  intro R₀ hSU s TN r err re 𝒞 ball hR
  obtain ⟨hb, hlip, hs⟩ := corner ((le_max_right _ _).trans hN)
    ((le_max_right _ _).trans hϱ) hg hΩ W Y R₀ α' hW hpl
    (fun l ↦ (hY l).trans (min_le_left _ _)) (hα'.trans (min_le_left _ _))
  have mem (l) (hl : l ∈ ball) (i) (hi : i ≤ K) (z) (hz : z ∈ levelSites L N K Ω i) :
      ‖(TN l i z : A) - 1‖ < δ ∧ err l i z ∈ tracelessSelfAdjoint n := by
    have h := hb l hl i hi z hz
    obtain ⟨hs₁, hs₂⟩ := hs l hl
    have hsa : B * α' ≤ a := (mul_le_mul_of_nonneg_left hα' hB).trans
      ((mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) hτ.le).trans hτa)
    have hh := traceBound (s l) hα (hε.trans (min_le_left _ _)) hU hreg hV
      (fun e ↦ (hY e).trans hta) (fun x ↦ htr (b.equivFun.symm _).2)
      (fun x ↦ (hs₁ x).trans hsa) (fun e ↦ (hs₂ e).trans hsa) i hi z hz
    exact ⟨h.trans_le (min_le_left _ _), hh.2.2 _ (hSU i hi z hz)
      (h.trans_le (min_le_right _ _)) (hR i hi z hz)⟩
  refine ⟨mem, ?_⟩
  have eq (l) (hl : l ∈ ball) (q : CornerIndex L K Ω univ κ) :
      let i := K - layer K Ω q.1.1
      let z := towerIndex L N K i q.1.1
      p' q.1.2 (err l i z) = p q.1.2 (err l i z) := by
    apply he
    exact (forall_levelSites_iff_forall_layerCorner
      hg.isMultiscaleGeometry
      hΩ
      (fun i z ↦ err l i z ∈ tracelessSelfAdjoint n)).mp
        (fun i hi z hz ↦ (mem l hl i hi z hz).2) _ q.2.1
  intro l hl m hm
  have hlm := hlip l hl m hm
  have row (l) (hl : l ∈ ball) :
      𝒞 l = ofFun Z (fun q ↦
        let i := K - layer K Ω q.1.1
        (Z.weight q)⁻¹ • p' q.1.2 (err l i (towerIndex L N K i q.1.1)) -
          (Q' *ᵥ re l) q) := by
    apply congrArg (ofFun Z)
    funext q
    exact congrArg (fun z : ℂ ↦ (Z.weight q)⁻¹ • z - (Q' *ᵥ re l) q)
      (eq l hl q).symm
  rw [row l hl, row m hm]
  exact hlm

end LatticeGauge.LargeField
