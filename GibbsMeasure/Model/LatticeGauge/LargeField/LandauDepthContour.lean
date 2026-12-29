/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionExpansion
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthAxial
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthTarget
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthThreshold
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground

/-!
# The normalised Landau representative from regular mixed data

The axial gauge gives one representative for the whole induction. At each depth the
real contour step solves the projected equation with zero forcing and the prescribed
normaliser quotient. An exponential in the chosen traceless colour space lifts to
the special unitary group. The result uses two estimates as hypotheses, the branch
and Lipschitz bounds on the ball and the absorbed a priori estimate on its output.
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

/-- Uniform real depth induction. The jet uses the larger layer of the two ends of
each link. The projection uses the contour kernel on the truncated geometry at
ambient tower depth. The estimates are needed only at steps actually taken. -/
theorem exists_gaugeTransform_twistField_of_regular_mixedData {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (p : κ → A →L[ℂ] ℂ) (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hreal : ∀ u i j, starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i)
    (hL : 2 ≤ L) {a B₀ C₂ : ℝ} (ha : 0 < a) (hB₀ : 1 ≤ B₀) (hC₂ : 0 ≤ C₂) :
    let d := (Fintype.card ι : ℝ)
    let B := ∑ i, ‖(b i : A)‖
    let P := ∑ i, ‖p i‖
    let c := 2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
      (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)
    ∃ η > 0, ∃ δ > 0, ∃ γ > 0, ∃ q ≥ 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ), ν ≤ N → ϱ₀ ≤ ϱ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (k : ℕ), IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → k ≤ K →
    ∀ (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A),
    (∀ u V l, ‖H (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      u V) l‖ = ‖H V l‖) →
    ∀ (α e : ℝ), 0 ≤ α → 0 ≤ e → 0 < α + e → α + e ≤ γ →
    let β := c * (α + e)
    let t := 5 * d * L * (2 * B₀) * (α + β)
    let x := (L : ℝ) ^ 2 * t
    let r := q * x
    let s := (d * x + 2 * P * r) / η
    let S := L * (2 * (d * x + B * s))
    let Δ := truncatedDomains Ω
    let reg := fun j ↦ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α)
      (Δ j) K Set.univ
    ∀ (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary A), toUnitaryLevelField U = W →
    W ∈ reg k → toUnitaryLevelField V ∈ reg k →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K (Δ k) i)),
      ‖(mixedData (Δ k) V i l : A) - mixedData (Δ k) U i l‖ ≤ e) →
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    (∀ l i j, (σ (W l) : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj (W l) (b j : A))) →
    let w := fun j l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (Δ j) l
    let jet := fun j (Y : FineField ι A L N K) ↦ ‖ofFun (covariantGradScaling
      (Pi.single · 1) W (w j) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun z ↦ w j z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let T := fun l ↦ σ (W l)
    let Q := fun j ↦ cellKernelMatrix L K (Δ j)
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K (Δ j) W c z σ)
    let R := fun j ↦ multiscaleLandauProjection univ L K (Δ j) T (Q j) a
    let E := fun j Y ↦ R j *ᵥ (fun z ↦ p z.1.2
      (backgroundDivergence (Pi.single · 1) W Y z.1.1)) = 0
    let eqn := fun (V' : LevelField ι n L N K) (v : X → SU) Y ↦
      toUnitaryLevelField V' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y)
    let nc := fun j (v : X → SU) Y ↦ ∀ i ≤ K, ∀ z ∈ levelSites L N K (Δ j) i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W (twistField W Y) i z = 1
    let close := fun j (V' : LevelField ι n L N K) ↦ ∀ (i : Fin (K + 1))
      (l : ↥(retainedBonds L N K (Δ j) i)), ‖(mixedData (Δ j) V' i l : A) -
        mixedData (Δ j) U i l‖ < β
    (∀ j < k, ∀ V' v Y, toUnitaryLevelField V' ∈ reg j → close j V' →
      eqn V' v Y → nc j v Y → E j Y → jet (j + 1) Y ≤ x →
      let Ω' := Δ (j + 1)
      let D := (torusDiffMatrix T).submatrix id (Subtype.val : J → X × κ)
      let Q' := averageOn univ L K Ω' (Q (j + 1))
      let g := layerScale L K Ω'
      let hg := fun z ↦ layerScale_pos (k := K) (Ω := Ω') (NeZero.pos L) z
      let F := ScaledSupData.ofScale (fun z : J ↦ g z.1.1) (fun _ ↦ hg _) 0
        (fun z ↦ g z.1.1) (fun _ ↦ (hg _).le) 1 D.mulVecLin
      let Z : ScaledSupData ℂ (CornerIndex L K Ω' univ κ) Empty ℂ := ScaledSupData.ofScale
        (fun z ↦ (g z.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hg _)) (Fintype.card ι)
        0 (fun _ ↦ le_rfl) 0 0
      let u := fun (l : ScaledSup F) (z : X) ↦
        let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(z, i), mem_univ z⟩).re)
        selfAdjoint.expUnitary (-(⟨y, (htr y.2).1⟩ : selfAdjoint A))
      let V₁ := twistField W Y
      let TN := fun l ↦ towerNormalizerQuotient contourFamily W (u l) V₁
      let R₀ := fun i z ↦ Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W V₁ i z
      let logU := fun z : unitary A ↦ I • localLog ℂ A (z : A)
      let err := fun l i z ↦ logU (TN l i z) - logU (R₀ i z)
      let re := fun (l : ScaledSup F) (z : J) ↦ ((toFun l z).re : ℂ)
      let 𝒞 := fun l ↦ ofFun Z fun z ↦
        let i := K - layer K Ω' z.1.1
        (Z.weight z)⁻¹ • p z.1.2 (err l i (towerIndex L N K i z.1.1)) -
          (Q' *ᵥ re l) z
      let ball := closedBall (0 : ScaledSup F) s
      r < δ → s ≤ η →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i, ‖(R₀ i z : A) - 1‖ ≤ r) →
      (∀ l ∈ ball, ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
        ‖(TN l i z : A) - 1‖ < δ ∧ err l i z ∈ 𝔤) ∧
      ∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) →
    (∀ j < k, W ∈ reg (j + 1) → ∀ V' v Y, toUnitaryLevelField V' ∈ reg (j + 1) →
      close (j + 1) V' → eqn V' v Y → nc (j + 1) v Y → E (j + 1) Y →
      (∀ l, w (j + 1) l * ‖(Y l : A)‖ ≤ S) →
      36 * (d * L ^ 3) * B₀ * S ≤ 1 / 2 → 50 * (d * L ^ 3) * S ≤ 1 →
      jet (j + 1) Y ≤ B₀ * (4 * α + 2 * (2 * d * L * β) + 2 * (1 + C₂) * S ^ 2 +
        20 * (d * L ^ 3) * α * S)) →
    ∃ v Y, eqn V v Y ∧ nc k v Y ∧ E k Y ∧ jet k Y ≤ t := by
  intro d B P c
  have hd : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hL₁ : 1 ≤ (L : ℝ) := Nat.one_le_cast.mpr (NeZero.pos L)
  have hc : 0 ≤ c := by
    have hg : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ := sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (show 1 < L by omega)) two_ne_zero))
    unfold c d
    positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := fun _ hy ↦ (htr hy).1
  obtain ⟨η, hη, δ, hδ, ε, hε, ϱ₁, ν₁, step⟩ :=
    existsUnique_normalisedLandauStep (ι := ι) b h𝔤 p hp hpb σ hCσ hσ hreal hL ha
  obtain ⟨ν₂, ϱ₂, ε₂, hε₂, τ, hτ, q, hq, target⟩ :=
    exists_norm_mul_towerNewNormalizer_sub_one_le (ι := ι) A hL
  obtain ⟨ε₃, hε₃, axial⟩ := exists_isDomainRelativeAxial_and_norm_sub_lt (ι := ι) (n := n) hL
  obtain ⟨_cG, _cP, _cH, ϱ₄, ε₄, ν₄, -, -, -, hε₄, frame⟩ :=
    exists_norm_multiscaleLandauOperators_contourFrame_le (ι := ι) σ hCσ hσ hL ha
  obtain ⟨γ, hγ, small⟩ := exists_threshold_landauDepth hd hL₁ hB₀ hC₂ hq hP hB hη hδ hτ
  refine ⟨η, hη, δ, hδ, min (min (min ε ε₂) (min ε₃ ε₄)) (γ / (1 + c)), by positivity,
    q, hq, max (max ϱ₁ ϱ₂) (max (max ((d + 1) * L) 1) ϱ₄), max (max ν₁ ν₂) (max 3 ν₄), ?_⟩
  intro N K M _ ϱ hN hϱ X Ω k hΩ h0 hk H hH α e hα he hpos hsmall β t x r s S Δ reg
    U V W hW hu hv hdata hstable hσW w jet J T Q R E eqn nc close h14 hA
  simp only [max_le_iff] at hN hϱ
  obtain ⟨⟨hn₁, hn₂⟩, hn₃, hn₄⟩ := hN
  obtain ⟨⟨hϱ₁, hϱ₂⟩, ⟨hϱ₃, hϱ0⟩, hϱ₄⟩ := hϱ
  simp only [le_min_iff] at hsmall
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₃, ha₄⟩, hγ'⟩ := hsmall
  have hβ : 0 ≤ β := mul_nonneg hc hpos.le
  have hαγ : α + β ≤ γ := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + c)).mp hγ'
    unfold β
    linarith only [h, he]
  obtain ⟨hβ₂, hxτ, hrδ, hsη, h36, h50, hbound⟩ := small α β hα hβ hαγ
  have ht : 0 ≤ t := by
    have := lt_of_lt_of_le zero_lt_one hB₀
    unfold t d
    positivity
  have hx : 0 ≤ x := mul_nonneg (sq_nonneg _) ht
  have hr : 0 ≤ r := mul_nonneg hq hx
  have hdx : 0 ≤ d * x := mul_nonneg (zero_le_one.trans hd) hx
  have hs : 0 ≤ s := by unfold s; positivity
  have hΔ (j) : IsDomainSequence L N K M ϱ (Δ j) := isDomainSequence_truncatedDomains hΩ j
  have hroot (j) : Δ j 0 = univ := (truncatedDomains_of_le (Nat.zero_le j)).trans h0
  have hreg (j) (hj : j ≤ k) : reg k ⊆ reg j := by
    refine domainRegularSet_subset_of_le NeZero.one_le hα le_rfl (fun i ↦ ?_) le_rfl
    unfold Δ truncatedDomains
    split_ifs <;> first | exact le_rfl | exact empty_subset _ | omega
  have hpl (j) (hj : j ≤ k) (a' : ℝ) (ha' : α + e ≤ a')
      (pl : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        a' / layerScale L K (Δ j) pl.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le
      (hpos.le.trans ha') (fun _ _ ↦ (le_add_of_nonneg_right he).trans ha') (hreg j hj hu) pl
  have sep (j) {ρ : ℝ} (hρ : ρ ≤ ϱ) :
      ∀ i, 1 ≤ i → i < K → ∀ y ∉ Δ j i, ∀ z ∈ Δ j (i + 1), ρ * (L : ℝ) ^ i <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : X))).dist y z :=
    fun i _ hiK y hy z hz ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρ (by positivity))
      ((hΔ j).separated i hiK y hy z hz)
  have hE (Y : FineField ι A L N K) : E 0 Y := by
    obtain ⟨-, hunit, hcorner, -⟩ := frame N K K (Δ 0) (hΔ 0).isMultiscaleGeometry le_rfl
      hn₄ (sep 0 hϱ₄) (univ : Finset ι).toList (nodup_toList _) (fun i ↦ mem_toList.mpr
        (mem_univ i)) contourFamily isContourChoice_contourFamily W ε₄ hε₄.le le_rfl
        (hpl 0 (Nat.zero_le _) ε₄ ha₄)
    refine multiscaleLandauProjection_gaugeAverageKernel_mulVec_eq_zero_of_layer
      (hΔ 0).isMultiscaleGeometry contourFamily W σ T hunit hcorner (fun y _ hy ↦ ?_)
    apply (hy ?_).elim
    rw [show Δ 0 = truncatedDomains Ω 0 from rfl, layer_truncatedDomains (Nat.zero_le K)]
    exact Nat.eq_zero_of_le_zero (layer_le _ _ _)
  have hU : toUnitaryLevelField U ∈ reg k := hW.symm ▸ hu
  obtain ⟨u₀, hu₀, -, -, hnear, hmix⟩ :=
    axial hn₃ (hΔ k) (hroot k) hϱ₃ H hH hα he hpos ha₃ U V hU hv hdata
  let V' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₀ V
  have hV' : toUnitaryLevelField V' ∈ reg k :=
    (toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff hH u₀ V).2 hv
  have hm (j) (hj : j ≤ k) : close j V' := by
    have heq : truncatedDomains (Δ k) j = Δ j := by
      funext i
      unfold Δ truncatedDomains
      split_ifs <;> first | rfl | omega
    have h := hmix j
    rw [heq] at h
    exact h
  have hπ := pi_mul_le_of_le_of_one_le hd hL₁ hB₀ hα hβ le_rfl
  have run := exists_gaugeTransform_twistField_of_normalisedLandauStep contourFamily hΩ hk
    U V' W hW E hE (S := S) hβ hβ₂ hπ hbound (fun l ↦ (hnear l).le)
  suffices ∃ v Y, eqn V' v Y ∧ nc k v Y ∧ E k Y ∧ jet k Y ≤ t by
    obtain ⟨v, Y, heq, hn, hproj, hjet⟩ := this
    obtain ⟨h₁, h₄⟩ := gaugeTransform_inv_mul_and_normaliser_of_towerLift_eq_one u₀ v
      (twistField W Y) V (towerNewNormalizer contourFamily W (twistField W Y)) heq hn hu₀
    exact ⟨u₀⁻¹ * v, Y, h₁, h₄, hproj, hjet⟩
  refine run ?_ (fun j hj v Y heq hn hproj hval ↦ hA j hj (hreg _ hj hu) V' v Y
    (hreg _ hj hV') (hm _ hj) heq hn hproj hval h36 h50)
  intro j hj v Y heq hn hproj hjet
  have hj' : j ≤ k := Nat.le_of_lt hj
  have hy (l) : w (j + 1) l * ‖(Y l : A)‖ ≤ x :=
    (weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W
      (w := w (j + 1)) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun z ↦ w (j + 1) z.1 ^ 2) (fun _ ↦ sq_nonneg _) (fun l ↦ (Y l : A)) l).trans hjet
  let R₀ := fun i z ↦ Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
    towerNewNormalizer contourFamily W (twistField W Y) i z
  have htarg := target hn₂ hϱ₂ hΩ j W (Matrix.specialUnitaryGroup.toUnitary ∘ v) Y x
    hx hxτ (hpl _ hj ε₂ ha₂) hy hn
  obtain ⟨hbranch, hlip⟩ := h14 j hj V' v Y (hreg _ hj' hV') (hm j hj') heq hn hproj hjet
    hrδ hsη htarg
  have HG := (hΔ (j + 1)).isMultiscaleGeometry
  have runP := step N K hn₁ (Δ (j + 1)) contourFamily W HG (hroot _) isContourChoice_contourFamily
    (sep _ hϱ₁) hstable hσW (hpl _ hj ε ha₁) Y R₀ 0 s (d * x) r hs hsη hdx hr hrδ
    (by rw [norm_zero, add_zero]; exact le_of_eq (mul_div_cancel₀ _ hη.ne').symm)
    (fun l ↦ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL₁ (le_max_left _ _)) (norm_nonneg _)).trans
        ((hy l).trans (le_mul_of_one_le_left hx hd)))
    (fun z ↦ (norm_backgroundDivergence_le_covariantGradScaling_linkLayer
      (Pi.single · 1) W Y (L := L) K (Δ (j + 1)) z).trans
        (mul_le_mul_of_nonneg_left hjet (Nat.cast_nonneg _)))
    (Matrix.mulVec_zero _) (star_zero _) htarg hbranch hlip
  obtain ⟨l, ⟨hl, -, -, hq', Z, hz, hz', hR⟩, -⟩ := runP
  let y (z : X) := b.equivFun.symm fun i ↦ (toFun l ⟨(z, i), mem_univ z⟩).re
  let g (z : X) := selfAdjoint.expUnitary (-(⟨y z, h𝔤 (y z).2⟩ : selfAdjoint A))
  have hg (z : X) : g z ∈ Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n)) :=
    Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary
      (-(⟨y z, htr (y z).2⟩ : tracelessSelfAdjoint n))
  choose u hu' using hg
  have hcomp : Matrix.specialUnitaryGroup.toUnitary ∘ u = g := funext hu'
  refine ⟨u, Z, ?_, fun i hi z hzi ↦ ?_, hR, fun l' ↦ ?_⟩
  · rw [hcomp]
    exact hz
  · rw [hcomp]
    exact (hq' i hi z hzi).symm
  · have hscale := pow_linkLayer_le_mul_layerScale HG (hΔ _).separated_of_one_le hϱ0 l'
    refine (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hz' l').trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB)) zero_le_two

end LatticeGauge.LargeField
