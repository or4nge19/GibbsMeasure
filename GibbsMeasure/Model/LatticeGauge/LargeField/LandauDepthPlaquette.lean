/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthAbsorption
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthTraceCoordinates

/-!
# Depth induction with the Landau estimate discharged

For the plaquette divergence, regular mixed data give a representative
provided the normaliser quotient stays on the specified branch and has
the stated Lipschitz bound. The jet constant is independent of depth.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "𝔄" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The traceless matrix case of the real depth induction. The row estimate
fixes the jet constant before choosing the branch and smallness radii. -/
theorem exists_gaugeTransform_twistField_of_regular_plaquette {𝔤 : Submodule ℝ 𝔄}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤)
    (p : κ → 𝔄 →L[ℂ] ℂ) (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : 𝔄) = if i = j then 1 else 0)
    (σ : unitary 𝔄 →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : 𝔄) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : 𝔄)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let d := (Fintype.card ι : ℝ)
    let P := ∑ i, ‖p i‖
    let c := 2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
      (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)
    ∃ B₀ ≥ 1, ∃ η > 0, ∃ δ > 0, ∃ γ > 0, ∃ q ≥ 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ), ν ≤ N → ϱ₀ ≤ ϱ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (k : ℕ), IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → k ≤ K →
    let H := plaquetteDivergence (A := 𝔄) (fun μ ↦ (Pi.single μ 1 : X)) 1
    ∀ (α e : ℝ), 0 ≤ α → 0 ≤ e → 0 < α + e → α + e ≤ γ →
    let β := c * (α + e)
    let t := 5 * d * L * (2 * B₀) * (α + β)
    let x := (L : ℝ) ^ 2 * t
    let r := q * x
    let s := (d * x + 2 * P * r) / η
    let Δ := truncatedDomains Ω
    let reg := fun j ↦ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α)
      (Δ j) K Set.univ
    ∀ (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary 𝔄), toUnitaryLevelField U = W →
    W ∈ reg k → toUnitaryLevelField V ∈ reg k →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K (Δ k) i)),
      ‖(mixedData (Δ k) V i l : 𝔄) - mixedData (Δ k) U i l‖ ≤ e) →
    let w := fun j l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (Δ j) l
    let jet := fun j (Y : FineField ι 𝔄 L N K) ↦ ‖ofFun (covariantGradScaling
      (Pi.single · 1) W (w j) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun z ↦ w j z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : 𝔄))‖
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
      (l : ↥(retainedBonds L N K (Δ j) i)), ‖(mixedData (Δ j) V' i l : 𝔄) -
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
        selfAdjoint.expUnitary (-(⟨y, (htr y.2).1⟩ : selfAdjoint 𝔄))
      let V₁ := twistField W Y
      let TN := fun l ↦ towerNormalizerQuotient contourFamily W (u l) V₁
      let R₀ := fun i z ↦ Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W V₁ i z
      let logU := fun z : unitary 𝔄 ↦ I • localLog ℂ 𝔄 (z : 𝔄)
      let err := fun l i z ↦ logU (TN l i z) - logU (R₀ i z)
      let re := fun (l : ScaledSup F) (z : J) ↦ ((toFun l z).re : ℂ)
      let 𝒞 := fun l ↦ ofFun Z fun z ↦
        let i := K - layer K Ω' z.1.1
        (Z.weight z)⁻¹ • p z.1.2 (err l i (towerIndex L N K i z.1.1)) -
          (Q' *ᵥ re l) z
      let ball := closedBall (0 : ScaledSup F) s
      r < δ → s ≤ η →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i, ‖(R₀ i z : 𝔄) - 1‖ ≤ r) →
      (∀ l ∈ ball, ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
        ‖(TN l i z : 𝔄) - 1‖ < δ ∧ err l i z ∈ 𝔤) ∧
      ∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) →
    ∃ v Y, eqn V v Y ∧ nc k v Y ∧ E k Y ∧ jet k Y ≤ t := by
  intro d P c
  have hg (u) : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ 𝔄 u) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint u (htr hy))
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : 𝔄) = (b j : 𝔄) := (htr (b j).2).1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨B₀, hB₀, C₂, hC₂, ν₁, ϱ₁, ε, hε, δ₁, hδ₁, τ, hτ, bound⟩ :=
    exists_norm_le_of_landau_mixedData (ι := ι) b p hpb σ hCσ hσ hg hU hL ha
  obtain ⟨η, hη, δ, hδ, γ, hγ, q, hq, ϱ₀, ν, step⟩ :=
    exists_gaugeTransform_twistField_of_regular_mixedData (ι := ι) b htr p hp hpb σ hCσ hσ
      hreal (show 2 ≤ L by omega) ha hB₀ hC₂
  let B := ∑ i, ‖(b i : 𝔄)‖
  let T := (L : ℝ) ^ 2 * (5 * d * L * (2 * B₀))
  let C := L * (2 * (d * T + B * ((d * T + 2 * P * (q * T)) / η)))
  have hb : 0 < B₀ := zero_lt_one.trans_le hB₀
  have hT : 0 ≤ T := by unfold T d; positivity
  have hC : 0 ≤ C := by unfold C B P d; positivity
  have hc : 0 ≤ c := by
    have h : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ := sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (show 1 < L by omega)) two_ne_zero))
    unfold c d
    positivity
  let m := min τ (Real.pi / Fintype.card n)
  have hm : 0 < m := by unfold m; positivity
  let γ₁ := min δ₁ (m / (C + 1))
  have hγ₁ : 0 < γ₁ := by unfold γ₁; positivity
  refine ⟨B₀, hB₀, η, hη, δ, hδ, min (min γ ε) (γ₁ / (1 + c)), by positivity,
    q, hq, max ϱ₀ ϱ₁, max ν ν₁, ?_⟩
  intro N K M _ ϱ hN hr X Ω k hΩ h0 hk H α e hα he hpos hsmall β t x r s Δ reg
    U V W hW hu hv hdata w jet J T' Q R E eqn nc close h14
  have hβ : 0 ≤ β := mul_nonneg hc hpos.le
  have hαγ : α + β ≤ γ₁ := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + c)).mp (le_of_le_min_right hsmall)
    unfold β
    linarith only [h, he]
  let S := L * (2 * (d * x + B * s))
  have hSc : S = C * (α + β) := by
    have hx : x = T * (α + β) := by unfold x T t; ring
    unfold S C s r
    rw [hx]
    ring
  have hS : 0 ≤ S := hSc.symm ▸ mul_nonneg hC (add_nonneg hα hβ)
  have hSm : S ≤ m := by
    have hh := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (le_of_le_min_right hαγ)
    rw [hSc]
    linarith only [hh, hα, hβ]
  have hαε := (le_add_of_nonneg_right he).trans
    (le_of_le_min_right (le_of_le_min_left hsmall))
  refine step N K M ϱ (le_of_max_le_left hN) (le_of_max_le_left hr) Ω k hΩ h0 hk H
    (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) α e hα he hpos
    (le_of_le_min_left (le_of_le_min_left hsmall)) U V W hW hu hv hdata
    (fun l ↦ hg (W l)) (fun l ↦ hU (W l)) h14 ?_
  intro j hj hWj V' v Y hV' hclose heq hn hE hval h36 h50
  have hY (l) : (Y l : 𝔄) ∈ 𝔤 := by
    apply hge
    have hlink := congrFun heq l
    rw [← hW] at hlink
    refine mem_tracelessSelfAdjoint_of_gaugeTransform_twistField
      (Pi.single · 1) U V' v Y l hlink ?_
    have hl : 1 ≤ w (j + 1) l := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
    have hnorm : ‖(Y l : 𝔄)‖ ≤ S := (le_mul_of_one_le_left (norm_nonneg _) hl).trans (hval l)
    have hπ := (le_div_iff₀ (by positivity : 0 < (Fintype.card n : ℝ))).mp
      (le_of_le_min_right hSm)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hnorm (Nat.cast_nonneg _)).trans_lt
      (hπ.trans_lt (by linarith only [Real.pi_pos]))
  have hroot : Δ (j + 1) 0 = univ := (truncatedDomains_of_le (Nat.zero_le _)).trans h0
  have h := bound (le_of_max_le_right hN) (le_of_max_le_right hr)
    (isDomainSequence_truncatedDomains hΩ (j + 1)) hroot U V'
    (Matrix.specialUnitaryGroup.toUnitary ∘ v) Y α β S hα hαε hβ
    ((le_add_of_nonneg_left hα).trans (le_of_le_min_left hαγ)) hS (le_of_le_min_left hSm)
  rw [hW] at h
  exact h hWj hV' hclose heq hn hE hY hval h36 h50

/-- The canonical SU(n) instance. The Gram scale can be any nonzero common
squared length, so both unit trace normalisation and the Pauli basis apply.
Conjugation supplies the representation and the scaled trace supplies its coordinates. -/
theorem exists_gaugeTransform_twistField_of_regular_plaquette_traceless
    (b : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    {c₀ : ℂ} (hb : ∀ i j, ((b i : 𝔄) * b j).trace = if i = j then c₀ else 0)
    (hc : c₀ ≠ 0) (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let p := fun i ↦ c₀⁻¹ •
      ((traceLinearMap n ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : 𝔄)).toContinuousLinearMap
    let σ := tracelessAdjointColour b hb hc
    let d := (Fintype.card ι : ℝ)
    let P := ∑ i, ‖p i‖
    let c := 2 + ((L + Fintype.card ι * L : ℕ) : ℝ) + 512 * (d + 1) ^ 3 *
      (L : ℝ) ^ 3 / (1 - ((L : ℝ) ^ 2)⁻¹)
    ∃ B₀ ≥ 1, ∃ η > 0, ∃ δ > 0, ∃ γ > 0, ∃ q ≥ 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ), ν ≤ N → ϱ₀ ≤ ϱ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (k : ℕ), IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → k ≤ K →
    let H := plaquetteDivergence (A := 𝔄) (fun μ ↦ (Pi.single μ 1 : X)) 1
    ∀ (α e : ℝ), 0 ≤ α → 0 ≤ e → 0 < α + e → α + e ≤ γ →
    let β := c * (α + e)
    let t := 5 * d * L * (2 * B₀) * (α + β)
    let x := (L : ℝ) ^ 2 * t
    let r := q * x
    let s := (d * x + 2 * P * r) / η
    let Δ := truncatedDomains Ω
    let reg := fun j ↦ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α)
      (Δ j) K Set.univ
    ∀ (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary 𝔄), toUnitaryLevelField U = W →
    W ∈ reg k → toUnitaryLevelField V ∈ reg k →
    (∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K (Δ k) i)),
      ‖(mixedData (Δ k) V i l : 𝔄) - mixedData (Δ k) U i l‖ ≤ e) →
    let w := fun j l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (Δ j) l
    let jet := fun j (Y : FineField ι 𝔄 L N K) ↦ ‖ofFun (covariantGradScaling
      (Pi.single · 1) W (w j) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun z ↦ w j z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : 𝔄))‖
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
      (l : ↥(retainedBonds L N K (Δ j) i)), ‖(mixedData (Δ j) V' i l : 𝔄) -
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
        selfAdjoint.expUnitary (-(⟨y, (y.2).1⟩ : selfAdjoint 𝔄))
      let V₁ := twistField W Y
      let TN := fun l ↦ towerNormalizerQuotient contourFamily W (u l) V₁
      let R₀ := fun i z ↦ Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W V₁ i z
      let logU := fun z : unitary 𝔄 ↦ I • localLog ℂ 𝔄 (z : 𝔄)
      let err := fun l i z ↦ logU (TN l i z) - logU (R₀ i z)
      let re := fun (l : ScaledSup F) (z : J) ↦ ((toFun l z).re : ℂ)
      let 𝒞 := fun l ↦ ofFun Z fun z ↦
        let i := K - layer K Ω' z.1.1
        (Z.weight z)⁻¹ • p z.1.2 (err l i (towerIndex L N K i z.1.1)) -
          (Q' *ᵥ re l) z
      let ball := closedBall (0 : ScaledSup F) s
      r < δ → s ≤ η →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i, ‖(R₀ i z : 𝔄) - 1‖ ≤ r) →
      (∀ l ∈ ball, ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
        ‖(TN l i z : 𝔄) - 1‖ < δ ∧ err l i z ∈ tracelessSelfAdjoint n) ∧
      ∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) →
    ∃ v Y, eqn V v Y ∧ nc k v Y ∧ E k Y ∧ jet k Y ≤ t := by
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ := tracelessAdjointColour_trace_coordinates b hb hc
  exact exists_gaugeTransform_twistField_of_regular_plaquette (ι := ι) b le_rfl le_rfl
    _ hp hpb _ hCσ hσ hU hL ha

end LatticeGauge.LargeField
