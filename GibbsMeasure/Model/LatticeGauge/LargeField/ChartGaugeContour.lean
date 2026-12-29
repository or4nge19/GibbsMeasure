/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeThreshold
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementReal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing

/-!
# The normalised gauge step at the contour frame

The Green and projection estimates fix the constants before the torus, depth, domains
and background. The normaliser input is the logarithm branch and the Lipschitz bound
on the difference from the linear average in mean units. The size of the inhomogeneous term follows
from the distance of the target to the identity.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {L : ℕ} [NeZero L]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- Uniform real normalised step under the normaliser estimate. The two radii used in
the proof are the supplied radius and the data size divided by the threshold `η`.
The site and derivative weights are `1` and `ℓ`, and the divergence and coarse weights
are `ℓ²` and `ℓ⁻ᵈ`. The bound on the transformed field includes the synthesis norm. -/
theorem existsUnique_normalisedLandauStep (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hreal : ∀ u i j, starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i)
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∃ δ > 0, ∃ ε > 0, ∃ ϱ : ℝ, ∃ ν : ℕ,
    ∀ (N K : ℕ) [NeZero N], ν ≤ N →
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (W : LatticeLink X ι → unitary A),
    IsMultiscaleGeometry L K Ω → Ω 0 = univ → IsContourChoice F →
    (∀ j, 1 ≤ j → j < K → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : X))).dist x y) →
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    (∀ l i j, (σ (W l) : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj (W l) (b j : A))) →
    let w := layerScale L K Ω
    (∀ pl : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤ ε / w pl.site ^ 2) →
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω U Q a
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let Q' := averageOn univ L K Ω Q
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ w q.1.1) (fun _ ↦ hw _) 2 0 (fun _ ↦ le_rfl) 0 0
    let Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    ∀ (A₁ : LatticeLink X ι → selfAdjoint A)
      (R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A)
      (f : ScaledSup Y) (α x₁ r₁ : ℝ),
    let B := ∑ i, ‖(b i : A)‖
    let P := ∑ i, ‖p i‖
    let t := x₁ + 2 * P * r₁ + ‖f‖
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, h𝔤 y.2⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let V₁ := twistField W A₁
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) V₁
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let err := fun l i y ↦ r (TN l i y) - r (R₀ i y)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (err l i (towerIndex L N K i q.1.1)) -
        (Q' *ᵥ re l) q
    let ball := closedBall (0 : ScaledSup E) α
    0 ≤ α → α ≤ η → 0 ≤ x₁ → 0 ≤ r₁ → r₁ < δ → t ≤ η * α →
    (∀ l : LatticeLink X ι, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
    (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W A₁ x‖ ≤ x₁) →
    R *ᵥ toFun f = toFun f → star (toFun f) = toFun f →
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, ‖(R₀ i y : A) - 1‖ ≤ r₁) →
    (∀ l ∈ ball, ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      ‖(TN l i y : A) - 1‖ < δ ∧ err l i y ∈ 𝔤) →
    (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) →
    ∃! l : ScaledSup E, l ∈ ball ∧ star (toFun l) = toFun l ∧ ‖l‖ ≤ t / η ∧
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, TN l i y = R₀ i y) ∧
      ∃ A' : LatticeLink X ι → selfAdjoint A,
        twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u l) V₁ ∧
        (∀ j : LatticeLink X ι, w j.site * ‖(A' j : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) ∧
        R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W A' q.1.1)) = toFun f := by
  obtain ⟨ρ, hρ, δ₀, hδ₀, CV, hCV, C, hC, step⟩ :=
    existsUnique_normalisedLandauStep_of_pointwise b h𝔤 p hp hpb
  obtain ⟨δ₁, hδ₁, hlog⟩ := exists_exp_localLog_eq_of_norm_sub_one_lt A
  obtain ⟨cG, cP, cH, ϱ, ε, ν, hcG, hcP, hcH, hε, frame⟩ :=
    exists_norm_multiscaleLandauOperators_contourFrame_le (ι := ι) σ hCσ hσ hL ha
  let B := ∑ i, ‖(b i : A)‖
  let P := ∑ i, ‖p i‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  let A₀ := P * ((C * Fintype.card ι * (4 * (L : ℝ) ^ 2) + 2 * Real.exp 2) * B)
  obtain ⟨η, hη, small⟩ := exists_threshold_normalisedLandauStep hρ hcG hcP hcH
    (show 0 ≤ A₀ by unfold A₀; positivity) hB hP (mul_nonneg hCV hB)
  refine ⟨η, hη, min δ₀ δ₁, by positivity, ε, hε, max ϱ 1, ν, ?_⟩
  intro N K _ hν X Ω F W hg hΩ hF hsep hW hσW w hpl U Q J R D Q' hw E Y Z
    A₁ R₀ f α x₁ r₁ B' P' t s u V₁ TN r err re 𝒞 ball hα hαη hx hr hrδ ht hA hdA hf hfr
    hR₀ hbranch h𝒞
  have hL₁ : 1 ≤ (L : ℝ) := Nat.one_le_cast.mpr (NeZero.pos L)
  have hw₁ (x : X) : 1 ≤ w x := one_le_pow₀ hL₁
  have hadj (x : X) (μ : ι) : w x ≤ L * w (x - Pi.single μ 1) :=
    layerScale_le_mul hg.one_le (layer_le_add_one_of_torusDist_le hg.nested hsep
      ((torusDist_sub_single_le x μ).trans
        (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ hL₁))))
  obtain ⟨hsupp, hunit, hcorner, hG, hR, hH⟩ :=
    frame N K K Ω hg le_rfl hν (fun j hj hj' x hx' y hy ↦
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (hsep j hj hj' x hx' y hy)) (univ : Finset ι).toList (nodup_toList _)
      (fun i ↦ mem_toList.mpr (mem_univ i)) F hF W ε hε.le le_rfl hpl
  have hQ : Q.map (starRingEnd ℂ) = Q := map_starRingEnd_cellKernelMatrix L K Ω fun c z ↦
    starRingEnd_gaugeAverageKernel_apply_single_eq F K Ω W c z hreal
  have hU (l) := sum_smul_unitaryConj_of_apply_single b (W l) (hW l) p hpb _ (hσW l)
  have run := step Ω F W U Q a hg hΩ hU (fun l ↦ hreal (W l)) hQ hsupp hunit hcorner
    E Y Z w L cG cP cH hL₁ hw₁ hadj (fun _ ↦ pow_zero _) (fun _ ↦ pow_one _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hcG hcP hcH hG hR
    (fun g d hd hy ↦ hH g d hd fun j ↦ by
      have hh := hy j
      change (w j.1.1)⁻¹ ^ Fintype.card ι * ‖g j‖ ≤ d at hh
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos (hw _) _)] at hh
      exact hh.trans_eq (mul_comm _ _)) A₁ R₀ f
  have hu₀ : u 0 = 1 := by
    funext x
    have hs : s 0 x = 0 := by
      apply Subtype.ext
      simp [s]
    simp [u, hs]
  have hTN₀ (i : ℕ) (hi : i ≤ K) (y) : TN 0 i y = 1 := by
    unfold TN towerNormalizerQuotient
    rw [hu₀, gaugeTransform_one, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
      levelGaugeN_eq _ hi, Pi.one_apply, mul_one, inv_mul_cancel]
  have hr₀ (i) (hi : i ≤ K) (y) (hy : y ∈ levelSites L N K Ω i) :
      ‖err 0 i y‖ ≤ 2 * r₁ := by
    have hh := hR₀ i hi y hy
    have hn := (hlog _ (hh.trans_lt (hrδ.trans_le (min_le_right _ _)))).2
    unfold err r
    rw [hTN₀ i hi, show ((1 : unitary A) : A) = 1 from rfl, (localLog_spec ℂ A).2.1,
      smul_zero, zero_sub, norm_neg,
      norm_smul, norm_I, one_mul]
    exact hn.trans (mul_le_mul_of_nonneg_left hh zero_le_two)
  have hc : ‖𝒞 0‖ ≤ 2 * P * r₁ := by
    have h₀ : re 0 = 0 := by funext q; simp [re]
    have hc' := (forall_levelSites_iff_forall_layerCorner hg hΩ
      (fun i y ↦ ‖err 0 i y‖ ≤ 2 * r₁)).mp hr₀
    refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun q ↦ ?_, fun j ↦ isEmptyElim j⟩
    have hpi : ‖p q.1.2‖ ≤ P :=
      single_le_sum (f := fun i ↦ ‖p i‖) (fun _ _ ↦ norm_nonneg _) (mem_univ _)
    simp only [𝒞, toFun_ofFun, h₀, mulVec_zero, Pi.zero_apply, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Z.weight_pos q)),
      mul_inv_cancel_left₀ (Z.weight_pos q).ne']
    refine ((p q.1.2).le_opNorm _).trans ?_
    exact (mul_le_mul hpi (hc' _ q.2.1) (norm_nonneg _) hP).trans_eq (by ring)
  let good (l : ScaledSup E) := star (toFun l) = toFun l ∧
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, TN l i y = R₀ i y) ∧
    ∃ A' : LatticeLink X ι → selfAdjoint A,
      twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u l) V₁ ∧
      (∀ j : LatticeLink X ι, w j.site * ‖(A' j : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) ∧
      R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W A' q.1.1)) = toFun f
  have ht₀ : 0 ≤ t := by change 0 ≤ x₁ + 2 * P * r₁ + ‖f‖; positivity
  have solve (β : ℝ) (hb : 0 ≤ β) (hbα : β ≤ α) (htb : t ≤ η * β) :
      ∃! l, l ∈ closedBall (0 : ScaledSup E) β ∧ good l := by
    have sub : closedBall (0 : ScaledSup E) β ⊆ ball := closedBall_subset_closedBall hbα
    change x₁ + 2 * P * r₁ + ‖f‖ ≤ η * β at htb
    have hr' : 0 ≤ 2 * P * r₁ := by positivity
    have hf' := norm_nonneg f
    obtain ⟨hs, hn, hl, hm⟩ := small β x₁ ‖𝒞 0‖ ‖f‖ η hb (hbα.trans hαη) hx (by linarith)
      (norm_nonneg _) (by linarith) hf' (by linarith) hη.le le_rfl
    have eA : A₀ * (x₁ + 2 * B * β) =
        P * ((C * Fintype.card ι * (4 * (L : ℝ) ^ 2) + 2 * Real.exp 2) *
          (x₁ + 2 * B * β) * B) := by unfold A₀; ring
    rw [eA] at hl hm
    exact run β x₁ η hb hx hη.le hs hA hdA hf hfr
      (fun l h i hi y hy ↦
        ⟨(hbranch l (sub h) i hi y hy).1.trans_le (min_le_left _ _),
          (hR₀ i hi y hy).trans_lt (hrδ.trans_le (min_le_left _ _)),
          (hbranch l (sub h) i hi y hy).2⟩)
      (fun l h m h' ↦ h𝒞 l (sub h) m (sub h')) hn hl hm
  have hrad : t / η ≤ α := (div_le_iff₀ hη).mpr (ht.trans_eq (mul_comm _ _))
  obtain ⟨l, ⟨hl, hlr, hlq, hlA⟩, _⟩ := solve (t / η) (by positivity) hrad
    (by rw [mul_div_cancel₀ _ hη.ne'])
  have hl' : l ∈ ball := closedBall_subset_closedBall hrad hl
  refine ⟨l, ⟨hl', hlr, mem_closedBall_zero_iff.mp hl, hlq, hlA⟩, ?_⟩
  rintro m ⟨hm, hmr, -, hmq, hmA⟩
  exact (solve α hα le_rfl ht).unique ⟨hm, hmr, hmq, hmA⟩ ⟨hl', hlr, hlq, hlA⟩

end LatticeGauge
