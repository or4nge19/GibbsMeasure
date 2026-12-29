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

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeCoefficients

/-!
# The projected Landau iteration on a uniform ball

Fix the linear operators once. The iteration is a contraction for each admissible
incoming field, target and source. Its analytic dependence requires the branches
of the transformed link and of the normaliser logarithms only at the tested point.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A}
  {L : ℕ} [NeZero L]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The iteration with an arbitrary contour choice. Any real solution of the
two equations in the ball is a fixed point, without an extra size condition
on that solution or its link logarithm. -/
theorem exists_normalisedLandauStep_contraction (b : Module.Basis κ ℝ 𝔤)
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
    let Link := FineField ι A L N K
    let Target := (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, h𝔤 y.2⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let output := fun (B : Link) l j ↦ Unitary.argSelfAdjoint
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u l) (twistField W B) j * (W j)⁻¹)
    let T := fun (B : Link) l ↦ towerNormalizerQuotient F W (u l) (twistField W B)
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let C := fun (B : Link) (R₀ : Target) l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      let z := towerIndex L N K i q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (r (T B l i z) - r (R₀ i z)) - (Q' *ᵥ re l) q
    ∃ Φ : Link → Target → ScaledSup Y → ScaledSup E → ScaledSup E,
    ∀ (A₁ : Link) (R₀ : Target) (f : ScaledSup Y) (α x₁ r₁ : ℝ),
    let ball := closedBall (0 : ScaledSup E) α
    let 𝒞 := C A₁ R₀
    0 ≤ α → α ≤ η → 0 ≤ x₁ → 0 ≤ r₁ → r₁ < δ →
    x₁ + 2 * (∑ i, ‖p i‖) * r₁ + ‖f‖ ≤ η * α →
    (∀ l : LatticeLink X ι, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
    (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W A₁ x‖ ≤ x₁) →
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, ‖(R₀ i y : A) - 1‖ ≤ r₁) →
    (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) →
    (∀ l ∈ ball, ∀ m ∈ ball, ‖Φ A₁ R₀ f l - Φ A₁ R₀ f m‖ ≤ 1 / 2 * ‖l - m‖) ∧
    ∀ l ∈ ball,
    (star (toFun l) = toFun l → (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, T A₁ l i y = R₀ i y) →
      R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (output A₁ l) q.1.1)) =
        toFun f → Φ A₁ R₀ f l = l) ∧
    ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D}
      (B : D → Link) (R' : D → Target) (g : D → ScaledSup Y) (m : D → ScaledSup E),
    m x = l → AnalyticAt ℝ (fun d ↦ toFun (m d)) x →
    AnalyticAt ℝ (fun d ↦ toFun (g d)) x → AnalyticAt ℝ (fun d ↦ output (B d) (m d)) x →
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun d ↦ r (T (B d) (m d) i y) - r (R' d i y)) x) →
    AnalyticAt ℝ (fun d ↦ toFun (Φ (B d) (R' d) (g d) (m d))) x := by
  obtain ⟨ρV, hρV, CV, hCV, hV⟩ := exists_scaledSup_linkChart_multiplier b h𝔤 p hp
  obtain ⟨ρA, hρA, C, hC, hsource⟩ := exists_scaledSup_linkChart_source p hp
  let ρ := min ρV (min ρA 1)
  have hρ : 0 < ρ := by unfold ρ; positivity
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
  refine ⟨η, hη, δ₁, by positivity, ε, hε, max ϱ 1, ν, ?_⟩
  intro N K _ hν X Ω F W hg hΩ hF hsep hW hσW w hpl U Q J R D Q' hw E Y Z
    Link Target s u output T r re rem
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
  have hU (l) := sum_smul_unitaryConj_of_apply_single b (W l) (hW l) p hpb _ (hσW l)
  have hD := map_starRingEnd_torusDiffMatrix (U := U) (fun l ↦ hreal (W l))
  obtain ⟨s', hdef, hs₀, _, hs, hd, hΔ⟩ := exists_scaledSup_gaugeDirection_synthesis
    b h𝔤 W U hU hD E w (fun x ↦ (hw x).le) (fun _ ↦ pow_zero _) (fun _ ↦ pow_one _)
    (fun _ ↦ rfl)
  have es : s' = s := funext fun l ↦ funext fun x ↦ Subtype.ext (hdef l x)
  subst s'
  have hwY (x : X) (hx : x ∈ univ) (i j : κ) :
      Y.weight ⟨(x, i), hx⟩ = Y.weight ⟨(x, j), hx⟩ := rfl
  obtain ⟨V, hVeq, hVb⟩ := hV univ Y hwY
  have hh (g : CornerIndex L K Ω univ κ → ℂ) (d : ℝ) (hd : 0 ≤ d)
      (hy : ∀ q, Z.weight q * ‖g q‖ ≤ d) :=
    hH g d hd fun j ↦ by
      have h := hy j
      change (w j.1.1)⁻¹ ^ Fintype.card ι * ‖g j‖ ≤ d at h
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos (hw _) _)] at h
      exact h.trans_eq (mul_comm _ _)
  have hE (q) : E.weight q = 1 := pow_zero _
  have hDw (j) : E.derWeight j = w j.1.1 := pow_one _
  obtain ⟨G, H, P', K', hGd, hHd, hPd, hKd, hGn, hHn, hPn, hKn⟩ :=
    exists_scaledSup_multiscaleLandauOperators (U := U) (Q := Q) (a := a)
      (L := L) (k := K) (Ω := Ω) univ (SE := E) (SY := Y) (SZ := Z) hcG hcH hcP hcH
      (fun g t ht hy _ ↦ by
        simp only [hE, one_mul, hDw]
        exact hG g t ht hy)
      (fun g t ht hy _ ↦ by
        simp only [hE, one_mul, hDw]
        exact ⟨(hh g t ht hy).1, (hh g t ht hy).2.1⟩)
      (fun g t _ hy _ ↦ ⟨hR g t hy, fun j ↦ isEmptyElim j⟩)
      (fun g t ht hy _ ↦ ⟨(hh g t ht hy).2.2, fun j ↦ isEmptyElim j⟩)
  let src := fun A₁ l ↦ ofFun Y fun q ↦ p q.1.2
    (backgroundDivergence (Pi.single · 1) W (output A₁ l) q.1.1 +
      fderiv ℂ (fun h ↦ linkChart (-(s l q.1.1 : A)) 0 (-((s l q.1.1 : A) + h))) 0
        (backgroundDivergence (Pi.single · 1) W
          (gaugeDirection (Pi.single · 1) W (s l)) q.1.1))
  let Φ := fun A₁ R₀ (f : ScaledSup Y) l ↦
    let z := -(rem A₁ R₀ l)
    H z + G (Ring.inverse (1 + P' ∘L V (s l) ∘L P')
      (f - P' (K' z + V (s l) (K' z) + src A₁ l)))
  refine ⟨Φ, ?_⟩
  intro A₁ R₀ f α x₁ r₁ ball 𝒞 hα hαη hx hr hrδ ht hA hdA hR₀ h𝒞
  let TN := T A₁
  let err := fun l i y ↦ r (TN l i y) - r (R₀ i y)
  have hu₀ : u 0 = 1 := by
    funext x
    have hs : s 0 x = 0 := by
      apply Subtype.ext
      simp [s]
    simp [u, hs]
  have hTN₀ (i : ℕ) (hi : i ≤ K) (y) : TN 0 i y = 1 := by
    unfold TN T towerNormalizerQuotient
    rw [hu₀, gaugeTransform_one, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
      levelGaugeN_eq _ hi, Pi.one_apply, mul_one, inv_mul_cancel]
  have hr₀ (i) (hi : i ≤ K) (y) (hy : y ∈ levelSites L N K Ω i) :
      ‖err 0 i y‖ ≤ 2 * r₁ := by
    have hh := hR₀ i hi y hy
    have hn := (hlog _ (hh.trans_lt hrδ)).2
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
    simp only [𝒞, rem, toFun_ofFun, h₀, mulVec_zero, Pi.zero_apply, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Z.weight_pos q)),
      mul_inv_cancel_left₀ (Z.weight_pos q).ne']
    refine ((p q.1.2).le_opNorm _).trans ?_
    exact (mul_le_mul hpi (hc' _ q.2.1) (norm_nonneg _) hP).trans_eq (by ring)
  have h₀ : 0 ≤ 2 * P * r₁ := by positivity
  change x₁ + 2 * P * r₁ + ‖f‖ ≤ η * α at ht
  have hf := norm_nonneg f
  obtain ⟨hts, hN, hL', hM⟩ := small α x₁ ‖𝒞 0‖ ‖f‖ η hα hαη hx (by linarith)
    (norm_nonneg _) (by linarith) hf (by linarith) hη.le le_rfl
  have htV := le_of_le_min_left hts
  have htA := le_of_le_min_left (le_of_le_min_right hts)
  have ht1 := le_of_le_min_right (le_of_le_min_right hts)
  obtain ⟨A', aE, haeq, hsrc⟩ := hsource (Pi.single · 1) W A₁ s univ Y w L B α x₁
    hL₁ hB hα hx htA (fun _ ↦ rfl) hw₁ hadj hA hdA hs₀ hs hd
  have hout (l) (hl : l ∈ ball) : output A₁ l = A' (s l) := by
    funext j
    have hz := (le_mul_of_one_le_left (norm_nonneg _) (hw₁ j.site)).trans ((hsrc l hl).2.1 j)
    unfold output
    rw [← (hsrc l hl).1, twistField, mul_inv_cancel_right]
    apply argSelfAdjoint_expUnitary
    change ‖(A' (s l) j : A)‖ < Real.pi
    linarith only [hz, mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB,
      ht1, Real.pi_gt_three, mul_nonneg hB hα]
  have hsa (l) (hl : l ∈ ball) (x) : ‖(s l x : A)‖ ≤ B * α := by
    have h : ‖(s l x : A)‖ ≤ B * ‖l‖ := by simpa [hs₀] using hs l 0 x
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB)
  have hsv (l) (hl : l ∈ ball) (x) : ‖(s l x : A)‖ ≤ ρV :=
    (hsa l hl x).trans (by linarith only [htV, hx, mul_nonneg hB hα])
  have he (l) (hl : l ∈ ball) : src A₁ l = aE (s l) := by
    apply (equiv Y).injective
    funext q
    simp only [equiv_apply, src, toFun_ofFun, haeq, hout l hl]
  have hVs (l) (hl : l ∈ ball) : ‖V (s l)‖ ≤ CV * B * α := by
    rw [mul_assoc]
    exact (hVb _ (hsv l hl)).2.1 _ (by positivity) (hsa l hl)
  let ℓ := P * ((C * Fintype.card ι * (4 * (L : ℝ) ^ 2) + 2 * Real.exp 2) *
    (x₁ + 2 * B * α) * B)
  have hℓ : 0 ≤ ℓ := by unfold ℓ; positivity
  rw [show A₀ * (x₁ + 2 * B * α) = ℓ by unfold A₀ ℓ; ring] at hL' hM
  constructor
  · refine (mapsTo_and_norm_sub_le_of_projected (G := G) (H := H) (P := P') (K := K')
      (f := f) (T := Φ A₁ R₀ f) (r := fun l ↦ -(𝒞 l)) (V := fun l ↦ V (s l)) (a := src A₁)
      (α := α) (ℓr := η) (ℓa := ℓ) (ℓV := CV * B) (v := CV * B * α)
      (br := ‖𝒞 0‖ + η * α) (ba := P * x₁ + ℓ * α) (fun _ ↦ rfl)
      hGn hHn hPn hKn ?_ ?_ ?_ hVs ?_ ?_ hN hL' hM).2
    · intro l hl m hm
      rw [neg_sub_neg, norm_sub_rev]
      exact h𝒞 l hl m hm
    · intro l hl m hm
      rw [he l hl, he m hm]
      exact (hsrc l hl).2.2.2.2 m hm
    · intro l hl m hm
      rw [mul_assoc]
      exact (hVb _ (hsv l hl)).2.2 _ (hsv m hm) _ (by positivity) (hs l m)
    · intro l hl
      rw [norm_neg]
      have h := h𝒞 l hl 0 (mem_closedBall_self hα)
      rw [sub_zero] at h
      exact (norm_le_norm_sub_add _ (𝒞 0)).trans (by
        rw [add_comm]
        exact add_le_add le_rfl
          (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hη.le)))
    · intro l hl
      rw [he l hl]
      exact (hsrc l hl).2.2.2.1.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hℓ))
  intro l hl
  have hu := (ContinuousLinearMap.isUnit_one_add_comp_comp_and_norm_ringInverse_le
    (P := P') (V := V (s l)) ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hPn 2)
      (hVs l hl) (norm_nonneg _) (sq_nonneg _)).trans hN)).1
  have hz (q : CornerIndex L K Ω univ κ) :
      towerIndex L N K (K - layer K Ω q.1.1) q.1.1 ∈
        levelSites L N K Ω (K - layer K Ω q.1.1) :=
    (forall_levelSites_iff_forall_layerCorner hg hΩ
      (fun i y ↦ y ∈ levelSites L N K Ω i)).mp (fun _ _ _ hy ↦ hy) _ q.2.1
  constructor
  · intro hlr hq hdiv
    let Δ := laplacianOn univ U
    let d := ofFun Y (Δ *ᵥ toFun l)
    let z := -(𝒞 l)
    have er : re l = toFun l :=
      funext fun q ↦ Complex.conj_eq_iff_re.mp (congrFun hlr q)
    have eq : Q' *ᵥ toFun l = toFun z := by
      funext q
      simp only [z, 𝒞, rem, toFun_neg, toFun_ofFun, Pi.neg_apply, er,
        hq _ (Nat.sub_le _ _) _ (hz q), sub_self, map_zero, smul_zero, zero_sub, neg_neg]
    have hsrc' : toFun (d + V (s l) d + src A₁ l) =
        fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (output A₁ l) q.1.1) := by
      funext q
      let x := q.1.1
      let y := backgroundDivergence (Pi.single · 1) W
        (gaugeDirection (Pi.single · 1) W (s l)) x
      have hsum : ∑ i, toFun d ⟨(x, i), mem_univ x⟩ • (b i : A) = -y :=
        hΔ l hlr x
      have hy : p q.1.2 (∑ i, toFun d ⟨(x, i), mem_univ x⟩ • (b i : A)) = toFun d q := by
        simp [map_sum, map_smul, hpb, x]
      rw [hsum, map_neg] at hy
      rw [toFun_add, toFun_add, Pi.add_apply, Pi.add_apply, hVeq, hsum, ← hy]
      simp only [src, toFun_ofFun, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
        map_neg, map_sub, map_add]
      unfold y x
      ring
    let μ := toFun l - toFun (H z)
    have hμ : Q' *ᵥ μ = 0 := by
      unfold μ
      rw [mulVec_sub, eq, hHd, mulVec_mulVec, averageOn_mul_multiscaleLandauMinimizer univ
        hcorner, one_mulVec, sub_self]
    have heq : toFun (d - K' z) = Δ *ᵥ μ := by
      rw [toFun_sub, hKd]
      unfold μ
      rw [mulVec_sub, hHd]
      rfl
    let J' : ScaledSup Y →L[ℂ] ScaledSup Y := Ring.inverse (1 + P' ∘L V (s l) ∘L P')
    refine add_apply_eq_of_projected P' (V (s l)) J' G (H z) (K' z) d (src A₁ l) ?_ ?_ ?_ ?_
    · intro y
      exact congrArg (fun A : ScaledSup Y →L[ℂ] ScaledSup Y ↦ A y) (Ring.inverse_mul_cancel _ hu)
    · apply (equiv Y).injective
      rw [equiv_apply, equiv_apply, hPd, hsrc', hdiv]
    · apply (equiv Y).injective
      rw [equiv_apply, equiv_apply, hPd, heq]
      exact (multiscaleLandauProjection_mulVec_eq_self_iff hg hsupp univ (fun _ _ ↦ mem_univ _)
        hunit hcorner _).mpr ⟨μ, hμ, rfl⟩
    · apply (equiv E).injective
      rw [equiv_apply, equiv_apply, hGd, heq]
      refine (eq_inv_multiscaleOperatorOn_mulVec hg hsupp univ (fun _ _ ↦ mem_univ _)
        hunit hμ ?_).symm
      rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul]
  · intro D' _ _ x B' R' g m hm han hf' hout' hr'
    have hsyn := analyticAt_selfAdjoint_synthesis b h𝔤 han
    let z := fun d ↦ -(rem (B' d) (R' d) (m d))
    have hz' : AnalyticAt ℝ (fun d ↦ toFun (z d)) x := by
      let M := Q'.mulVecLin.toContinuousLinearMap.restrictScalars ℝ
      have hre : AnalyticAt ℝ (fun d ↦ re (m d)) x :=
        analyticAt_pi_iff.mpr fun q ↦
          ((ofRealCLM.comp reCLM).analyticAt _).comp (analyticAt_pi_iff.mp han q)
      have hQ := (M.analyticAt _).comp hre
      refine analyticAt_pi_iff.mpr fun q ↦ ?_
      have h := hr' _ (Nat.sub_le _ _) _ (hz q)
      exact (((((p q.1.2).restrictScalars ℝ).analyticAt _).comp h).fun_const_smul
        (c := (Z.weight q)⁻¹) |>.sub (analyticAt_pi_iff.mp hQ q)).neg
    exact analyticAt_linkChart_projected b p (Pi.single · 1) W hwY G H P' K' V hVeq
      (s := fun d ↦ s (m d)) (r := z) (f := g) hsyn hout' hz' hf' (by rw [hm]; exact hu)

end LatticeGauge
