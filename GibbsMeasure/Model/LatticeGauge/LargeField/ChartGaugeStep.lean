/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeBall
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSynthesis

/-!
# The normalised Landau step with quantitative contraction conditions

The equation on the coarse cells uses the difference of the logarithms of the normaliser
quotient and the target. We divide this difference by the coarse weight before subtracting
the matrix row, so both terms are in sum units for the contour frame.
The constant term is included in the perturbation. Thus the
right hand side of the second equation of the perturbed system is zero.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup

namespace LatticeGauge

open Multiscale

variable {A κ : Type*} [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {𝔤 : Submodule ℝ A}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- A real, normalised gauge step on the whole torus under the pointwise Green, projection
and minimiser estimates and a Lipschitz bound on the normaliser remainder. The scale of the
coarse data can be chosen independently. The forcing belongs to the real range of the
Landau projection. Uniqueness concerns the parameter in the indicated ball with the stated
bound on the transformed link field. -/
theorem existsUnique_normalisedLandauStep_of_pointwise (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0) :
    ∃ ρ > 0, ∃ δ > 0, ∃ CV ≥ 0, ∃ C ≥ 0,
    ∀ {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N],
    let X := ι → ZMod (towerSize L N K)
    ∀ (Ω : ℕ → Finset X) (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (W : LatticeLink X ι → unitary A) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
      (Q : Matrix (X × κ) (X × κ) ℂ) (a : ℝ),
    IsMultiscaleGeometry L K Ω → Ω 0 = univ →
    (∀ l (v : 𝔼), ∑ i, (U l : 𝔼 →L[ℂ] 𝔼) v i • (b i : A) =
      unitaryConj (W l) (∑ i, v i • (b i : A))) →
    (∀ l i j, starRingEnd ℂ ((U l : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (U l : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) →
    Q.map (starRingEnd ℂ) = Q → (∀ c y, Q c y ≠ 0 → layerCorner L K Ω y.1 = c.1) →
    IsUnit (multiscaleOperatorOn univ L K Ω U Q a) → IsUnit (cornerGreenSq univ L K Ω U Q a) →
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω U Q a
    let H := multiscaleLandauMinimizer univ L K Ω U Q a
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let Δ := laplacianOn univ U
    let Q' := averageOn univ L K Ω Q
    ∀ (E : ScaledSupData ℂ J ((X × ι) × κ) ℂ) (Y : ScaledSupData ℂ J Empty ℂ)
      (Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ)
      (w : X → ℝ) (M cG cP cH : ℝ),
    1 ≤ M → (∀ x, 1 ≤ w x) → (∀ x μ, w x ≤ M * w (x - Pi.single μ 1)) →
    (∀ q, E.weight q = 1) → (∀ j, E.derWeight j = w j.1.1) →
    (∀ y, E.der y = D *ᵥ y) → (∀ q, Y.weight q = w q.1.1 ^ 2) →
    0 ≤ cG → 0 ≤ cP → 0 ≤ cH →
    (∀ (g : J → ℂ) t, 0 ≤ t → (∀ q : J, w q.1.1 ^ 2 * ‖g q‖ ≤ t) →
      let u := (multiscaleOperatorOn univ L K Ω U Q a)⁻¹ *ᵥ g
      (∀ q, ‖u q‖ ≤ cG * t) ∧ ∀ j : (X × ι) × κ, w j.1.1 * ‖(D *ᵥ u) j‖ ≤ cG * t) →
    (∀ (g : J → ℂ) t, (∀ q : J, w q.1.1 ^ 2 * ‖g q‖ ≤ t) →
      ∀ q : J, w q.1.1 ^ 2 * ‖(R *ᵥ g) q‖ ≤ cP * t) →
    (∀ r t, 0 ≤ t → (∀ q, Z.weight q * ‖r q‖ ≤ t) →
      (∀ q, ‖(H *ᵥ r) q‖ ≤ cH * t) ∧ (∀ j : (X × ι) × κ, w j.1.1 * ‖(D *ᵥ (H *ᵥ r)) j‖ ≤ cH * t) ∧
        ∀ q : J, w q.1.1 ^ 2 * ‖(Δ *ᵥ (H *ᵥ r)) q‖ ≤ cH * t) →
    ∀ (A₁ : LatticeLink X ι → selfAdjoint A)
      (R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A)
      (f : ScaledSup Y) (α x₁ ℓr : ℝ),
    let B := ∑ i, ‖(b i : A)‖
    let P := ∑ i, ‖p i‖
    let T := x₁ + 2 * B * α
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
    let ℓa := P * ((C * Fintype.card ι * (4 * M ^ 2) + 2 * Real.exp 2) * T * B)
    let ℓV := CV * B
    let v := ℓV * α
    let br := ‖𝒞 0‖ + ℓr * α
    let ba := P * x₁ + ℓa * α
    0 ≤ α → 0 ≤ x₁ → 0 ≤ ℓr → T ≤ ρ →
    (∀ l : LatticeLink X ι, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
    (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W A₁ x‖ ≤ x₁) →
    R *ᵥ toFun f = toFun f → star (toFun f) = toFun f →
    (∀ l ∈ ball, ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      ‖(TN l i y : A) - 1‖ < δ ∧ ‖(R₀ i y : A) - 1‖ < δ ∧ err l i y ∈ 𝔤) →
    (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ ℓr * ‖l - m‖) →
    cP ^ 2 * v ≤ 1 / 2 →
    cH * ℓr + cG * (2 * (cP * (cH * ℓr + v * cH * ℓr + ℓV * cH * br + ℓa)) +
      4 * (cP ^ 2 * ℓV) * (‖f‖ + cP * (cH * br + v * cH * br + ba))) ≤ 1 / 2 →
    cH * br + cG * (2 * (‖f‖ + cP * (cH * br + v * cH * br + ba))) ≤ α →
    ∃! l : ScaledSup E, l ∈ ball ∧ star (toFun l) = toFun l ∧
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, TN l i y = R₀ i y) ∧
      ∃ A' : LatticeLink X ι → selfAdjoint A,
        twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u l) V₁ ∧
        (∀ j : LatticeLink X ι, w j.site * ‖(A' j : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) ∧
        R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W A' q.1.1)) = toFun f := by
  have inv (c : κ → ℂ) (i : κ) : p i (∑ j, c j • (b j : A)) = c i := by
    simp [map_sum, map_smul, hpb]
  have sep (y : A) (hy : y ∈ 𝔤) (h : ∀ i, p i y = 0) : y = 0 := by
    let z : 𝔤 := ⟨y, hy⟩
    have he : ∑ j, ((b.repr z j : ℝ) : ℂ) • (b j : A) = y := by
      simpa only [Complex.coe_smul, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
        using congrArg (fun t : 𝔤 ↦ (t : A)) (b.sum_repr z)
    have hz : z = 0 := by
      apply b.repr.injective
      ext i
      have hh := inv (fun j ↦ ((b.repr z j : ℝ) : ℂ)) i
      rw [he, h] at hh
      simpa using hh.symm
    exact congrArg Subtype.val hz
  obtain ⟨δ, hδ, hlog⟩ := exists_towerNormalizerQuotient_eq_iff_corner_localLog p sep
  obtain ⟨ρV, hρV, CV, hCV, hV⟩ := exists_scaledSup_linkChart_multiplier b h𝔤 p hp
  obtain ⟨ρA, hρA, C, hC, hsource⟩ := exists_scaledSup_linkChart_source p hp
  obtain ⟨rL, hrL, hlink⟩ := exists_eq_linkChart_of_link A
  refine ⟨min ρV (min ρA (rL / 4)), by positivity, δ, hδ, CV, hCV, C, hC, ?_⟩
  intro ι _ _ L N K _ _ X Ω F W U Q a hg hΩ hU hu hQ hsupp hB hK J R H D Δ Q'
    E Y Z w M cG cP cH hM hw hi hE hDw hD hY hcG hcP hcH hG hP hH A₁ R₀ f α x₁ ℓr
    B P T s u V₁ TN r err re 𝒞 ball ℓa ℓV v br ba hα hx hℓr hT hA hdA hf hfr hlogball
    hr hN hL hmap
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have hP₀ : 0 ≤ P := by unfold P; positivity
  have hT₀ : 0 ≤ T := by unfold T; positivity
  have hℓa : 0 ≤ ℓa := by unfold ℓa; positivity
  obtain ⟨hTV, hTA, hTL⟩ := (show T ≤ ρV ∧ T ≤ ρA ∧ T ≤ rL / 4 from by
    simpa only [le_min_iff] using hT)
  have hrealD := map_starRingEnd_torusDiffMatrix hu
  obtain ⟨s', hdef, hs₀, hstar, hs, hd, hΔ⟩ := exists_scaledSup_gaugeDirection_synthesis
    b h𝔤 W U hU hrealD E w (fun x ↦ zero_le_one.trans (hw x)) hE hDw hD
  have es : s' = s := funext fun l ↦ funext fun x ↦ Subtype.ext (hdef l x)
  subst s'
  obtain ⟨V, hVeq, hVb⟩ := hV univ Y fun x hx i j ↦ by rw [hY, hY]
  obtain ⟨A', aE, haeq, ha⟩ := hsource (Pi.single · 1) W A₁ s univ Y w M B α x₁
    hM hB₀ hα hx hTA hY hw hi hA hdA hs₀ hs hd
  have hsn (l : ScaledSup E) (x) : ‖(s l x : A)‖ ≤ B * ‖l‖ := by simpa [hs₀] using hs l 0 x
  have hsa (l) (hl : l ∈ ball) (x) : ‖(s l x : A)‖ ≤ B * α :=
    (hsn l x).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB₀)
  have hsv (l) (hl : l ∈ ball) (x) : ‖(s l x : A)‖ ≤ ρV :=
    (hsa l hl x).trans (le_trans (by unfold T; nlinarith : B * α ≤ T) hTV)
  have h₀ : (0 : ScaledSup E) ∈ ball := mem_closedBall_self hα
  have hrc (l) (hl : l ∈ ball) : ‖𝒞 l‖ ≤ br := by
    have hh := hr l hl 0 h₀
    rw [sub_zero] at hh
    refine (norm_le_norm_sub_add _ (𝒞 0)).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (hh.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hℓr))
  have sol := existsUnique_multiscaleLandauSystem_perturbed_of_pointwise univ hg hsupp
    (fun x _ ↦ mem_univ _) hB hK (SE := E) (SY := Y) (SZ := Z) hcG hcH hcP hcH
    (fun g t ht hy _ ↦ by
      simp only [hE, one_mul, hDw, hD]
      exact hG g t ht (fun q ↦ by rw [← hY]; exact hy q))
    (fun g t ht hy _ ↦ by
      simp only [hE, one_mul, hDw, hD]
      exact ⟨(hH g t ht hy).1, (hH g t ht hy).2.1⟩)
    (fun g t _ hy _ ↦ ⟨fun q ↦ by
      rw [hY]
      exact hP g t (fun j ↦ by rw [← hY]; exact hy j) q, fun j ↦ isEmptyElim j⟩)
    (fun g t ht hy _ ↦ ⟨fun q ↦ by
      rw [hY]
      exact (hH g t ht hy).2.2 q, fun j ↦ isEmptyElim j⟩)
    (𝒞 := 𝒞) (aE := fun l ↦ aE (s l)) (V := fun l ↦ V (s l)) (f := f) hf
    (r₀ := 0) (v := v) (ℓr := ℓr) (ℓa := ℓa) (ℓV := ℓV) (br := br) (ba := ba) hα
    (fun l hl m hm ↦ by
      rw [zero_sub, zero_sub, neg_sub_neg, norm_sub_rev]
      exact hr l hl m hm)
    (fun l hl ↦ (ha l hl).2.2.2.2)
    (fun l hl m hm ↦ by
      rw [show ℓV = CV * B from rfl, mul_assoc]
      exact (hVb _ (hsv l hl)).2.2 _ (hsv m hm) _ (by positivity) (hs l m))
    (fun l hl ↦ by
      change _ ≤ CV * B * α
      rw [mul_assoc]
      exact (hVb _ (hsv l hl)).2.1 _ (by positivity) (hsa l hl))
    (fun l hl ↦ by rw [zero_sub, norm_neg]; exact hrc l hl)
    (fun l hl ↦ (ha l hl).2.2.2.1.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hℓa)))
    hN hL hmap
  have hder (y) : E.der (star y) = star (E.der y) := by
    have hd' : D.map (starRingEnd ℂ) = D := by
      unfold D
      rw [← submatrix_map, hrealD]
    rw [hD, hD, mulVec_star_of_map_starRingEnd_eq hd']
  have hQ' : Q'.map (starRingEnd ℂ) = Q' := by
    unfold Q' averageOn
    rw [← submatrix_map, hQ]
  have hCstar (l) (hl : l ∈ ball) :
      toFun (𝒞 (ofFun E (star (toFun l)))) = star (toFun (𝒞 l)) := by
    have h1 : re (ofFun E (star (toFun l))) = re l := by
      funext q
      simp only [re, toFun_ofFun, Pi.star_apply, Complex.star_def, Complex.conj_re]
    have h2 : star (re l) = re l := by
      funext q
      simp only [re, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    have h3 : err (ofFun E (star (toFun l))) = err l := by
      unfold err TN u
      rw [hstar]
    have h4 := (forall_levelSites_iff_forall_layerCorner hg hΩ
      (fun i y ↦ err l i y ∈ 𝔤)).mp fun i hi' y hy ↦ (hlogball l hl i hi' y hy).2.2
    have h5 : star (Q' *ᵥ re l) = Q' *ᵥ re l := by
      rw [← mulVec_star_of_map_starRingEnd_eq hQ', h2]
    funext q
    have h6 : IsSelfAdjoint (err l (K - layer K Ω q.1.1)
        (towerIndex L N K (K - layer K Ω q.1.1) q.1.1)) := h𝔤 (h4 _ q.2.1)
    have h7 : star ((Q' *ᵥ re l) q) = (Q' *ᵥ re l) q := congrFun h5 q
    simp only [𝒞, toFun_ofFun, h3, h1, Pi.star_apply, star_sub, star_smul,
      star_trivial, ← hp, h6.star_eq, h7]
  have hreal := star_eq_of_existsUnique_multiscaleLandauSystem_perturbed
    (a := a) (SE := E) (SY := Y) (SZ := Z) (α := α) hu hQ hder
    (𝒞 := 𝒞) (aE := fun l ↦ aE (s l)) (V := fun l ↦ V (s l))
    (f := f) (r := 0) hfr (by rw [toFun_zero, star_zero])
    (fun l hl ↦ ⟨hCstar l hl, by rw [hstar, (ha l hl).2.2.1],
      fun y ↦ by rw [hstar]; exact (hVb _ (hsv l hl)).1 y⟩) sol
  have hc (l) (hl : l ∈ ball) (hlr : star (toFun l) = toFun l) :
      Q' *ᵥ toFun l + toFun (𝒞 l) = toFun (0 : ScaledSup Z) ↔
      ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, TN l i y = R₀ i y := by
    have he : re l = toFun l :=
      funext fun q ↦ Complex.conj_eq_iff_re.mp (congrFun hlr q)
    rw [hlog hg hΩ F W V₁ (u l) R₀ (hlogball l hl), funext_iff]
    refine forall_congr' fun q ↦ ?_
    simp only [𝒞, err, TN, r, toFun_ofFun, toFun_zero, Pi.add_apply, Pi.zero_apply, he, map_sub]
    rw [add_comm, sub_add_cancel, smul_eq_zero,
      or_iff_right (inv_ne_zero (Z.weight_pos q).ne'), sub_eq_zero]
  have heq (l) (hlr : star (toFun l) = toFun l) :
      Δ *ᵥ toFun l + toFun (V (s l) (ofFun Y (Δ *ᵥ toFun l))) + toFun (aE (s l)) =
        fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (A' (s l)) q.1.1) := by
    funext q
    let x := q.1.1
    let y := backgroundDivergence (Pi.single · 1) W
      (gaugeDirection (Pi.single · 1) W (s l)) x
    have hsum : ∑ i, (Δ *ᵥ toFun l) ⟨(x, i), mem_univ x⟩ • (b i : A) = -y :=
      hΔ l hlr x
    have hy := inv (fun i ↦ (Δ *ᵥ toFun l) ⟨(x, i), mem_univ x⟩) q.1.2
    rw [hsum, map_neg] at hy
    rw [Pi.add_apply, Pi.add_apply, hVeq, haeq, toFun_ofFun]
    rw [hsum, ← hy]
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, map_neg, map_sub,
      map_add]
    ring
  have huniq (l) (hl : l ∈ ball) (Y' : LatticeLink X ι → selfAdjoint A)
      (ht : twistField W Y' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u l) V₁) (hn : ∀ j : LatticeLink X ι, w j.site * ‖(Y' j : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) :
      Y' = A' (s l) := by
    have hb' : 2 * (x₁ + B * ‖l‖) < rL := by
      have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB₀
      unfold T at hTL
      nlinarith
    funext j
    apply Subtype.ext
    have h1 := exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform (Pi.single · 1) W
      (lam := s l) (A₁ := A₁) ht j
    have h2 := exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform (Pi.single · 1) W
      (ha l hl).1 j
    exact (hlink _ _ _ _ _ h1 ((le_mul_of_one_le_left (norm_nonneg _) (hw j.site)).trans_lt
      ((hn j).trans_lt hb'))).1.trans (hlink _ _ _ _ _ h2
      ((le_mul_of_one_le_left (norm_nonneg _) (hw j.site)).trans_lt
        (((ha l hl).2.1 j).trans_lt hb'))).1.symm
  obtain ⟨l, hl, huq⟩ := sol
  have hlr := hreal l hl
  obtain ⟨hl, h₁, h₂⟩ := hl
  rw [heq l hlr] at h₁
  refine ⟨l, ⟨hl, hlr, (hc l hl hlr).mp h₂, A' (s l), (ha l hl).1,
    (ha l hl).2.1, h₁⟩, ?_⟩
  rintro m ⟨hm, hmr, hq, Y', ht, hn, hf'⟩
  rw [huniq m hm Y' ht hn] at hf'
  refine huq m ⟨hm, ?_, (hc m hm hmr).mpr hq⟩
  rw [heq m hmr]
  exact hf'

end LatticeGauge
