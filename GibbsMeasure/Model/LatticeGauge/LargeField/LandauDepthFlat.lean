/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthNormaliser
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthUnitRows
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeAverageOnto
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The flat normaliser on cells of arbitrary volume

The matrix row sums the fine coordinates. Its product with the coarse weight
is the physical derivative. The weighted nonlinear error therefore has arbitrarily
small Lipschitz constant near zero for each fixed finite geometry.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex NormedSpace Metric ScaledSup

namespace LatticeGauge

open Multiscale

variable {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N]
  {F : (ι → ℤ) → Finset (List (ι × Bool))}

local notation "X" => ι → ZMod (towerSize L N K)
local notation "V" => EuclideanSpace ℂ κ

omit [NeZero L] [NeZero N] in
/-- A representation carries every transport of the identity field to the identity. -/
theorem contourFrame_one_of_map_one {B : Type*} [CStarAlgebra B]
    (hF : IsContourChoice F) (σ : unitary A → unitary B) (hσ : σ 1 = 1)
    (m : ℕ) (x : X) :
    contourFrame B L N K F (1 : LatticeLink X ι → unitary A) m x σ = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [contourFrame_succ, ih, mul_one, ← sub_eq_zero, contourStep,
      ← inv_card_smul_sum_sub (hF _).1]
    rw [Finset.sum_eq_zero, smul_zero]
    intro Γ _
    rw [levelFieldN_one]
    refine sub_eq_zero.mpr (congrArg Subtype.val ((congrArg σ ?_).trans hσ))
    exact pathHolonomy_one _ _ Γ

/-- Conversion from the sum row to the physical linear average at the identity.
No invariance condition on the coordinate functionals is needed here. -/
theorem averageOn_mulVec_eq_towerGaugeAverage_one (hF : IsContourChoice F)
    (σ : unitary A →* unitary (V →L[ℂ] V))
    {Ω : ℕ → Finset X} (hg : IsMultiscaleGeometry L K Ω)
    (p : κ → A →L[ℂ] ℂ) (s : X → selfAdjoint A)
    (q : CornerIndex L K Ω univ κ) :
    let Q := cellKernelMatrix L K Ω (fun c y ↦ gaugeAverageKernel L N K F K Ω
      (1 : LatticeLink X ι → unitary A) c y σ)
    let i := K - layer K Ω q.1.1
    (averageOn univ L K Ω Q *ᵥ fun j ↦ p j.1.2 (s j.1.1 : A)) q =
      (layerScale L K Ω q.1.1 ^ Fintype.card ι : ℝ) •
        p q.1.2 (towerGaugeAverage F (1 : LatticeLink X ι → unitary A) i s
          (towerIndex L N K i q.1.1) : A) := by
  intro Q i
  have hc := q.2.1
  have he (x : X) : layerCorner L K Ω x = q.1.1 ↔
      towerIndex L N K i x = towerIndex L N K i q.1.1 := by
    unfold i
    rw [layerCorner_eq_iff hg.one_le hg.nested hg.block hc,
      towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self (layer_le _ _ _)]
  rw [towerGaugeAverage_one_apply hF (Nat.sub_le K _), averageOn_univ_mulVec]
  unfold Q i
  rcases q with ⟨⟨c, j⟩, hq⟩
  dsimp only at he ⊢
  rw [cellKernelMatrix_mulVec]
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  simp only [gaugeAverageKernel, contourFrame_one_of_map_one hF σ (map_one σ),
    one_apply_eq_self, Nat.sub_sub_self (layer_le _ _ _), layerScale, ← pow_mul,
    mul_comm (layer K Ω c), selfAdjoint.val_smul,
    ContinuousLinearMap.map_smul_of_tower]
  rw [smul_inv_smul₀ (pow_pos hL _).ne']
  rw [Finset.filter_congr (fun x _ ↦ he x), AddSubmonoidClass.coe_finsetSum, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- The physical error stays small after taking a coordinate and substituting
any Lipschitz family of Hermitian gauge parameters vanishing at zero. -/
theorem eventually_lipschitz_towerNormalizerQuotient
    {Y : Type*} [NormedAddCommGroup Y] (hF : IsContourChoice F)
    (W : LatticeLink X ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) (p : A →L[ℂ] ℂ)
    (s : Y → X → selfAdjoint A) (ht : Tendsto s (𝓝 0) (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ l m, ‖s l - s m‖ ≤ B * ‖l - m‖)
    {η : ℝ} (hη : 0 < η) :
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) W
    let R := fun l ↦ I • localLog ℂ A (TN l i z : A) - (towerGaugeAverage F W i (s l) z : A)
    ∀ᶠ t : Y × Y in 𝓝 (0, 0), ‖p (R t.1) - p (R t.2)‖ ≤ η * ‖t.1 - t.2‖ := by
  intro u TN R
  let c := η / (‖p‖ * B + 1)
  have hc : 0 < c := by unfold c; positivity
  have ht' : Tendsto (fun l ↦ -s l) (𝓝 0) (𝓝 0) := by simpa using ht.neg
  have hf : Tendsto Prod.fst (𝓝 ((0, 0) : Y × Y)) (𝓝 0) := continuousAt_fst
  have hs : Tendsto Prod.snd (𝓝 ((0, 0) : Y × Y)) (𝓝 0) := continuousAt_snd
  have hd := ((ht'.comp hf).prodMk_nhds (ht'.comp hs)).eventually
    (eventually_norm_sub_towerNormalizerQuotient_le hF W hi z hc)
  filter_upwards [hd] with t h
  simp only [Function.comp_apply, map_neg, Pi.neg_apply, (selfAdjoint A).coe_neg,
    ← sub_eq_add_neg, neg_sub_neg, norm_sub_rev (s t.2) (s t.1)] at h
  change ‖R t.1 - R t.2‖ ≤ c * ‖s t.1 - s t.2‖ at h
  rw [← map_sub]
  refine (p.le_opNorm _).trans ?_
  have hcb : ‖p‖ * B * c ≤ η :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc.le).trans_eq
      (mul_div_cancel₀ η (by positivity : ‖p‖ * B + 1 ≠ 0))
  calc
    _ ≤ ‖p‖ * (c * (B * ‖t.1 - t.2‖)) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (hw _ _) hc.le)) (norm_nonneg _)
    _ = ‖p‖ * B * c * ‖t.1 - t.2‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcb (norm_nonneg _)

omit [DecidableEq κ] in
/-- Uniform control of real basis synthesis from scaled coordinates.
The index map may gather different coordinates at each site. -/
theorem lipschitzWith_basis_scaledSup {Y J I' : Type*} [Fintype Y] [Fintype J] [Fintype I']
    {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (E : ScaledSupData ℂ J I' ℂ) (j : Y → κ → J) (hE : ∀ x i, 1 ≤ E.weight (j x i)) :
    let s := fun (l : ScaledSup E) (x : Y) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l (j x i)).re)
      (⟨y, h𝔤 y.2⟩ : selfAdjoint A)
    LipschitzWith ⟨∑ i, ‖(b i : A)‖, by positivity⟩ s := by
  intro s
  have hsum (l x) : (s l x : A) =
      ∑ i, ((toFun l (j x i)).re : ℂ) • (b i : A) := by
    simp only [s, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, Complex.coe_smul]
  refine lipschitzWith_iff_norm_sub_le.mpr fun l m ↦ ?_
  change ‖s l - s m‖ ≤ (∑ i, ‖(b i : A)‖) * ‖l - m‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x ↦ ?_
  change ‖(s l x : A) - (s m x : A)‖ ≤ _
  rw [hsum, hsum, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hi := (le_mul_of_one_le_left (norm_nonneg _) (hE x i)).trans
    (weight_mul_norm_le (l - m) (j x i))
  rw [toFun_sub, Pi.sub_apply] at hi
  rw [← sub_smul, norm_smul, mul_comm, ← Complex.ofReal_sub, ← Complex.sub_re,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans hi) (norm_nonneg _)

/-- At the identity background the quotient and the linear average
give exactly the same logarithmic coordinate on small constant gauges. -/
theorem eventually_towerNormalizerQuotient_eq_of_constant (hF : IsContourChoice F) :
    let W := (1 : LatticeLink X ι → unitary A)
    ∀ᶠ s : X → selfAdjoint A in 𝓝 0, (∀ x y, s x = s y) → ∀ i ≤ K, ∀ z,
      let u := fun x ↦ selfAdjoint.expUnitary (-s x)
      I • localLog ℂ A (towerNormalizerQuotient F W u W i z : A) =
        (towerGaugeAverage F W i s z : A) := by
  intro W
  have ht : Tendsto (fun s : X → selfAdjoint A ↦ s 0) (𝓝 0) (𝓝 0) :=
    (continuous_apply _).tendsto 0
  filter_upwards [ht.eventually eventually_localLog_expUnitary_inv] with s h hc i hi z
  intro u
  have hu : u = fun _ ↦ u 0 := funext fun x ↦ by unfold u; rw [hc x 0]
  have he : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      u W = W := by
    rw [hu]
    funext a
    simp [gaugeTransform, W]
  have hTN : towerNormalizerQuotient F W u W i z = u 0 := by
    rw [towerNormalizerQuotient, he, towerNewNormalizer_self, inv_one, one_mul, mul_one,
      levelGaugeN_eq _ hi]
    exact congrFun hu _
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  rw [hTN, towerGaugeAverage_one_apply hF hi,
    Finset.sum_congr rfl (fun x _ ↦ hc x 0), sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    card_filter_towerIndex_eq hi, inv_smul_smul₀ (pow_pos hL _).ne']
  rw [expUnitary_inv] at h
  unfold u
  rw [h, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-- Simultaneous control of any finite collection of normaliser coordinates
in a scaled supremum norm. The row weights convert means into sums. -/
theorem exists_towerNormalizerQuotient_lipschitz_of_flat
    {Y J : Type*} [NormedAddCommGroup Y] [Fintype J] (hF : IsContourChoice F)
    (s : Y → X → selfAdjoint A) (ht : Tendsto s (𝓝 0) (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ l m, ‖s l - s m‖ ≤ B * ‖l - m‖)
    (Z : ScaledSupData ℂ J Empty ℂ) (i : J → ℕ) (hi : ∀ q, i q ≤ K)
    (z : ∀ q, ι → ZMod (towerSize L N (i q))) (p : J → A →L[ℂ] ℂ)
    {η : ℝ} (hη : 0 < η) :
    let W := (1 : LatticeLink X ι → unitary A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) W
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦ (Z.weight q)⁻¹ • p q
      (r (TN l (i q) (z q)) - (towerGaugeAverage F W (i q) (s l) (z q) : A))
    ∀ S ∈ 𝓝 (0 : X → selfAdjoint A), ∃ α > 0, let ball := closedBall (0 : Y) α
      (∀ l ∈ ball, -s l ∈ S) ∧
      (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) ∧
      ∀ l ∈ ball, (∀ x y, s l x = s l y) → 𝒞 l = 0 := by
  intro W u TN r 𝒞 S₀ hS₀
  have hpair : ∀ᶠ t : Y × Y in 𝓝 (0, 0), ∀ q,
      Z.weight q * ‖toFun (𝒞 t.1 - 𝒞 t.2) q‖ ≤ η * ‖t.1 - t.2‖ := by
    refine eventually_all.mpr fun q ↦ ?_
    have hd := eventually_lipschitz_towerNormalizerQuotient hF W (hi q) (z q) (p q)
      s ht hB hw hη
    filter_upwards [hd] with t h
    simp only [toFun_sub, Pi.sub_apply, 𝒞, toFun_ofFun, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Z.weight_pos q)),
      mul_inv_cancel_left₀ (Z.weight_pos q).ne']
    exact h
  obtain ⟨S, hSo, hS, hSS⟩ := exists_nhds_square hpair
  have ht' : Tendsto (fun l ↦ -s l) (𝓝 0) (𝓝 0) := by simpa using ht.neg
  have hlog := ht.eventually (eventually_towerNormalizerQuotient_eq_of_constant hF)
  obtain ⟨α, hα, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hSo.mem_nhds hS) (inter_mem hlog (ht' hS₀)))
  refine ⟨α, hα, fun _ hl ↦ (hball hl).2.2, ?_, ?_⟩
  · intro l hl m hm
    refine (ScaledSup.norm_le_iff (by positivity)).mpr ⟨?_, fun j ↦ isEmptyElim j⟩
    have hm' : (l, m) ∈ S ×ˢ S := ⟨(hball hl).1, (hball hm).1⟩
    have hq := hSS hm'
    exact hq
  · intro l hl hconst
    change toFun (𝒞 l) = 0
    funext q
    have h : r (TN l (i q) (z q)) = (towerGaugeAverage F W (i q) (s l) (z q) : A) :=
      (hball hl).2.1 hconst _ (hi q) (z q)
    simp only [𝒞, toFun_ofFun, h, sub_self, map_zero, smul_zero, Pi.zero_apply]

/-- For a fixed geometry the corrected remainder is Lipschitz on a positive
closed ball with any prescribed positive constant. It vanishes identically
on spatially constant parameters in that ball. -/
theorem exists_normalizerResidual_lipschitz_of_flat
    {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (p : κ → A →L[ℂ] ℂ) (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (V →L[ℂ] V))
    {Ω : ℕ → Finset X} (hg : IsMultiscaleGeometry L K Ω)
    (hF : IsContourChoice F) {η : ℝ} (hη : 0 < η) :
    let W := (1 : LatticeLink X ι → unitary A)
    let Q := cellKernelMatrix L K Ω (fun c y ↦ gaugeAverageKernel L N K F K Ω W c y σ)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let Q' := averageOn univ L K Ω Q
    ∀ {I' : Type*} [Fintype I'] (E : ScaledSupData ℂ J I' ℂ)
      (Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ),
    (∀ q, E.weight q = 1) →
    (∀ q, Z.weight q = (layerScale L K Ω q.1.1)⁻¹ ^ Fintype.card ι) →
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, h𝔤 y.2⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) W
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (r (TN l i (towerIndex L N K i q.1.1))) -
        (Q' *ᵥ re l) q
    ∀ S ∈ 𝓝 (0 : X → selfAdjoint A), ∃ α > 0, let ball := closedBall (0 : ScaledSup E) α
      (∀ l ∈ ball, -s l ∈ S) ∧
      (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) ∧
        ∀ l ∈ ball, (∀ x y, s l x = s l y) → 𝒞 l = 0 := by
  intro W Q J Q' I' _ E Z hE hZ s u TN r re 𝒞 S₀ hS₀
  let B := ∑ i, ‖(b i : A)‖
  have hsum (l x) : (s l x : A) = ∑ i, re l ⟨(x, i), mem_univ x⟩ • (b i : A) := by
    simp only [s, re, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, Complex.coe_smul]
  have hread (l) : (fun q : J ↦ p q.1.2 (s l q.1.1 : A)) = re l := by
    funext q
    simp [hsum, map_sum, hpb]
  have hs := lipschitzWith_basis_scaledSup b h𝔤 E (fun x i ↦ ⟨(x, i), mem_univ x⟩)
    (fun _ _ ↦ (hE _).ge)
  have hw (l m) : ‖s l - s m‖ ≤ B * ‖l - m‖ := lipschitzWith_iff_norm_sub_le.mp hs l m
  have hs₀ : s 0 = 0 := by
    funext x
    apply Subtype.ext
    change (s 0 x : A) = 0
    simp [hsum, re]
  have ht : Tendsto s (𝓝 0) (𝓝 0) := by
    have hc : Continuous s := hs.continuous
    simpa only [hs₀] using hc.tendsto 0
  let i := fun q : CornerIndex L K Ω univ κ ↦ K - layer K Ω q.1.1
  let z := fun q ↦ towerIndex L N K (i q) q.1.1
  let 𝒟 := fun l ↦ ofFun Z fun q ↦ (Z.weight q)⁻¹ • p q.1.2
    (r (TN l (i q) (z q)) - (towerGaugeAverage F W (i q) (s l) (z q) : A))
  have he : 𝒞 = 𝒟 := by
    funext l
    change toFun (𝒞 l) = toFun (𝒟 l)
    funext q
    have ha := averageOn_mulVec_eq_towerGaugeAverage_one hF σ hg p (s l) q
    dsimp only at ha
    rw [hread] at ha
    dsimp only [𝒞, 𝒟, toFun_ofFun, i, z]
    rw [map_sub, smul_sub, hZ, inv_pow, inv_inv]
    exact congrArg (fun c ↦ (layerScale L K Ω q.1.1 ^ Fintype.card ι : ℝ) •
      p q.1.2 (r (TN l (i q) (z q))) - c) ha
  rw [he]
  exact exists_towerNormalizerQuotient_lipschitz_of_flat hF s ht (B := B)
    (by unfold B; positivity) hw Z i (fun _ ↦ Nat.sub_le _ _) z (fun q ↦ p q.1.2) hη S₀ hS₀

end LatticeGauge
