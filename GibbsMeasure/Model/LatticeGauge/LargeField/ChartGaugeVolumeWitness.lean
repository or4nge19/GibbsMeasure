/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.NewAverageSecondJetFlat
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing
public import GibbsMeasure.Model.LatticeGauge.TowerStep

/-!
# A flat test of the normaliser residual

A constant colour is annihilated by the flat difference. The normaliser
quotient preserves the constant gauge whereas the matrix sums the colour
over the cell. Testing one coordinate determines the necessary row factor.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {L N K : ℕ} [NeZero L] [NeZero N]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- On every positive radius ball the Lipschitz constant is at least the relative
error of the row scale, independently of the target and of the choice of contours. -/
theorem normalisedLandauStep_lipschitz_lower (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼))
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hg : IsMultiscaleGeometry L K Ω)
    (R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A)
    (d : CornerIndex L K Ω univ κ → ℝ) {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) :
    let X := ι → ZMod (towerSize L N K)
    let W := (1 : LatticeLink X ι → unitary A)
    let w := layerScale L K Ω
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let D := (torusDiffMatrix (fun l ↦ σ (W l))).submatrix id (Subtype.val : J → X × κ)
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    let u := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨y, h𝔤 y.2⟩ : selfAdjoint A))
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) (twistField W 0)
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      let z := towerIndex L N K i q.1.1
      d q • p q.1.2 (r (TN l i z) - r (R₀ i z)) - (averageOn univ L K Ω Q *ᵥ re l) q
    let ball := closedBall (0 : ScaledSup E) α
    (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) →
    ∀ q, |1 - d q / w q.1.1 ^ Fintype.card ι| ≤ η := by
  intro X W w J Q D hw E Z u TN r re 𝒞 ball H q
  let c := q.1.1
  let j := q.1.2
  let v := w c ^ Fintype.card ι
  have hv : 0 < v := pow_pos (hw c) _
  let Y : selfAdjoint A := ⟨b j, h𝔤 (b j).2⟩
  let f := fun (a : ℝ) ↦ ofFun E fun x ↦ if x.1.2 = j then (a : ℂ) else 0
  have hf (a : ℝ) (ha : 0 ≤ a) : ‖f a‖ ≤ a := by
    refine (ScaledSup.norm_le_iff ha).mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [show E.weight x = 1 from pow_zero _, one_mul]
      by_cases h : x.1.2 = j <;> simp [f, h, Real.norm_of_nonneg ha, ha]
    · have hU : (fun l ↦ σ (W l)) = 1 := funext fun _ ↦ map_one σ
      have hd : E.der (toFun (f a)) x = 0 := by
        change (D *ᵥ toFun (f a)) x = 0
        unfold D
        rw [submatrix_mulVec_univ, hU]
        let z := fun y : X × κ ↦ if y.2 = j then (a : ℂ) else 0
        have h := euclideanField_torusDiffMatrix_one_mulVec z x.1.1 x.1.2
        exact (congrArg (fun y : 𝔼 ↦ y x.2) h).trans (sub_self _)
      rwa [hd, norm_zero, mul_zero]
  have hQ (a : ℝ) : (averageOn univ L K Ω Q *ᵥ re (f a)) q = v • (a : ℂ) := by
    have hc := card_filter_layerCorner_eq (NeZero.pos L)
      (show L ^ K ∣ towerSize L N K by rw [towerSize_eq]; exact dvd_mul_right _ _)
      hg.nested hg.block q.2.1
    rw [averageOn_univ_mulVec]
    change (Q *ᵥ fun x ↦ re (f a) ⟨x, mem_univ x.1⟩) (c, j) = _
    rw [cellKernelMatrix_mulVec, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [gaugeAverageKernel, W, contourFrame_one_of_map_one hF σ (map_one σ),
      one_apply_eq_self, euclideanField,
      PiLp.toLp_apply, re, f, toFun_ofFun, ite_true, ofReal_re, sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [show ((univ.filter fun x ↦ layerCorner L K Ω x = c).card : ℝ) = v from hc]
  let i := K - layer K Ω c
  let z := towerIndex L N K i c
  have hu (a : ℝ) : u (f a) = fun _ ↦ selfAdjoint.expUnitary (-(a • Y)) := by
    funext x
    apply congrArg selfAdjoint.expUnitary
    apply congrArg Neg.neg
    apply Subtype.ext
    have hy : b.equivFun.symm (fun i ↦ (toFun (f a) ⟨(x, i), mem_univ x⟩).re) =
        a • b j := by
      rw [Module.Basis.equivFun_symm_apply, sum_eq_single j]
      · simp [f]
      · intro k _ hkj
        simp [f, hkj]
      · simp
    exact congrArg (fun z : 𝔤 ↦ (z : A)) hy
  have ht (a : ℝ) : TN (f a) i z = selfAdjoint.expUnitary (-(a • Y)) := by
    have hg' : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u (f a)) W = W := by
      funext l
      simp [gaugeTransform, hu, W]
    unfold TN towerNormalizerQuotient
    rw [twistField_zero, hg', towerNewNormalizer_self, inv_one, one_mul, mul_one,
      levelGaugeN_eq _ (Nat.sub_le K _), hu]
  obtain ⟨ρ, hρ, small⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_localLog_expUnitary_inv (A := A))
  have hr (a : ℝ) (ha : ‖a • Y‖ < ρ) : r (TN (f a) i z) = a • (b j : A) := by
    have he := small _ (mem_ball_zero_iff.mpr ha)
    rw [expUnitary_inv] at he
    unfold r
    rw [ht, he, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    rfl
  let t := min α (ρ / (‖Y‖ + 1))
  have ht₀ : 0 < t := by unfold t; positivity
  have htρ : ‖t • Y‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg ht₀.le]
    have h : t * (‖Y‖ + 1) ≤ ρ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  have hf₀ : f 0 = 0 := norm_le_zero_iff.mp (hf _ le_rfl)
  have he : toFun (𝒞 (f t) - 𝒞 (f 0)) q = (d q - v) • (t : ℂ) := by
    rw [toFun_sub, Pi.sub_apply]
    have hp (a : ℝ) : p j (a • (b j : A)) = (a : ℂ) := by
      simp only [← Complex.coe_smul, map_smul, hpb, ↓reduceIte, smul_eq_mul, mul_one]
    simp only [𝒞, toFun_ofFun, hQ]
    rw [hr t htρ, hr 0 (by simpa using hρ), map_sub, map_sub, hp, hp,
      ofReal_zero, smul_zero, smul_sub, smul_sub, smul_zero, sub_smul]
    abel
  have hl := H (f t) (mem_closedBall_zero_iff.mpr ((hf t ht₀.le).trans (min_le_left _ _)))
    (f 0) (by rw [hf₀]; exact mem_closedBall_self hα.le)
  have h := (weight_mul_norm_le (𝒞 (f t) - 𝒞 (f 0)) q).trans hl
  rw [he, show Z.weight q = v⁻¹ from inv_pow _ _, norm_smul, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg ht₀.le, hf₀, sub_zero, ← mul_assoc] at h
  have hb := le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left (hf t ht₀.le) hη)) ht₀
  change |1 - d q / v| ≤ η
  rw [← div_self hv.ne', div_sub_div_same, abs_div, abs_of_pos hv, abs_sub_comm,
    div_eq_inv_mul]
  exact hb

/-- info:
'LatticeGauge.normalisedLandauStep_lipschitz_lower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalisedLandauStep_lipschitz_lower

end LatticeGauge
