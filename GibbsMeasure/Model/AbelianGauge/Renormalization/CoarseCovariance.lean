/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantConnection
public import GibbsMeasure.Model.ChamberDirac.BlockPenaltyNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm

/-!
# Real coarse covariance of the reconstructed field

The native mean field gives `D = b - b Q H`. For balanced nonnegative hopping weights, positive
mass and penalty, and equal block sizes, `D` is invertible and `‖D⁻¹‖ ≤ b⁻¹ + μ⁻¹`.
The mesh cancels from the accretivity constant. The result holds at arbitrary real connections
and arbitrary circle-valued averaging phases, so in particular at the nested contour phases.
The corresponding normalized Berezin integral has remainder at most `exp ‖V‖ - 1` whenever
the field weight dominates the resulting covariance row bound.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]

/-- The coarse covariance of the actual reconstructed field, uniformly in the positive mesh.
Only the geometric block cardinality is assumed; all inverse and norm estimates are derived.
-/
theorem isUnit_and_norm_inv_meanField_coarse_le
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : X → B) (φ : X → Circle) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) {η b μ : ℝ} (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ)
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    let D : Matrix (B × s) (B × s) ℂ := (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
        meanField p γ w ρ u β φ η b μ)
    IsUnit D ∧ ‖D⁻¹‖ ≤ b⁻¹ + μ⁻¹ := by
  dsimp only
  rw [smul_one_sub_smul_blockAverage_mul_meanField p γ w ρ u β φ η b μ hw]
  have hm : η⁻¹ * (ρ / 2 * ∑ i, w i) + μ - ρ / 2 * ∑ i, (η⁻¹ • w) i = μ := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hw' : ∀ i, 0 ≤ (η⁻¹ • w) i := fun i ↦ mul_nonneg (inv_nonneg.mpr hη.le) (hw0 i)
  have hNc (e : B) :
      #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} =
        N * Fintype.card (SignedPerm (Fin (n + 1))) := by
    rw [← Finset.univ_product_univ, Finset.filter_product_left (fun x : X ↦ β x = e),
      Finset.card_product,
      hN, Finset.card_univ]
  have hNc0 : N * Fintype.card (SignedPerm (Fin (n + 1))) ≠ 0 :=
    mul_ne_zero hN0 Fintype.card_ne_zero
  constructor
  · exact isUnit_blockPenaltyDirac p (η⁻¹ • w) ρ _ _ _ hγ hρ hw' (by rwa [hm]) hb u
  · simpa only [hm] using l2_opNorm_inv_blockPenaltyDirac_le p (η⁻¹ • w) ρ
      (η⁻¹ * (ρ / 2 * ∑ i, w i) + μ) _ _ hNc0 hNc hγ hρ hw' (by rwa [hm]) hb u

/-- Cubical torus blocks discharge the geometric cardinality hypothesis of the coarse
covariance bound. The phases and link field need not be constant or small. -/
theorem isUnit_and_norm_inv_torusMeanField_coarse_le {ℓ J : ℕ} [NeZero ℓ] [NeZero J]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod (ℓ * J)) (Fin (n + 1)) 1 → Circle)
    (φ : (Fin (n + 1) → ZMod (ℓ * J)) → Circle)
    {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    let β := torusBlockIndex ℓ J (ι := Fin (n + 1))
    let D : Matrix ((Fin (n + 1) → ZMod J) × s) ((Fin (n + 1) → ZMod J) × s) ℂ :=
      (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : (Fin (n + 1) → ZMod (ℓ * J)) ×
        SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
          meanField p γ w ρ u β φ (ℓ : ℝ)⁻¹ b μ)
    IsUnit D ∧ ‖D⁻¹‖ ≤ b⁻¹ + μ⁻¹ := by
  apply isUnit_and_norm_inv_meanField_coarse_le p γ w ρ u _ φ
    (pow_ne_zero (n + 1) (NeZero.ne ℓ)) ?_
    (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos ℓ))) hb hμ hγ hρ hw0 hw
  intro e
  change #{x | EuclideanSpace.torusCoarse ℓ J x = e} = ℓ ^ (n + 1)
  simpa only [Fintype.card_fin] using
    EuclideanSpace.card_filter_torusCoarse_eq (L := ℓ) (N' := J) e

/-- With the running block coefficient, the covariance and its row sums are bounded uniformly
in the renormalization level, for every real link field and averaging phase. -/
theorem isUnit_and_norm_inv_levelMeanField_coarse_le {L J : ℕ} [NeZero L] [NeZero J]
    (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k)
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1 → Circle)
    (φ : (Fin (n + 1) → ZMod (L ^ k * J)) → Circle) {μ : ℝ} (hμ : 0 < μ)
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    let b := (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)
    let β := torusBlockIndex (L ^ k) J (ι := Fin (n + 1))
    let D : Matrix ((Fin (n + 1) → ZMod J) × s) ((Fin (n + 1) → ZMod J) × s) ℂ :=
      (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) ×
        SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
          meanField p γ w ρ u β φ (L ^ k : ℕ)⁻¹ b μ)
    IsUnit D ∧ ‖D⁻¹‖ ≤ (1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹ ∧
      ∀ a, ∑ a', ‖D⁻¹ a a'‖ ≤
        Fintype.card s * (J : ℝ) ^ (n + 1) * ((1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹) := by
  intro b β D
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have ht0 : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have ht1 : (L : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hLr
  have hbl : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.mpr ht1
  have hpow : ((L : ℝ)⁻¹) ^ k ≤ (L : ℝ)⁻¹ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    exact mul_le_of_le_one_left ht0 (pow_le_one₀ ht0 ht1.le)
  have hden : 0 < 1 - ((L : ℝ)⁻¹) ^ k := by linarith
  have hb : 1 - (L : ℝ)⁻¹ ≤ b := by
    apply (le_div_iff₀ hden).mpr
    have := pow_nonneg ht0 k
    nlinarith
  obtain ⟨hD, hnorm⟩ := isUnit_and_norm_inv_torusMeanField_coarse_le p γ w ρ u φ
    (hbl.trans_le hb) hμ hγ hρ hw0 hw
  have hbound : ‖D⁻¹‖ ≤ (1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹ :=
    hnorm.trans (add_le_add (inv_anti₀ hbl hb) le_rfl)
  refine ⟨hD, hbound, fun a ↦ ?_⟩
  calc
    _ ≤ ∑ _a' : (Fin (n + 1) → ZMod J) × s, ((1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹) :=
      sum_le_sum fun a' _ ↦ (norm_apply_le_l2_opNorm D⁻¹ a a').trans hbound
    _ = _ := by simp [mul_add, mul_comm, mul_assoc]

open ExteriorAlgebra in
/-- The actual massive coarse matrix normalizes the Berezin integral. A numerical field-weight
condition discharges the covariance row bounds, at every real connection and averaging phase.
The interaction may have a scalar term. -/
theorem norm_berezin_torusMeanField_mul_exp_div_det_sub_one_le
    {ℓ J : ℕ} [NeZero ℓ] [NeZero J] [LinearOrder ((Fin (n + 1) → ZMod J) × s)]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod (ℓ * J)) (Fin (n + 1)) 1 → Circle)
    (φ : (Fin (n + 1) → ZMod (ℓ * J)) → Circle)
    {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {a : ℝ} [Fact (∀ _ : ((Fin (n + 1) → ZMod J) × s) ×ₗ Fin 2, 0 < a)]
    (ha : 1 ≤ a) (hcov : Fintype.card s * (J : ℝ) ^ (n + 1) * (b⁻¹ + μ⁻¹) ≤ a)
    (V : WeightedEven (Pi.basisFun ℂ (((Fin (n + 1) → ZMod J) × s) ×ₗ Fin 2))
      (fun _ ↦ a)) :
    let β := torusBlockIndex ℓ J (ι := Fin (n + 1))
    let D : Matrix ((Fin (n + 1) → ZMod J) × s) ((Fin (n + 1) → ZMod J) × s) ℂ :=
      (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : (Fin (n + 1) → ZMod (ℓ * J)) ×
        SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1) *
          meanField p γ w ρ u β φ (ℓ : ℝ)⁻¹ b μ)
    ‖berezin (Pi.basisFun ℂ (((Fin (n + 1) → ZMod J) × s) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm D) * WeightedEven.val _ _ (NormedSpace.exp V)) /
        D.det - 1‖ ≤ Real.exp ‖V‖ - 1 := by
  intro β D
  obtain ⟨hD, hnorm⟩ := isUnit_and_norm_inv_torusMeanField_coarse_le
    p γ w ρ u φ hb hμ hγ hρ hw0 hw
  have hdet := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hrow (i) : ∑ j, ‖D⁻¹ i j‖ ≤ a := by
    calc
      _ ≤ ∑ _j : (Fin (n + 1) → ZMod J) × s, (b⁻¹ + μ⁻¹) :=
        sum_le_sum fun j _ ↦ (norm_apply_le_l2_opNorm D⁻¹ i j).trans hnorm
      _ = Fintype.card s * (J : ℝ) ^ (n + 1) * (b⁻¹ + μ⁻¹) := by
        simp [add_mul, mul_comm]
      _ ≤ a := hcov
  -- Align the equality instance before passing to the ordered Grassmann algebra.
  have hinst : (fun x y : (Fin (n + 1) → ZMod J) × s ↦ instDecidableEqProd x y) =
      LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [hinst] at hdet hrow ⊢
  let : DecidableEq ((Fin (n + 1) → ZMod J) × s) := LinearOrder.toDecidableEq
  have hC : IsUnit D⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hdet.inv
  have h := WeightedEven.norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le
    (w := fun _ ↦ a) D⁻¹ hC hrow (fun _ ↦ ha) V
  rwa [D.nonsing_inv_nonsing_inv hdet, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    mul_comm D.det⁻¹, ← div_eq_mul_inv] at h

end AffineSignedPerm

