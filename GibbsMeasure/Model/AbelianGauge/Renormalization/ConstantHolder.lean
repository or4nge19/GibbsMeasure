/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantConnection
public import GibbsMeasure.Model.ChamberDirac.BlockHolderBound
public import GibbsMeasure.Mathlib.Analysis.Matrix.RowSum

/-!
# Covariant Hölder quotients of the constant-connection mean field

The actual nested-contour mean field inherits the inverse Hölder bound through its block lift.
The lift has component row norm one, independently of the block volume and chamber labels.
Thus the quotient rows are bounded by `b C`, uniformly in mesh, volume, and arbitrary real
holonomy, including all pair separations and pairs within a chamber cluster.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge ChamberDirac

namespace AffineSignedPerm

/-- All covariant pair rows of the actual constant-connection mean field are uniformly
bounded. The nested-contour phases and mesh normalization are the ones in `meanField`. -/
theorem exists_sum_norm_holderQuotient_mul_meanField_constant_le
    {s : Type*} [Fintype s] [DecidableEq s]
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu α : ℝ} (hbl : 0 < bl)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C ≥ 0, ∀ (L : ℕ) [NeZero L] (k J : ℕ) [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin 3 → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu →
      let β := torusBlockIndex (L ^ k) J (ι := Fin 3)
      let φ := fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k
        (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ)))
      let H := meanField p γ w ρ (constantLink fun ν ↦ θ ν / (L ^ k : ℕ))
        β φ (L ^ k : ℕ)⁻¹ b μ
      ∀ {Q : Type*} (fst snd : Q → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (q : Q × s),
      ∑ j, ‖(Matrix.holderQuotient (s := s)
        (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2))
        (fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (L ^ k : ℕ)) ^ α)
        (fun q ↦ (Circle.exp (∑ ν, θ ν / (L ^ k : ℕ) *
          ((snd q).1 ν - (fst q).1 ν)) : ℂ)) * H) q j‖ ≤ b * C := by
  obtain ⟨C, hC, hbound⟩ := exists_sum_norm_holderQuotient_mul_blockTorusOperator_inv_le
    (bu := bu) hγ hγγ hw hρ hw0 hbl hα0 hα1
  refine ⟨C, hC, ?_⟩
  intro L _ k J _ p hp θ μ b hμ hμ1 hb hb' β φ H Q fst snd q
  let lift := blockLift (s := s)
    (fun v : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3) ↦ β v.1) (fun v ↦ φ v.1)
  have hH : H = (b : ℂ) • ((blockTorusOperator p γ w ρ μ b θ)⁻¹ * lift) := by
    have hF := blockedOperator_constant_eq_blockTorusOperator p γ w ρ μ b hw θ
    change H = (b : ℂ) • (_ * lift)
    rw [← hF]
    rfl
  have hlift (i) : ∑ j, ‖lift i j‖ ≤ 1 := by
    have he (j) : lift i j = if j = (β i.1.1, i.2) then
        starRingEnd ℂ (φ i.1.1 : ℂ) else 0 := by
      simp only [lift, blockLift_apply]
      congr 1
      apply propext
      exact ⟨fun h ↦ Prod.ext h.1.symm h.2.symm,
        fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩
    simp only [he, apply_ite norm, Complex.norm_conj, Circle.norm_coe, norm_zero]
    simp
  rw [hH, Matrix.mul_smul, ← Matrix.mul_assoc]
  simp only [Matrix.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (hbl.le.trans hb), ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hbl.le.trans hb)
  exact (sum_norm_mul_apply_le_of_row_sum_le _ lift hlift q).trans
    (by simpa only [mul_one] using hbound (L ^ k) J p hp θ μ b hμ hμ1 hb hb' fst snd q)

end AffineSignedPerm
