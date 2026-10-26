/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantDisc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionTranspose

/-!
# Left and right mean fields on constant-connection discs

The complex contour bound applies to both `γ` and its dual representation `-γᵀ`.
Negating the real background and contour direction inverts the complex links and averaging
phases. The dual field is exactly the transpose of `b Q F⁻¹` multiplied by the number of
chamber sites per block. Thus the actual right field and normalized left field have the
same uniform component bound, with one constant preceding mesh, volume, and holonomy.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac LatticeGauge

namespace AffineSignedPerm

/-- The two reconstruction legs of the same complex operator have a common uniform disc.
The left field uses the actual inverse and average; its block-size factor is derived from
the torus geometry. No separate estimate or identification is assumed for the barred leg. -/
theorem exists_meanFieldC_constant_contour_left_right_bounds
    {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hn : 1 ≤ n) (hn' : n + 1 ≤ 3) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl : ℝ} (hbl : 0 < bl) :
    ∃ K ≥ 1, ∀ (L : ℕ) [NeZero L], Odd L →
      ∀ (k J : ℕ) [NeZero J] [LinearOrder ((Fin (n + 1) → ZMod J) × s)]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ 1 →
      ∀ ε : ℝ, 0 < ε →
      ∀ A : LatticeLink (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) → ℝ,
      (∀ l, ‖A l‖ ≤ ε / (L : ℝ) ^ k) →
      ∀ t : ℂ, t ∈ ball (0 : ℂ) (292 * ε * K)⁻¹ →
      let β := torusBlockIndex (L ^ k) J (ι := Fin (n + 1))
      let η : ℝ := (L ^ k : ℕ)⁻¹
      let z := fun l ↦ (constantLink (fun ν ↦ θ ν / (L ^ k : ℕ)) l : ℂ) *
        Complex.exp (t * (Complex.I *
          (A ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ)))
      let ψ := fun x ↦ Circle.toUnits (Circle.exp
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ)))) *
        Units.mk0 (Complex.exp (t * (Complex.I *
          (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ)) A : ℂ))))
            (Complex.exp_ne_zero _)
      let F := blockedOperatorC p γ w ρ β η b μ z ψ
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)
      let N := Fintype.card (SignedPerm (Fin (n + 1))) * (L ^ k) ^ (n + 1)
      IsUnit F.det ∧
      (∀ i, ∑ j, ‖meanFieldC p γ w ρ β η b μ z ψ i j‖ ≤ 3 * b * K) ∧
      (∀ i, ∑ j, ‖((N : ℂ) • ((b : ℂ) • (Q * F⁻¹))) j i‖ ≤ 3 * b * K) := by
  have hγt (ν) : (-(γ ν)ᵀ).IsHermitian := (hγ ν).transpose.neg
  have hγγt (ν ξ) : -(γ ν)ᵀ * -(γ ξ)ᵀ + -(γ ξ)ᵀ * -(γ ν)ᵀ =
      if ν = ξ then 2 else 0 := by
    simpa [apply_ite, add_comm] using congrArg Matrix.transpose (hγγ ν ξ)
  obtain ⟨K₀, hK₀, hbound₀⟩ := exists_meanFieldC_constant_contour_disc_bounds
    hn hn' hγ hγγ hw hρ hw0 hbl
  obtain ⟨K₁, hK₁, hbound₁⟩ := exists_meanFieldC_constant_contour_disc_bounds
    hn hn' hγt hγγt hw hρ hw0 hbl
  refine ⟨max K₀ K₁, hK₀.trans (le_max_left _ _), ?_⟩
  intro L _ hL k J _ _ p hp θ μ b hμ hμ1 hb hb1 ε hε A hA t ht β η z ψ F Q N
  have hb0 : 0 ≤ b := (hbl.trans_le hb).le
  have ht₀ : t ∈ ball (0 : ℂ) (292 * ε * K₀)⁻¹ := by
    apply (ball_subset_ball ?_) ht
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have ht₁ : t ∈ ball (0 : ℂ) (292 * ε * K₁)⁻¹ := by
    apply (ball_subset_ball ?_) ht
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hd₀ := hbound₀ L hL k J p hp θ μ b hμ hμ1 hb hb1 ε hε A hA 0 le_rfl t ht₀
  have hd₁ := hbound₁ L hL k J p hp (-θ) μ b hμ hμ1 hb hb1 ε hε (-A)
    (fun l ↦ by simpa only [Pi.neg_apply, norm_neg] using hA l) 0 le_rfl t ht₁
  have hz : (fun l ↦ (constantLink (fun ν ↦ (-θ) ν / (L ^ k : ℕ)) l : ℂ) *
      Complex.exp (t * (Complex.I *
        ((-A) ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ)))) =
      z⁻¹ := by
    funext l
    simp only [z, constantLink, Pi.neg_apply, neg_div, Circle.exp_neg, Circle.coe_inv,
      Complex.ofReal_neg, mul_neg, Complex.exp_neg, Pi.inv_apply, mul_inv]
  have hψ : (fun x ↦ Circle.toUnits (Circle.exp
      (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
        (fun l ↦ (-θ) l.dir / (L ^ k : ℕ)))) *
      Units.mk0 (Complex.exp (t * (Complex.I *
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ)) (-A) : ℂ))))
          (Complex.exp_ne_zero _)) = ψ⁻¹ := by
    funext x
    apply Units.ext
    simp only [ψ, Pi.neg_apply, neg_div, ← Pi.neg_def, map_neg, Circle.exp_neg, map_inv,
      Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Complex.ofReal_neg, mul_neg,
      Complex.exp_neg, Pi.inv_apply, mul_inv]
  have hrow₁ (i) : ∑ j, ‖meanFieldC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z⁻¹ ψ⁻¹ i j‖ ≤
      3 * b * K₁ := by
    have h := hd₁.2.1 i
    dsimp only at h
    rw [hz] at h
    rw [← hψ]
    exact h
  have hN : ∀ e, #{v : (Fin (n + 1) → ZMod (L ^ k * J)) ×
      SignedPerm (Fin (n + 1)) | β v.1 = e} = N :=
    fun e ↦ card_filter_torusCoarse_fst_eq e
  have hN0 : N ≠ 0 := mul_ne_zero Fintype.card_ne_zero
    (pow_ne_zero _ (pow_ne_zero _ hL.pos.ne'))
  refine ⟨hd₀.1, fun i ↦ (hd₀.2.1 i).trans ?_, fun i ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have hid := meanFieldC_neg_transpose_inv p γ w ρ β η b μ z ψ hw hN0 hN
    have h := hrow₁ i
    rw [hid] at h
    simpa only [F, Q, Matrix.smul_apply, transpose_apply] using
      h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end AffineSignedPerm
