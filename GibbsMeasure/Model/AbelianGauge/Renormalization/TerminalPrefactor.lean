/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantConnection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity

/-!
# The scalar prefactor of the terminal density

The terminal density `Y_* = e^{-ε^v ℓ³} R^tw_θ (1 + r_*)` (`AffineSignedPerm.terminalDensity`) has
the twist ratio `R^tw_θ = det D_k(c_θ) / det D_k(0)` of the coarse block operator
`D_k = AffineSignedPerm.coarseOperatorC` at the constant connection `θ / L^k` with the nested
contour block phases, against the trivial connection.

* `coarseOperatorC_circle`, `coarseOperatorC_one`: at a real connection and unimodular block
  phases the coarse operator is the block-penalty matrix `blockPenaltyDirac` of the rescaled
  chamber operator ([TP1] `eq:term-free-block-operators`, `D^bl_θ = b - b² Q T_θ⁻¹ Q*`);
* `coarseOperatorC_twist_zero`: the twist at `θ = 0` is the trivial connection;
* `exists_twistPrefactor_bounds` ([TP1] Proposition 4.3, `eq:term-twist-determinant-identity`
  and `eq:term-penalty-twist-bound`, for doubled Hermitian Clifford spins in dimensions two and
  three and the running penalty `b_k = (1 - L⁻¹)/(1 - L⁻ᵏ)`): `det D_k(0) > 0`,
  `det D_k(c_θ) > 0`, so `R^tw_θ > 0`, and
  `|log R^tw_θ| ≤ C (-log (1 - e^{-κ μ J})) + 2 S₄ K J^{d-4} e^{-g J}` with constants independent of
  the level `k ≥ 1`, the coarse side `J`, the mass `0 < μ ≤ 1` and `θ`
  (`AffineSignedPerm.exists_abs_log_det_nestedBlock_le`);
* `continuous_det_coarseOperatorC_twist`: `θ ↦ det D_k(c_θ)` is continuous
  (`AffineSignedPerm.continuousOn_coarseOperatorC`; the twisted fine block operator is the
  invertible `blockTorusOperator`).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), Proposition 4.3 (`prop:term-block-twist`) and Proposition 5.1.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac LatticeGauge
open scoped ComplexOrder

namespace AffineSignedPerm

section Real

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ)

/-- At a real connection `u` and unimodular block phases `φ` the coarse operator is the
block-penalty matrix of the rescaled chamber operator. -/
theorem coarseOperatorC_circle (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (φ : X → Circle) :
    coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (φ x)) =
      blockPenaltyDirac p (η⁻¹ • w) ρ (η⁻¹ * (ρ / 2 * ∑ i, w i) + μ)
        (fun v ↦ β v.1) (fun v ↦ φ v.1) γ u b :=
  smul_one_sub_smul_blockAverage_mul_meanField p γ w ρ u β φ η b μ hw

/-- The coarse operator of the trivial connection is the block-penalty matrix of the trivial
connection and phases. -/
theorem coarseOperatorC_one (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1 =
      blockPenaltyDirac p (η⁻¹ • w) ρ (η⁻¹ * (ρ / 2 * ∑ i, w i) + μ)
        (fun v ↦ β v.1) (fun _ ↦ 1) γ (fun _ ↦ 1) b := by
  have h := coarseOperatorC_circle p γ w ρ β η b μ hw (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [Circle.coe_one, map_one] at h
  exact h

end Real

section Torus

variable {n L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J)))

omit [NeZero L] [NeZero J] in
/-- The nested contour phases of the zero twist are trivial. -/
theorem exp_nestedContourSumₗ_zero (x : Fin (n + 1) → ZMod (L ^ k * J)) :
    Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
      (fun l ↦ (0 : Fin (n + 1) → ℝ) l.dir / (L ^ k : ℕ))) = 1 := by
  have h0 : (fun l : LatticeLink (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) ↦
      (0 : Fin (n + 1) → ℝ) l.dir / (L ^ k : ℕ)) = 0 := by
    funext l
    simp
  rw [h0, map_zero, Circle.exp_zero]

/-- **The twist at `θ = 0` is the trivial connection**: `D_k(c_0) = D_k(0)`. -/
theorem coarseOperatorC_twist_zero (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ η b μ : ℝ) :
    coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ
        (fun l ↦ (constantLink (fun ν ↦ (0 : Fin (n + 1) → ℝ) ν / (L ^ k : ℕ)) l : ℂ))
        (fun x ↦ Circle.toUnits (Circle.exp (Abelian.nestedContourSumₗ p L k
          (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ (0 : Fin (n + 1) → ℝ) l.dir / (L ^ k : ℕ))))) =
      coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) η b μ (fun _ ↦ 1) 1 := by
  have hz : (fun ν ↦ (0 : Fin (n + 1) → ℝ) ν / (L ^ k : ℕ)) = 0 := by
    funext ν
    simp
  have hzz : (fun l ↦ (constantLink (fun ν ↦ (0 : Fin (n + 1) → ℝ) ν / (L ^ k : ℕ)) l : ℂ)) =
      fun (_ : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1) ↦ (1 : ℂ) := by
    rw [hz, constantLink_zero]
    funext l
    exact Circle.coe_one
  have hψ : (fun x : Fin (n + 1) → ZMod (L ^ k * J) ↦ Circle.toUnits (Circle.exp
      (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
        (fun l ↦ (0 : Fin (n + 1) → ℝ) l.dir / (L ^ k : ℕ))))) = 1 := by
    funext x
    rw [exp_nestedContourSumₗ_zero p x, map_one]
    rfl
  rw [hzz, hψ]

/-- **The scalar prefactor** ([TP1] Proposition 4.3): for doubled Hermitian Clifford spins in
dimensions two and three, at the running penalty `b_k = (1 - L⁻¹)/(1 - L⁻ᵏ)`, mesh `L⁻ᵏ` and
mass `0 < μ ≤ 1`, the coarse operators of the trivial connection and of every constant twist
`θ / L^k` (with nested contour block phases) have positive determinants, and the twist ratio
`R^tw_θ = det D_k(c_θ) / det D_k(0)` obeys
`|log R^tw_θ| ≤ C (-log (1 - e^{-κ μ J})) + 2 S₄ K J^{d-4} e^{-g J}`, with constants chosen
before the level, the coarse side, the mass and the twist. -/
theorem exists_twistPrefactor_bounds
    {σ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hσ : ∀ ν, (σ ν).IsHermitian)
    (hσσ : ∀ ν ξ, σ ν * σ ξ + σ ξ * σ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : 1 ≤ n) (hn' : n ≤ 2) (hL : 1 < L) :
    ∃ κ > 0, ∃ C ≥ 0, ∃ K > 0, ∃ g > 0, g ≤ 1 ∧
      ∀ (k J : ℕ) [NeZero J], 1 ≤ k →
      ∀ (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ θ : Fin (n + 1) → ℝ,
      let Γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)
      let b := (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)
      let D := fun θ : Fin (n + 1) → ℝ ↦
        coarseOperatorC p Γ w ρ (torusBlockIndex (L ^ k) J) (L ^ k : ℕ)⁻¹ b μ
          (fun l ↦ (constantLink (fun ν ↦ θ ν / (L ^ k : ℕ)) l : ℂ))
          (fun x ↦ Circle.toUnits (Circle.exp (Abelian.nestedContourSumₗ p L k
            (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ)))))
      let D₀ := coarseOperatorC p Γ w ρ (torusBlockIndex (L ^ k) J) (L ^ k : ℕ)⁻¹ b μ
        (fun _ ↦ 1) 1
      0 < D₀.det ∧ 0 < (D θ).det ∧ 0 < (D θ).det / D₀.det ∧
        |Real.log ((D θ).det / D₀.det).re| ≤
          C * -Real.log (1 - Real.exp (-(κ * μ * J))) +
            2 * (∑' l : Fin (n + 1) → ℤ, ‖l‖ ^ (-4 : ℝ)) * K *
              (J : ℝ) ^ ((n + 1 : ℕ) - (4 : ℝ)) * Real.exp (-(g * J)) := by
  obtain ⟨κ, hκ, C, hC, K, hK, g, hg, hg1, hbound⟩ :=
    exists_abs_log_det_nestedBlock_le hσ hσσ hw hρ hw0 hn hn' hL
  refine ⟨κ, hκ, C, hC, K, hK, g, hg, hg1, ?_⟩
  intro k J _ hk p hp μ hμ hμ1 θ Γ b D D₀
  obtain ⟨hpos, hlog⟩ := hbound k J hk p hp μ hμ hμ1 θ 0
  obtain ⟨hpos₀, -⟩ := hbound k J hk p hp μ hμ hμ1 0 θ
  dsimp only at hpos hlog hpos₀
  have hDθ : D θ = (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) ×
        SignedPerm (Fin (n + 1)) ↦ torusBlockIndex (L ^ k) J v.1)
          (fun v ↦ Circle.exp (Abelian.nestedContourSumₗ p L k
            (fun ν ↦ ((v.1 ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ)))) *
        meanField p Γ w ρ (constantLink fun ν ↦ θ ν / (L ^ k : ℕ)) (torusBlockIndex (L ^ k) J)
          (fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k
            (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ))))
          (L ^ k : ℕ)⁻¹ b μ) := rfl
  have hD₀ : D₀ = D 0 := (coarseOperatorC_twist_zero p Γ w ρ _ b μ).symm
  have hD0 : D 0 = (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) ×
        SignedPerm (Fin (n + 1)) ↦ torusBlockIndex (L ^ k) J v.1)
          (fun v ↦ Circle.exp (Abelian.nestedContourSumₗ p L k
            (fun ν ↦ ((v.1 ν).val : ℤ)) (fun l ↦ (0 : Fin (n + 1) → ℝ) l.dir / (L ^ k : ℕ)))) *
        meanField p Γ w ρ (constantLink fun ν ↦ (0 : Fin (n + 1) → ℝ) ν / (L ^ k : ℕ))
          (torusBlockIndex (L ^ k) J)
          (fun x ↦ Circle.exp (Abelian.nestedContourSumₗ p L k
            (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ (0 : Fin (n + 1) → ℝ) l.dir / (L ^ k : ℕ))))
          (L ^ k : ℕ)⁻¹ b μ) := rfl
  rw [← hDθ] at hpos hlog
  rw [← hD0] at hlog hpos₀
  rw [← hD₀] at hlog hpos₀
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 hpos
  obtain ⟨hre₀, him₀⟩ := Complex.pos_iff.1 hpos₀
  have hratio : (D θ).det / D₀.det = (((D θ).det.re / D₀.det.re : ℝ) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (D θ).det, ← Complex.re_add_im D₀.det, ← him, ← him₀]
    push_cast
    simp
  refine ⟨hpos₀, hpos, ?_, ?_⟩
  · rw [hratio]
    exact Complex.zero_lt_real.2 (div_pos hre hre₀)
  · rw [hratio, Complex.ofReal_re]
    exact hlog

/-- **The twisted coarse determinant is continuous in the twist**: for Hermitian Clifford spins,
`μ ≥ 0` and `b > 0`, `θ ↦ det D_k(c_θ)` is continuous, since the twisted fine block operator is
the invertible `blockTorusOperator`. -/
theorem continuous_det_coarseOperatorC_twist {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ μ b : ℝ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) (hμ : 0 ≤ μ) (hb : 0 < b) :
    Continuous fun θ : Fin (n + 1) → ℝ ↦
      (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) (L ^ k : ℕ)⁻¹ b μ
        (fun l ↦ (constantLink (fun ν ↦ θ ν / (L ^ k : ℕ)) l : ℂ))
        (fun x ↦ Circle.toUnits (Circle.exp (Abelian.nestedContourSumₗ p L k
          (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ)))))).det := by
  have hz (l : CubicalCell (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) 1) :
      Continuous fun θ : Fin (n + 1) → ℝ ↦
        ((constantLink (fun ν ↦ θ ν / (L ^ k : ℕ)) l : Circle) : ℂ) := by
    simp only [constantLink]
    exact continuous_subtype_val.comp
      (Circle.exp.continuous.comp ((continuous_apply _).div_const _))
  have hψ (x : Fin (n + 1) → ZMod (L ^ k * J)) :
      Continuous fun θ : Fin (n + 1) → ℝ ↦ ((Circle.toUnits (Circle.exp
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ)))) : ℂˣ) : ℂ) := by
    have hsum : (fun θ : Fin (n + 1) → ℝ ↦ Abelian.nestedContourSumₗ p L k
        (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ))) =
        fun θ ↦ ∑ ν, θ ν / (L ^ k : ℕ) *
          (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℝ) := by
      funext θ
      exact Abelian.nestedContourSumₗ_const p L k _ (fun ν ↦ θ ν / (L ^ k : ℕ))
    have hc : Continuous fun θ : Fin (n + 1) → ℝ ↦ Abelian.nestedContourSumₗ p L k
        (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ)) := by
      rw [hsum]
      exact continuous_finsetSum _ fun ν _ ↦ ((continuous_apply ν).div_const _).mul
        continuous_const
    have heq : (fun θ : Fin (n + 1) → ℝ ↦ ((Circle.toUnits (Circle.exp
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ)))) : ℂˣ) : ℂ)) =
        fun θ ↦ ((Circle.exp (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ))) : Circle) : ℂ) := by
      funext θ
      simp
    rw [heq]
    exact continuous_subtype_val.comp (Circle.exp.continuous.comp hc)
  have hF (θ : Fin (n + 1) → ℝ) :
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) (L ^ k : ℕ)⁻¹ b μ
        (fun l ↦ (constantLink (fun ν ↦ θ ν / (L ^ k : ℕ)) l : ℂ))
        (fun x ↦ Circle.toUnits (Circle.exp (Abelian.nestedContourSumₗ p L k
          (fun ν ↦ ((x ν).val : ℤ)) (fun l ↦ θ l.dir / (L ^ k : ℕ)))))).det ≠ 0 := by
    have h := blockedOperator_constant_eq_blockTorusOperator p γ w ρ μ b hw θ
    have hu := isUnit_blockTorusOperator p hp hγ hγγ hw hρ hw0 hμ hb θ
    rw [← h] at hu
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have hD := continuousOn_coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
    (L ^ k : ℕ)⁻¹ b μ (S := Set.univ) (fun l ↦ (hz l).continuousOn)
    (fun θ _ l ↦ Circle.coe_ne_zero _) (fun x ↦ (hψ x).continuousOn) (fun θ _ ↦ hF θ)
  rw [continuousOn_univ] at hD
  exact hD.matrix_det

end Torus

end AffineSignedPerm
