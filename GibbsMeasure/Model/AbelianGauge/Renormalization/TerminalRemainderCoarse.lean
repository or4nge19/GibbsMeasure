/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStop

/-!
# The terminal remainder at a coarse datum, from the interaction bound

The last paragraph of the proof of prop:term-remainder (QED3.tex 31a47c5 l.14979–14995) at the
carrier's coarse operator: the twist reference `D(u, ψ_t)` at a `U(1)` link field with unimodular
phases, the real covariance formula, the first three stop conditions, the exact Gaussian identity
eq:term-terminal-Gaussian and the crude bound eq:interacting-crude-Gaussian give
`Y = e^{-ε^v ℓ³} R^tw (1 + r)`, `‖r‖ ≤ ε₁ = ½ e^{1/4-9ε}`, from the first line of
eq:term-terminal-interaction-bound.

* `AffineSignedPerm.isUnit_and_norm_terminalRemainder_le_of_termStop`: the bound on the
  normalized remainder, and `AffineSignedPerm.exists_terminalDensity_eq_mul_one_add_of_termStop`:
  the statement; both REDUCTIONS on that bound (the conclusion of lem:terminal-common-perturbation).
* `AffineSignedPerm.weightedCoeffNorm_gaussianForm_sub_self_add_norm_reweight_zero_le`: a
  WITNESS of its premise, at the twist itself with zero interaction.

WEAKER than the print, first: the premise; a coarse datum in the place of the trajectory's
terminal function `Y_*(A + c_θ)` (its identification along the controlled trajectory,
eq:term-iterated-density, and the lemma at the step data are not stated here); the twist is any
`U(1)` link field with unimodular phases; `R^tw` is normalised at `D(1, 1)`, the reference of
`terminalDensity` (the print's `D_k(0)` is the antiperiodic one); no continuity clause.

## References

* QED3.tex 31a47c5: l.14831–14858, l.14899–14958, l.14961–14999.
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)] {wt : (B × s) ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < wt q)]

/-- **The normalized terminal remainder at a coarse datum, from the interaction bound** (QED3.tex
31a47c5, proof of prop:term-remainder l.14979–14995): REDUCTION, NOT the source statement. PREMISE,
named first: `hV`, the first line of eq:term-terminal-interaction-bound (l.14948–14953) in the
summed form of the lemma's table (l.14931–14946) at the weight `a₂ = C₀⁻¹ e^{-1/4+ε}` (`hwt`,
l.14918). Weaker than the print, first: the premise; a coarse datum in the place of the
trajectory's terminal function; the twist is any `U(1)` link field with unimodular phases. Under
the first three stop conditions (l.14832–14836) the twist operator `D(u, ψ_t)` is invertible and
`r_* = ∫ e^{-⟨Ψ̄, D(z, ψ) Ψ⟩} e^V / det D(u, ψ_t) - 1` has `‖r_*‖ ≤ ½ e^{1/4-9ε} = ε₁`. -/
theorem isUnit_and_norm_terminalRemainder_le_of_termStop (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hb1 : b ≤ 1) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (ψt : X → ℂˣ) (hψt : ∀ x, ‖(ψt x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt).det)
    {e ε C₀ cκ cfl : ℝ} {ℓ : ℕ} (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (hC₀ : 1 ≤ C₀) (hℓ : 1 ≤ ℓ) (hcard : (Fintype.card (B × s) : ℝ) ≤ 4 * (ℓ : ℝ) ^ 3)
    (hcκ : 0 ≤ cκ) (hcfl : 0 ≤ cfl) (hwt : ∀ q, wt q = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (hs₁ : 8 * C₀ ^ 2 * (ℓ : ℝ) ^ 6 * (b⁻¹ + μ⁻¹) ≤ e ^ (-ε / 2))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (ℓ : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1)
    (hV : weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ -
          coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt)) +
        ‖WeightedEven.reweight _ 1 wt V‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (ℓ : ℝ) ^ 3) :
    IsUnit (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt).det ∧
      ‖berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ)) *
            WeightedEven.val _ 1 (NormedSpace.exp V)) /
          (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt).det - 1‖ ≤
        1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  have hD := (norm_inv_coarseOperatorC_le_inv_add_inv_of_circle p γ w ρ β η b μ hγ hρ hw0
    hwb hη hb hμ hN0 hN u ψt hψt hF).1
  have hrows := sum_norm_inv_coarseOperatorC_apply_le_inv_add_inv_of_circle p γ w ρ β η b μ hγ
    hρ hw0 hwb hη hb hμ hN0 hN u ψt hψt hF
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hcov := AbelianGauge.termStop_covariance_le he0 he1 hε hC₀ hℓ' hb hb1 hμ hs₁
  have hexp := (AbelianGauge.termStop_interaction_le (CK := 0) (Kpol := cκ) he0 he1 hε0 hC₀
    (Nat.cast_nonneg ℓ) le_rfl (by positivity) hcκ le_rfl hcfl hs₂ hs₃).2.2.2.2.2
  have hsum : 0 < b⁻¹ + μ⁻¹ := add_pos (inv_pos.2 hb) (inv_pos.2 hμ)
  have hrow : ∀ j, ∑ k, ‖(coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt)⁻¹ j k‖ ≤
      wt (toLex (j, 0)) := fun j ↦ by
    rw [hwt]
    calc _ ≤ (Fintype.card (B × s) : ℝ) * (b⁻¹ + μ⁻¹) := hrows j
      _ ≤ 4 * (ℓ : ℝ) ^ 3 * (b⁻¹ + μ⁻¹) := mul_le_mul_of_nonneg_right hcard hsum.le
      _ ≤ _ := hcov.1.trans hcov.2.1
  have hbar : ∀ j : B × s, 1 ≤ wt (toLex (j, 1)) := fun j ↦ by
    rw [hwt]
    exact hcov.2.2.2
  have hcr := WeightedEven.norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le_exp_norm
    (w := wt) (coarseOperatorC p γ w ρ β η b μ z ψ)
    (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt) (by convert hD) (by convert hrow)
    hbar (WeightedEven.reweight _ 1 wt V)
  rw [WeightedEven.val_exp_reweight] at hcr
  have hfin : ‖berezin (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ)) *
        WeightedEven.val _ 1 (NormedSpace.exp V)) /
      (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt).det - 1‖ ≤
      Real.exp (weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ -
          coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt)) +
        ‖WeightedEven.reweight _ 1 wt V‖) - 1 := by
    convert hcr using 4
    congr!
  have hx0 : 0 ≤ (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (ℓ : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_pos_of_pos he0 _).le)
      (pow_nonneg (Nat.cast_nonneg ℓ) 3)
  exact ⟨hD, hfin.trans ((sub_le_sub_right (Real.exp_le_exp.2 hV) 1).trans (hexp _ hx0 le_rfl))⟩

/-- **prop:term-remainder at a coarse datum, from the interaction bound** (QED3.tex 31a47c5
eq:term-density-remainder l.14964–14969, proof l.14979–14995): REDUCTION, NOT the source
statement. PREMISE, named first: `hV`, the first line of eq:term-terminal-interaction-bound
(l.14948–14953) in the summed form of the lemma's table (l.14931–14946): at the weight
`a₂ = C₀⁻¹ e^{-1/4+ε}` (`hwt`, l.14918) the coefficient norm of the coarse quadratic change
`D(z, ψ) - D(u, ψ_t)` plus that of the interaction `V` is at most `(2C₀ + c_κ + 4) e^{1/4-8ε} ℓ³`.
Weaker than the print, first: the premise; a coarse datum in the place of the trajectory's
terminal function at `A + c_θ`; the twist is any `U(1)` link field `u` with unimodular phases
`ψ_t` (the print: the constant `c_θ` at real `θ`); `R^tw = det D(u, ψ_t) / det D(1, 1)` in the
normalisation of `terminalDensity`; no continuity clause. Discharged: the real covariance formula
and its rows (`|B × s| ≤ 4 ℓ³`), the first three stop conditions of eq:term-stop-conditions
(l.14832–14836) into the row weight `a₂` and `a₂ ≥ 1`, the crude Gaussian bound and
`e^x - 1 ≤ 2x`. Conclusion: `Y = e^{-ε^v ℓ³} R^tw (1 + r)` with `‖r‖ ≤ ½ e^{1/4-9ε} = ε₁`
(eq:term-remainder-errors l.14855–14858). -/
theorem exists_terminalDensity_eq_mul_one_add_of_termStop (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hb1 : b ≤ 1) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (ψt : X → ℂˣ) (hψt : ∀ x, ‖(ψt x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt).det)
    {e ε C₀ cκ cfl : ℝ} {ℓ : ℕ} (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (hC₀ : 1 ≤ C₀) (hℓ : 1 ≤ ℓ) (hcard : (Fintype.card (B × s) : ℝ) ≤ 4 * (ℓ : ℝ) ^ 3)
    (hcκ : 0 ≤ cκ) (hcfl : 0 ≤ cfl) (hwt : ∀ q, wt q = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (hs₁ : 8 * C₀ ^ 2 * (ℓ : ℝ) ^ 6 * (b⁻¹ + μ⁻¹) ≤ e ^ (-ε / 2))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (ℓ : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8) (εv : ℝ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1)
    (hV : weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ -
          coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt)) +
        ‖WeightedEven.reweight _ 1 wt V‖ ≤
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * (ℓ : ℝ) ^ 3) :
    ∃ r : ℂ, terminalDensity p γ w ρ β η b μ εv ℓ 0 z ψ V =
        Real.exp (-(εv * (ℓ : ℝ) ^ 3)) *
          ((coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt).det /
            (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  have H := isUnit_and_norm_terminalRemainder_le_of_termStop p γ w ρ β η b μ hγ hρ hw0 hwb hη hb
    hb1 hμ hN0 hN u ψt hψt hF he0 he1 hε0 hε hC₀ hℓ hcard hcκ hcfl hwt hs₁ hs₂ hs₃ z ψ V hV
  have hdet : (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψt).det ≠ 0 := H.1.ne_zero
  have key : ∀ a d E Y : ℂ, d ≠ 0 → a⁻¹ * E * Y = E * (d / a) * (1 + (Y / d - 1)) :=
    fun a d E Y hd ↦ by
      rw [add_sub_cancel, div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (-(a⁻¹ * E * Y)) * mul_inv_cancel₀ hd
  refine ⟨_, ?_, H.2⟩
  rw [terminalDensity_eq_mul_berezin, add_zero, Complex.ofReal_exp]
  exact key _ _ _ _ hdet

/-- **The premise of `exists_terminalDensity_eq_mul_one_add_of_termStop` at the twist itself**
(a WITNESS; QED3.tex 31a47c5 eq:term-terminal-interaction-bound l.14948–14953 at `B = c_θ` and
zero interaction): the quadratic change vanishes and so does the interaction, so `hV` holds for
every nonnegative right side. It does NOT show the premise at the step data of the trajectory
(lem:terminal-common-perturbation at the actual activities and mass). -/
theorem weightedCoeffNorm_gaussianForm_sub_self_add_norm_reweight_zero_le
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) {x : ℝ} (hx : 0 ≤ x) :
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) wt
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ z ψ -
          coarseOperatorC p γ w ρ β η b μ z ψ)) +
        ‖WeightedEven.reweight _ 1 wt (0 : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1)‖ ≤
      x := by
  have h := weightedCoeffNorm_gaussianForm_le
    (coarseOperatorC p γ w ρ β η b μ z ψ - coarseOperatorC p γ w ρ β η b μ z ψ)
    (w := wt) (fun q ↦ (Fact.out (p := ∀ q, 0 < wt q) q).le)
  rw [sub_self] at h ⊢
  simp only [Matrix.zero_apply, _root_.norm_zero, zero_mul, Finset.sum_const_zero] at h
  rw [map_zero, _root_.norm_zero, add_zero]
  exact h.trans hx

end AffineSignedPerm
