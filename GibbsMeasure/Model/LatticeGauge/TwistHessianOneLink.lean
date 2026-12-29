/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TwistHessianGaugeDirection
public import GibbsMeasure.Model.LatticeGauge.FlatHessian

/-!
# The Hessian at a gauge direction at one twisted link

Said first: this file is a DATUM, not a statement of the print. It is the kernel test of the
linear half of T. Bałaban, CMP 99 (1985), 389, (3.117), p. 419
(`fderiv_fderiv_plaquetteAction_gaugeDirection_apply`): the source's operators are on a domain
with Dirichlet conditions (p. 417); here the torus `(ℤ/2)²` with all plaquettes, the colour
algebra of the complex `2 × 2` matrices with the `L²` operator norm and `τ = re tr` (`reTrace`).

What the conclusion `S″(0)(D(W) ω, Y) = -S′(0)(c⁽¹⁾(Y, ω))` can see: over a commutative algebra
`c⁽¹⁾ = 0` at every background, and at a flat background the current vanishes, so both sides are
`0` there. The datum below is neither: the background `W` is the unit on every link but
`⟨0, 0⟩`, where it is `u = diag (i, -i)`, with `Ad u σ₁ = -σ₁ ≠ σ₁`; the gauge function is `σ₁`
at the site `0` and the field `σ₂` on the link `⟨0, 0⟩`. Then `c⁽¹⁾(Y, ω)(⟨0, 0⟩) = -σ₃`, the
current at that link is `J = 2 σ₃ ≠ 0` (the background is not critical) and the Hessian of the
action on the pair `(D(W) ω, Y)` is `4`: the gauge defect is visible at this background. The
matrices `H D` and `𝒦` are not evaluated here. It does NOT show: a bound; a small field (`u` is
far from `1`); a domain with Dirichlet conditions.

* `exists_oneLink_fderiv_fderiv_plaquetteAction_gaugeDirection_eq`: the datum, with the trace
  hypothesis of `fderiv_fderiv_plaquetteAction_gaugeDirection_apply` shown as a conjunct.
-/

@[expose] public section

open Complex Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- The complex `2 × 2` matrices. -/
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Said first: a DATUM (the kernel test of T. Bałaban, CMP 99 (1985), 389, (3.117), p. 419; the
source's operator is on a domain with Dirichlet conditions, p. 417, here all plaquettes of the
torus `(ℤ/2)²`), not a statement of the print.

**The Hessian at a gauge direction at one twisted link is not zero**: at the colour algebra of the
complex `2 × 2` matrices with `τ = re tr`, the background `W` equal to `u = diag (i, -i)` on the
link `⟨0, 0⟩` and to `1` elsewhere, the gauge function `σ₁ δ_0` and the field `σ₂ δ_{⟨0, 0⟩}`:
`τ` is a trace (the hypothesis of `fderiv_fderiv_plaquetteAction_gaugeDirection_apply`),
`Ad u σ₁ = -σ₁`, `c⁽¹⁾(Y, ω)(⟨0, 0⟩) = -σ₃`, the current at `⟨0, 0⟩` is `2 σ₃` and
`S″(0)(D(W) ω, Y) = 4`. -/
theorem exists_oneLink_fderiv_fderiv_plaquetteAction_gaugeDirection_eq :
    ∃ (u : unitary M₂) (σ₁ σ₂ : selfAdjoint M₂)
      (W : LatticeLink (Fin 2 → ZMod 2) (Fin 2) → unitary M₂),
      (u : M₂) = !![I, 0; 0, -I] ∧ (σ₁ : M₂) = !![0, 1; 1, 0] ∧ (σ₂ : M₂) = !![0, -I; I, 0] ∧
      W = (fun l ↦ if l = ⟨0, 0⟩ then u else 1) ∧
      (∀ a b : M₂, reTrace (Fin 2) (a * b) = reTrace (Fin 2) (b * a)) ∧
      (u : M₂) * σ₁ * star (u : M₂) = -(σ₁ : M₂) ∧
      gaugeChartCross (Pi.single · 1) W
          (fun l ↦ ((Pi.single (⟨0, 0⟩ : LatticeLink (Fin 2 → ZMod 2) (Fin 2)) σ₂ :
            LatticeLink (Fin 2 → ZMod 2) (Fin 2) → selfAdjoint M₂) l : M₂))
          (fun x ↦ ((Pi.single (0 : Fin 2 → ZMod 2) σ₁ : (Fin 2 → ZMod 2) → selfAdjoint M₂) x :
            M₂)) ⟨0, 0⟩ = !![-1, 0; 0, 1] ∧
      current (Pi.single · 1) (ContinuousLinearMap.id ℂ M₂) 1 W ⟨0, 0⟩ = !![2, 0; 0, -2] ∧
      fderiv ℝ (fderiv ℝ fun Z ↦ plaquetteAction (Pi.single · 1) (reTrace (Fin 2)) univ
          (twistField W Z)) 0 (gaugeDirection (Pi.single · 1) W (Pi.single 0 σ₁))
        (Pi.single ⟨0, 0⟩ σ₂) = 4 := by
  have hu : (!![I, 0; 0, -I] : M₂) ∈ unitary M₂ := by
    refine Matrix.mem_unitaryGroup_iff.2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have h₁ : (!![0, 1; 1, 0] : M₂) ∈ selfAdjoint M₂ := by
    rw [selfAdjoint.mem_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have h₂ : (!![0, -I; I, 0] : M₂) ∈ selfAdjoint M₂ := by
    rw [selfAdjoint.mem_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  obtain ⟨u, hu'⟩ : ∃ u : unitary M₂, (u : M₂) = !![I, 0; 0, -I] := ⟨⟨_, hu⟩, rfl⟩
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ : selfAdjoint M₂, (σ : M₂) = !![0, 1; 1, 0] := ⟨⟨_, h₁⟩, rfl⟩
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ : selfAdjoint M₂, (σ : M₂) = !![0, -I; I, 0] := ⟨⟨_, h₂⟩, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (Fin 2 → ZMod 2) (Fin 2) → unitary M₂,
      W = fun l ↦ if l = ⟨0, 0⟩ then u else 1 := ⟨_, rfl⟩
  have hne : (0 + Pi.single 0 1 : Fin 2 → ZMod 2) ≠ 0 := by decide
  have hs : (Pi.single 1 1 : Fin 2 → ZMod 2) ≠ 0 := by decide
  have hs' : (-Pi.single 1 1 : Fin 2 → ZMod 2) ≠ 0 := by decide
  have hz : (1 : ZMod 2) ≠ 0 := by decide
  have hf : (1 : Fin 2) ≠ 0 := by decide
  have hW₀ : W ⟨0, 0⟩ = u := by simp [hW]
  have h0 (b : Bool) : pathHolonomy (Pi.single · 1) W (0 : Fin 2 → ZMod 2) (stapleWord 0 0 b) =
      1 := pathHolonomy_stapleWord_self (Pi.single · 1) W 0 0 b
  have h1 (b : Bool) : pathHolonomy (Pi.single · 1) W (0 : Fin 2 → ZMod 2) (stapleWord 0 1 b) =
      u := by
    cases b <;> simp [hW, stapleWord, stepTransport, stepTarget, hs, hs', hz, hf]
  have hJ : current (Pi.single · 1) (ContinuousLinearMap.id ℂ M₂) 1 W ⟨0, 0⟩ =
      !![2, 0; 0, -2] := by
    rw [current_unitary]
    simp only [Fin.sum_univ_two, Fintype.sum_bool, h0, h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [imaginaryPart_apply_coe, hu', Matrix.star_apply] <;>
      norm_num [Complex.ext_iff]
  refine ⟨u, σ₁, σ₂, W, hu', hσ₁, hσ₂, hW, reTrace_mul_comm, ?_, ?_, hJ, ?_⟩
  · rw [hu', hσ₁]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp only [gaugeChartCross, LatticeLink.target_mk, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      hW₀, hu', hσ₁, hσ₂, ZeroMemClass.coe_zero, mul_zero, zero_mul, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ring.lie_def] <;> norm_num [Complex.ext_iff]
  · rw [fderiv_fderiv_plaquetteAction_gaugeDirection_apply_eq_sum_currentLinkInsertion
      (Pi.single · 1) (reTrace (Fin 2)) reTrace_mul_comm reTrace_star (ContinuousLinearMap.id ℂ M₂)
      one_ne_zero W (Pi.single 0 σ₁) (Pi.single ⟨0, 0⟩ σ₂) fun _ _ ↦ rfl,
      Finset.sum_eq_single ⟨0, 0⟩ (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl]; simp)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Pi.single_eq_same, currentLinkInsertion, LinearMap.coe_mk, AddHom.coe_mk,
      LatticeLink.target_mk, hJ, hW₀, hu', hσ₁, hσ₂, Pi.single_eq_of_ne hne,
      ZeroMemClass.coe_zero, mul_zero, zero_mul, add_zero]
    norm_num [reTrace_apply, Matrix.trace_fin_two, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two]

end LatticeGauge
