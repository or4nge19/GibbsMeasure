/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInputComplex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTrajectory

/-!
# The terminal input in physical units at complex links and phases

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413), the entry `|S_*| ≤ C^F E`, on the
domain `𝒲` (l.17416–17422), whose points carry a complex part: complex links `z` and complex
averaging phases `ψ'` near a `U(1)` connection of the walk window, alongside the `U(1)` statement
`exists_blockMajorantNorm_inv_blockedOperatorC_torus_le`.

WEAKER than the print, first: `ϑ`, `K = C^F`, `γ^F = min(ϑ/2, 1)` and the closeness scales `c_δ`,
`c_ε` are existential constants (not the calibrated `C^F`, l.17382–17386); the entry `S_*` only;
depths from one on; the complex data enter as a deviation `ε ≤ c_ε / ℓ₁` of the links, of their
inverses and of the block ratios of the phases (`ℓ₁ ε`) from a `U(1)` datum of the carrier's walk
window, and the bound is reached by the Neumann series from the `U(1)` walk bound, not by the
print's walk expansion at the complex connection.

* `exists_blockMajorantNorm_inv_blockedOperatorC_torus_complex_le`: invertibility, the weighted
  block Schur bound and the pointwise decay of `F(z, ψ')⁻¹`.

## References

* QED3.tex 31a47c5: l.7215–7224, l.7375–7396, l.17306–17319, l.17409–17422.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function LatticeGauge CubicalCell ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

/-- **eq:interacting-terminal-input, the entry `S_*`, at complex links and phases near a `U(1)`
connection of the walk window, in physical units** (QED3.tex 31a47c5 l.17409–17413 on the domain
`𝒲` of l.17416–17422; eq:global-propagator-bounds at `y = ∞`, l.7391–7396). WEAKER than the print,
first: `ϑ`, `K = C^F ≥ 1`, `γ^F = min(ϑ/2, 1)`, `M₀`, `c_δ`, `c_ε` existential (not the calibrated
`C^F`); the entry `S_*` only; the carrier's window with the `U(1)` phases a hypothesis; the complex
data a deviation `ε` with `ε ℓ₁ ≤ c_ε` of the links (and their inverses) and of the block ratios
of the phases (`ℓ₁ ε`) from the `U(1)` datum `(u, ψ)`; the proof is the Neumann series from the
`U(1)` walk bound, not the print's walk expansion at complex `A`. For doubled Hermitian Clifford
spins in dimension `n + 1 ≥ 2`, positive balanced weights, `ρ > 0` and a penalty interval
`0 < b_l ≤ b ≤ b_u`, on every window of `(ℤ/ℓ₁ J)^(n+1)` and for `u`, `ψ` as in
`exists_blockMajorantNorm_inv_blockedOperatorC_torus_le`: the physical blocked operator
`F(z, ψ')` is invertible, `‖F⁻¹‖_{e^{(ϑ/2) d₁}} ≤ K` and
`|F⁻¹|(y, y') ≤ K e^{-min(ϑ/2, 1) d(y, y')}`. At `z = coe ∘ u`, `ψ' = Circle.toUnits ∘ ψ` and
`ε = 0` every complex hypothesis holds: the conclusion is that of the `U(1)` statement, with a
constant at most twice its constant. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_torus_complex_le {n : ℕ} {s : Type*}
    [Fintype s] [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {bl bu : ℝ} (hbl : 0 < bl) (hbu : 0 ≤ bu) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ K : ℝ, 1 ≤ K ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧ ∃ cε : ℝ, 0 < cε ∧
      ∀ {J : ℕ} [NeZero J] (ℓ₁ : ℕ) [NeZero ℓ₁]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ₁ * J))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ b : ℝ, bl ≤ b → b ≤ bu → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = ℓ₁ * J → ℓ₁ ∣ sc → Odd (sc / ℓ₁) →
      3 * sc + ℓ₁ ≤ ℓ₁ * J → 4 * ℓ₁ < sc → M₀ * ℓ₁ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod (ℓ₁ * J)) (Fin (n + 1)) 1 → Circle)
        (ψ : (Fin (n + 1) → ZMod (ℓ₁ * J)) → Circle)
        (g : (Fin (n + 1) → ZMod K') → (Fin (n + 1) → ZMod (ℓ₁ * J)) → Circle) (δ : ℝ), 0 ≤ δ →
      δ * ℓ₁ ≤ cδ →
      (∀ k x ν, x ∈ cubeSites sc K' (cubeNeighbours k) →
        ‖(u (linkEquiv (x, ν)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, ν))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin (n + 1) → ZMod J) → Circle, ∀ x, x ∈ cubeSites sc K' (cubeNeighbours k) →
        ‖(ψ x : ℂ) - (g k x * c₁ (torusBlockIndex ℓ₁ J x) : Circle)‖ ≤ ℓ₁ * δ) →
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod (ℓ₁ * J)) (Fin (n + 1)) 1 → ℂ)
        (ψ' : (Fin (n + 1) → ZMod (ℓ₁ * J)) → ℂˣ) (ε : ℝ), 0 ≤ ε → ε * ℓ₁ ≤ cε →
      (∀ l, ‖z l - (u l : ℂ)‖ ≤ ε ∧ ‖(z l)⁻¹ - (u l : ℂ)⁻¹‖ ≤ ε) →
      (∀ x x', torusBlockIndex ℓ₁ J x = torusBlockIndex ℓ₁ J x' →
        ‖(ψ' x : ℂ)⁻¹ * ψ' x' - (ψ x : ℂ)⁻¹ * ψ x'‖ ≤ ℓ₁ * ε) →
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ z ψ').det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
            torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
          (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ z ψ')⁻¹ :
            ℝ) ≤ K ∧
      ∀ y y' : Fin (n + 1) → ZMod J, blockMajorant
          (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
            torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
          (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ z ψ')⁻¹ y y' ≤
        K * Real.exp (-(min (ϑ / 2) 1 * (ZMod.torusSupDist y y' : ℝ))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CV', hCV', H⟩ :=
    exists_smul_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_torus_le γ w ρ hn hγ hγγ
      hw hρ hw0 1 (b := bu) (κ := bl) hbu hbl
  refine ⟨ϑ, hϑ, max 1 (2 * (2 ^ (n + 3) * C * Real.exp (ϑ * (n + 1)) *
      (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1))), le_max_left _ _, 2 ^ (n + 3) * CC * C,
    1 / (2 * (CV * C + 1)), by positivity, 1 / (2 * (CV' * (2 ^ (n + 3) * C) + 1)),
    by positivity, fun {J} _ ℓ₁ _ p hp b hb hb' μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM u ψ g δ
      hδ hδℓ hu hψ z ψ' ε hε hεℓ hz hψ' ↦ ?_⟩
  have hℓ : (0 : ℝ) < ℓ₁ := by exact_mod_cast NeZero.pos ℓ₁
  have hη : (0 : ℝ) < ((ℓ₁ : ℕ) : ℝ)⁻¹ := inv_pos.2 hℓ
  have hb'κ : bl / ℓ₁ ≤ ((ℓ₁ : ℕ) : ℝ)⁻¹ * b := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hb hη.le
  have hb'b : ((ℓ₁ : ℕ) : ℝ)⁻¹ * b ≤ bu / ℓ₁ := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hb' hη.le
  have hm0 : 0 ≤ ((ℓ₁ : ℕ) : ℝ)⁻¹ * μ := mul_nonneg hη.le hμ
  have hm1 : ((ℓ₁ : ℕ) : ℝ)⁻¹ * μ ≤ 1 / ℓ₁ := by
    rw [one_div]
    exact mul_le_of_le_one_right hη.le hμ1
  have hβ : IsTorusBlocks (1 * ℓ₁) (torusBlockIndex (ι := Fin (n + 1)) ℓ₁ J) := by
    rw [one_mul]
    exact isTorusBlocks_torusBlockIndex ℓ₁ J
  have hdvd' : 1 * ℓ₁ ∣ sc := by rwa [one_mul]
  have hodd' : Odd (sc / (1 * ℓ₁)) := by rwa [one_mul]
  have hN3' : 3 * sc + 1 * ℓ₁ ≤ ℓ₁ * J := by rwa [one_mul]
  have h4' : 4 * (1 * ℓ₁) < sc := by rwa [one_mul]
  have hM' : (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc :=
    calc (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) = 2 ^ (n + 3) * CC * C * ℓ₁ := by ring
      _ ≤ sc := hM
  have hCVC : 0 ≤ CV * C := mul_nonneg hCV hC
  have hsmall : CV * δ * (C * ℓ₁) ≤ 1 / 2 := by
    have h1 : CV * δ * (C * ℓ₁) = CV * C * (δ * ℓ₁) := by ring
    have h2 : CV * C * (δ * ℓ₁) ≤ CV * C * (1 / (2 * (CV * C + 1))) :=
      mul_le_mul_of_nonneg_left hδℓ hCVC
    have h3 : CV * C * (1 / (2 * (CV * C + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hCV'C : 0 ≤ CV' * (2 ^ (n + 3) * C) := by positivity
  have hsmall' : CV' * ε * (2 ^ (n + 3) * (C * ℓ₁)) ≤ 1 / 2 := by
    have h1 : CV' * ε * (2 ^ (n + 3) * (C * ℓ₁)) = CV' * (2 ^ (n + 3) * C) * (ε * ℓ₁) := by
      ring
    have h2 : CV' * (2 ^ (n + 3) * C) * (ε * ℓ₁) ≤
        CV' * (2 ^ (n + 3) * C) * (1 / (2 * (CV' * (2 ^ (n + 3) * C) + 1))) :=
      mul_le_mul_of_nonneg_left hεℓ hCV'C
    have h3 : CV' * (2 ^ (n + 3) * C) * (1 / (2 * (CV' * (2 ^ (n + 3) * C) + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨hF, hS⟩ := H (J := J) (B := Fin (n + 1) → ZMod J) ℓ₁ p hp (torusBlockIndex ℓ₁ J) hβ 1
    (blockMean_one_mul_self (s := s)
      (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦
        torusBlockIndex ℓ₁ J v.1)) 1 isHermitian_one (one_mul 1) (((ℓ₁ : ℕ) : ℝ)⁻¹ * b) hb'κ
    hb'b (((ℓ₁ : ℕ) : ℝ)⁻¹ * μ) hm0 hm1 sc K' hNK hdvd' hodd' hN3' h4' hM' u (fun v ↦ ψ v.1)
    (fun v ↦ ψ v.1) g δ hδ hu
    (fun k ↦ (hψ k).imp fun c hc v hv ↦ by simpa only [Pi.one_apply, one_mul] using hc v.1 hv)
    (fun k ↦ (hψ k).imp fun c hc v hv ↦ hc v.1 hv) hsmall z (fun v ↦ ψ' v.1) ε hε hz
    (fun v v' h ↦ hψ' v.1 v'.1 h) hsmall'
  have e := blockMajorantNorm_inv_blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J)
    ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ z ψ' hw hη (expWeight (ϑ / 2) torusDist)
  have hW : (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
      (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
        torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ z ψ')⁻¹ : ℝ) ≤
      max 1 (2 * (2 ^ (n + 3) * C * Real.exp (ϑ * (n + 1)) *
        (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1))) := by
    refine e.trans_le (le_trans ?_ (le_max_right _ _))
    rw [add_comm (((ℓ₁ : ℕ) : ℝ)⁻¹ * μ) (ρ / 2 * ∑ i, w i)] at hS
    exact hS
  refine ⟨?_, hW, fun y y' ↦ ?_⟩
  · rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ _ _ b μ _ _ hw hη.ne', det_smul]
    rw [add_comm (((ℓ₁ : ℕ) : ℝ)⁻¹ * μ) (ρ / 2 * ∑ i, w i)] at hF
    refine (IsUnit.pow _ (isUnit_iff_ne_zero.2 ?_)).mul hF
    exact inv_ne_zero (Complex.ofReal_ne_zero.2 hη.ne')
  · have h1 := Matrix.blockMajorant_le_of_blockMajorantNorm_expWeight_le hW y y'
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (zero_le_one.trans (le_max_left _ _)))
    have hd := torusSupDist_le_torusDist y y'
    have hs0 : (0 : ℝ) ≤ ZMod.torusSupDist y y' := Nat.cast_nonneg _
    have hmul : min (ϑ / 2) 1 * (ZMod.torusSupDist y y' : ℝ) ≤ ϑ / 2 * torusDist y y' :=
      mul_le_mul (min_le_left _ _) hd hs0 (by positivity)
    linarith

end AffineSignedPerm
