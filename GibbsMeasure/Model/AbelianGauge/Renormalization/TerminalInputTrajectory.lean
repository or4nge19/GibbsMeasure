/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorantDecay
public import GibbsMeasure.Model.ChamberDirac.TerminalTorus
public import GibbsMeasure.Model.ChamberDirac.TorusChart
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling

/-!
# The terminal input at a trajectory connection, in physical units

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413), the entry `|S_*| ≤ C^F E`,
`E(y, y') = e^{-γ^F d(y, y')}`, for the terminal operator `F_* = D_A + μ_* + b_* J P_* J^*`
(eq:interacting-terminal-operators l.17311–17319, the blocked operator at `k = k_*`) at a `U(1)`
connection of the domain of the walk expansion: the links within `δ` of a pure gauge on every
cube neighbourhood of the walk window, the averaging phases within `ℓ₁ δ` of that gauge times a
block constant (eq:local-small-gauge l.7221, prop:walk-propagator-bounds l.7375–7395 at `y = ∞`).

WEAKER than the print, first: `ϑ`, `K = C^F` and `γ^F = min(ϑ/2, 1)` are existential constants of
the carrier's walk expansion, not the calibrated `C^F ≥ 608 e max(1, b) a'` (l.17382–17386;
Divergences QED3-ORDERED-CALIBRATION); the entry `S_*` only (not `δS_*`, `H_*`, `δH_*`); `U(1)`
connections only; the domain is the carrier's walk window (`sc K' = ℓ₁ J`, `ℓ₁ ∣ sc`, `sc/ℓ₁` odd,
`3 sc + ℓ₁ ≤ ℓ₁ J`, `4 ℓ₁ < sc`, `sc ≥ M₀ ℓ₁`; the print has `ℓ_* > 2M + 2`, `γ^F M ≥ 16`,
l.17306–17307), with the phases a hypothesis (the print reads them off the connection). STRONGER:
the constants are chosen before the volume, the mesh `1/ℓ₁`, the window, the penalty in a fixed
positive interval, the mass in `[0, 1]` and the connection, in every dimension `n + 1 ≥ 2`.

The proof calibrates
`ChamberDirac.exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_le` (lattice units, walk
block factor one: with one penalty coefficient the coarse pieces cancel,
`ChamberDirac.sum_smul_penaltyPiece_const`) to the physical operator at mesh `η = 1/ℓ₁` through
`blockMajorantNorm_inv_blockedOperatorC` (`‖F⁻¹‖ = η ‖S_lat(η μ, η b)‖`) and
`ChamberDirac.chamberDiracC_coe`; one weighted row gives the pointwise decay
(`Matrix.blockMajorant_le_of_blockMajorantNorm_expWeight_le`) and the sup distance is at most the
`ℓ¹` distance (`LatticeGauge.torusSupDist_le_torusDist`).

* `exists_blockMajorantNorm_inv_blockedOperatorC_torus_le`: invertibility, the weighted block
  Schur bound and the pointwise decay of `F⁻¹`.

## References

* QED3.tex 31a47c5: l.7221, l.7375–7396, l.17306–17319, l.17353–17413.
* FBM1: *Chamber fermion locality and local integration*, Proposition 3.3.
-/

@[expose] public section

noncomputable section

open Matrix Finset Function LatticeGauge CubicalCell ChamberDirac
open scoped NNReal

namespace AffineSignedPerm

/-- Label RV127-h: "eq:interacting-terminal-input, the entry S_* only, at ANY U(1) link field u and
Circle phases φ of the stated domain ('trajectory connection' names no object of the chain: that the
chain's connections and their nested averaging phases satisfy the two closeness hypotheses is not
shown). Hypotheses: (1) the print's domain G̃_* in carrier form, real part only: u within δ ≤ c_δ
L^{-k} of a pure gauge on the neighbouring cubes (the print: 11M-enlargements, with 6Le_*^ε ≤ 1 and
3Me_*^ε ≤ 1); (2) NOT in the print: the averaging phases are a free variable within L^k δ of that
gauge times a block constant (the print defines them from A, l.17329–17331, with the bound
(3/2)e_*|B|_∞, l.17334, so the hypothesis is met only after enlarging δ by 3/2). Window: ℓ_* ≥ 3M +
1, M odd > 4, M ≥ M₀ (the print: ℓ_* > 2M + 2, γ^F M ≥ 16). Constants ϑ, K = C^F ≥ 1, M₀, c_δ
existential, bound before the volume, mesh, window, penalty, mass and connection (window form:
before L). Conclusion of the trajectory statement: F invertible, the weighted Schur bound in the ℓ¹
distance, and the printed pointwise bound `|S_*|(y,y') ≤ C^F e^{-γ^F d(y,y')}` in the periodic sup
distance of the unit lattice, γ^F = min(ϑ/2, 1). The window statement concludes the two Schur-norm
forms only. Not stated: δS_*, H_*, δH_*, analyticity, the complex domain 𝒲."
**eq:interacting-terminal-input, the entry `S_*`, at a `U(1)` connection of the walk window, in
physical units** (QED3.tex 31a47c5 l.17409–17413; eq:global-propagator-bounds at `y = ∞`,
l.7391–7396). WEAKER than the print, first: `ϑ`, `K = C^F ≥ 1`, `γ^F = min(ϑ/2, 1)` existential (not
the calibrated `C^F`); the entry `S_*` only; `U(1)` links `u` and phases `ψ`; the carrier's window
with the phases a hypothesis. For doubled Hermitian Clifford spins in dimension `n + 1 ≥ 2`,
positive balanced weights, `ρ > 0` and a penalty interval `0 < b_l ≤ b ≤ b_u`: on the torus
`(ℤ/ℓ₁ J)^(n+1)` with the unit blocks of side `ℓ₁`, mesh `1/ℓ₁` and mass `0 ≤ μ ≤ 1`, for every
window `sc K' = ℓ₁ J` with `sc ≥ M₀ ℓ₁`, every link field within `δ ≤ c_δ / ℓ₁` of a pure gauge
`g_k` on each cube neighbourhood and phases within `ℓ₁ δ` of `g_k` times a block constant there,
the physical blocked operator `F` is invertible, `‖F⁻¹‖_{e^{(ϑ/2) d₁}} ≤ K` (`d₁` the `ℓ¹` distance
of the block torus) and `|F⁻¹|(y, y') ≤ K e^{-min(ϑ/2, 1) d(y, y')}` (`d` the periodic sup
distance). -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_torus_le {n : ℕ} {s : Type*} [Fintype s]
    [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    {bl bu : ℝ} (hbl : 0 < bl) (hbu : 0 ≤ bu) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ K : ℝ, 1 ≤ K ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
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
      IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ
          (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (ψ x))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
            torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
          (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (ψ x)))⁻¹ : ℝ) ≤ K ∧
      ∀ y y' : Fin (n + 1) → ZMod J, blockMajorant
          (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
            torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
          (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ
            (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (ψ x)))⁻¹ y y' ≤
        K * Real.exp (-(min (ϑ / 2) 1 * (ZMod.torusSupDist y y' : ℝ))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, H⟩ :=
    exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_le γ w ρ hn hγ hγγ hw hρ hw0 1
      (b := bu) (κ := bl) hbu hbl
  refine ⟨ϑ, hϑ, max 1 (2 ^ (n + 3) * C * Real.exp (ϑ * (n + 1)) *
      (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1)), le_max_left _ _, 2 ^ (n + 3) * CC * C,
    1 / (2 * (CV * C + 1)), by positivity, fun {J} _ ℓ₁ _ p hp b hb hb' μ hμ hμ1 sc K' _ hNK hdvd
      hodd hN3 h4 hM u ψ g δ hδ hδℓ hu hψ ↦ ?_⟩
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
  obtain ⟨hF, hS⟩ := H (J := J) (B := Fin (n + 1) → ZMod J) ℓ₁ p hp (torusBlockIndex ℓ₁ J) hβ 1
    (blockMean_one_mul_self (s := s)
      (fun v : (Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1)) ↦
        torusBlockIndex ℓ₁ J v.1)) 1 isHermitian_one (one_mul 1) (((ℓ₁ : ℕ) : ℝ)⁻¹ * b) hb'κ
    hb'b (((ℓ₁ : ℕ) : ℝ)⁻¹ * μ) hm0 hm1 sc K' hNK hdvd' hodd' hN3' h4' hM' u (fun v ↦ ψ v.1)
    (fun v ↦ ψ v.1) g δ hδ hu
    (fun k ↦ (hψ k).imp fun c hc v hv ↦ by simpa only [Pi.one_apply, one_mul] using hc v.1 hv)
    (fun k ↦ (hψ k).imp fun c hc v hv ↦ hc v.1 hv) hsmall
  have e := blockMajorantNorm_inv_blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J)
    ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (ψ x)) hw hη
    (expWeight (ϑ / 2) torusDist)
  have hW : (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
      (fun a : ((Fin (n + 1) → ZMod (ℓ₁ * J)) × SignedPerm (Fin (n + 1))) × s ↦
        torusBlockIndex ℓ₁ J a.1.1) (fun a ↦ torusBlockIndex ℓ₁ J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex ℓ₁ J) ((ℓ₁ : ℕ) : ℝ)⁻¹ b μ
        (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (ψ x)))⁻¹ : ℝ) ≤
      max 1 (2 ^ (n + 3) * C * Real.exp (ϑ * (n + 1)) *
        (2 / (1 - Real.exp (-(ϑ / 2)))) ^ (n + 1)) := by
    refine e.trans_le (le_trans ?_ (le_max_right _ _))
    rw [chamberDiracC_coe]
    rw [add_comm (((ℓ₁ : ℕ) : ℝ)⁻¹ * μ) (ρ / 2 * ∑ i, w i)] at hS
    exact hS
  refine ⟨?_, hW, fun y y' ↦ ?_⟩
  · rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ _ _ b μ _ _ hw hη.ne', det_smul,
      chamberDiracC_coe]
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
