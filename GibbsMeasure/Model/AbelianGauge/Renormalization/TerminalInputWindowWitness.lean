/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators

/-!
# The window of the terminal input is met; the insertions at a window connection

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413) on the connection domain
(l.7213–7224), in the form `exists_blockMajorantNorm_inv_blockedOperatorC_window_le` gives it, and
the two response statements that take it as their premise (the proof of prop:interacting-one-cell,
l.18220–18235) with that premise discharged.

WEAKER than the print, first: the constants `ϑ`, `𝒮`, `M₀`, `c_δ` are existential constants of
the carrier's walk expansion (not the calibrated `C^F`, `𝒮 = C^F (24/γ^F)³`, l.17382–17386,
l.17440); the entry `S_*` only; `U(1)` links and phases; the window and the closeness of the links
to a pure gauge and of the phases to that gauge times a block constant are hypotheses (the print
reads the phases off the connection, l.17329–17331).

* `exists_blockMajorantNorm_inv_blockedOperatorC_window_gauge_le`: a WITNESS that the window and
  closeness hypotheses hold together, at every gauge transform of a link field within `c_δ L^{-k}`
  of one on the windows of cube side `L^k M`, with the phases the gauge; the trivial connection
  and every pure gauge are cases.
* `exists_gaugeLinkField_ne_one`: a pure gauge that is not the trivial connection.
* `exists_insertionBounds_coarseOperatorC_window`:
  `AffineSignedPerm.insertionBounds_coarseOperatorC_of_terminalInput` at the source data with
  `hF`, `hS` discharged at the weight one.
* `exists_norm_tsum_trace_log_coarseOperatorC_window`:
  `AffineSignedPerm.norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput` likewise, with the
  equal blocks and the unit modulus of the phases discharged.

## References

* QED3.tex 31a47c5: l.7213–7224, l.17306–17331, l.17409–17413, l.18169–18235.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The window and closeness hypotheses of the terminal input hold together** (a WITNESS for
`exists_blockMajorantNorm_inv_blockedOperatorC_window_le`; QED3.tex 31a47c5
eq:interacting-terminal-input l.17409–17413 on the domain l.7213–7224). WEAKER than the print,
first: the constants of that statement (existential, not the calibrated `C^F`); the entry `S_*`
only; `U(1)` links. On the window of cube side `sc = L^k M` (`M` odd, `5 ≤ M`, `M₀ ≤ M`) of the
torus `(ℤ/L^k M K')³` (`K' ≥ 4`), at the gauge transform `dg₀ · u` of any link field `u` within
`c_δ L^{-k}` of one, with the phases `g₀`: the closeness hypotheses hold with `g_j = g₀` on every
cube, `c₁ = 1` and `δ = c_δ L^{-k}`, so the physical blocked operator is invertible with both
norms of its inverse at most `𝒮`. Cases: the trivial connection (`g₀ = 1`, `u = 1`), every pure
gauge (`u = 1`; `exists_gaugeLinkField_ne_one` gives one that is not trivial), every link field
within `c_δ L^{-k}` of one (`g₀ = 1`; e.g. a constant one with nontrivial holonomy). NOT SHOWN:
that the phases `g₀` are the print's averaging phases of the connection (l.17329–17331); a
connection that is not a gauge transform of a field near one on the whole torus; the calibrated
constants. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_window_gauge_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (M : ℕ) [NeZero M], Odd M → 5 ≤ M → M₀ ≤ M → ∀ (K' : ℕ) [NeZero K'], 4 ≤ K' →
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (g₀ : (Fin 3 → ZMod (L ^ k * (M * K'))) → Circle)
        (u : CubicalCell (Fin 3 → ZMod (L ^ k * (M * K'))) (Fin 3) 1 → Circle),
      (∀ l, ‖(u l : ℂ) - 1‖ ≤ cδ / ((L ^ k : ℕ) : ℝ)) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (M * K'))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (M * K') (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ ((gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ l * u l : Circle) : ℂ))
          (fun x ↦ Circle.toUnits (g₀ x))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod (L ^ k * (M * K'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) (M * K') (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * (M * K'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) (M * K') (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (M * K') (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (fun l ↦
              ((gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ l * u l : Circle) : ℂ))
            (fun x ↦ Circle.toUnits (g₀ x)))⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * (M * K'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) (M * K') (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * (M * K'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) (M * K') (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (M * K') (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (fun l ↦
              ((gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ l * u l : Circle) : ℂ))
            (fun x ↦ Circle.toUnits (g₀ x)))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk M _ hMo hM5 hM₀ K' _ hK' μ hμ hμ1 g₀ u
    hu ↦ ?_⟩
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk' : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hLk
  have hodd : Odd (L ^ k * M / L ^ k) := by
    rw [Nat.mul_div_cancel_left M hLk]
    exact hMo
  have hN3 : 3 * (L ^ k * M) + L ^ k ≤ L ^ k * (M * K') := by
    have h1 : M * 4 ≤ M * K' := Nat.mul_le_mul_left M hK'
    have h2 : 3 * M + 1 ≤ M * K' := by omega
    calc 3 * (L ^ k * M) + L ^ k = L ^ k * (3 * M + 1) := by ring
      _ ≤ L ^ k * (M * K') := Nat.mul_le_mul_left _ h2
  have h4 : 4 * L ^ k < L ^ k * M := by
    rw [mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hLk
  have hM : M₀ * ((L ^ k : ℕ) : ℝ) ≤ ((L ^ k * M : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_comm (((L ^ k : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_right hM₀ hLk'.le
  have hδ : 0 ≤ cδ / ((L ^ k : ℕ) : ℝ) := div_nonneg hcδ.le hLk'.le
  have hδℓ : cδ / ((L ^ k : ℕ) : ℝ) * ((L ^ k : ℕ) : ℝ) ≤ cδ := by
    rw [div_mul_cancel₀ _ hLk'.ne']
  refine H L hL hL1 k hk (M * K') μ hμ hμ1 (L ^ k * M) K' (by ring) (dvd_mul_right _ _) hodd hN3
    h4 hM (fun l ↦ gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ l * u l) g₀
    (fun _ ↦ g₀) (cδ / ((L ^ k : ℕ) : ℝ)) hδ hδℓ (fun j x ν _ ↦ ?_) (fun j ↦ ⟨1, fun x _ ↦ ?_⟩)
  · have e : ((gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ (linkEquiv (x, ν)) *
          u (linkEquiv (x, ν)) : Circle) : ℂ) -
        (gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ (linkEquiv (x, ν)) : ℂ) =
        (gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ (linkEquiv (x, ν)) : ℂ) *
          ((u (linkEquiv (x, ν)) : ℂ) - 1) := by
      rw [Circle.coe_mul]
      ring
    have hn : ‖((gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ (linkEquiv (x, ν)) *
          u (linkEquiv (x, ν)) : Circle) : ℂ) -
        (gaugeLinkField (ZMod.torusCast (L ^ k * (M * K'))) g₀ (linkEquiv (x, ν)) : ℂ)‖ =
        ‖(u (linkEquiv (x, ν)) : ℂ) - 1‖ := by
      rw [e, norm_mul, Circle.norm_coe, one_mul]
    exact hn.le.trans (hu _)
  · simp only [Pi.one_apply, mul_one, sub_self, norm_zero]
    exact mul_nonneg hLk'.le hδ

/-- **A pure gauge that is not the trivial connection**: on `(ℤ/T)^(n+1)` with `T ≥ 2` the gauge
transformation equal to `e^{iπ}` at the origin and to `1` elsewhere has a link field that is not
one (its link `0 → e_0` carries `-1`). With it the pure-gauge case of
`exists_blockMajorantNorm_inv_blockedOperatorC_window_gauge_le` is not the trivial connection. -/
theorem exists_gaugeLinkField_ne_one {n T : ℕ} [NeZero T] (hT : 1 < T) :
    ∃ g₀ : (Fin (n + 1) → ZMod T) → Circle, gaugeLinkField (ZMod.torusCast T) g₀ ≠ 1 := by
  have : Fact (1 < T) := ⟨hT⟩
  classical
  refine ⟨fun x ↦ if x = 0 then Circle.exp Real.pi else 1, fun h ↦ ?_⟩
  have h1 := congrFun h (linkEquiv ((0 : Fin (n + 1) → ZMod T), (0 : Fin (n + 1))))
  rw [gaugeLinkField_linkEquiv, ZMod.torusCast_single] at h1
  have hne : (0 : Fin (n + 1) → ZMod T) + Pi.single 0 1 ≠ 0 := by
    rw [zero_add]
    intro h0
    have h00 := congrFun h0 0
    simp at h00
  simp only [↓reduceIte, hne, mul_one, Pi.one_apply] at h1
  have h2 := congrArg (fun z : Circle ↦ (z : ℂ)) h1
  simp only [Circle.coe_inv, Circle.coe_exp, Circle.coe_one, Complex.exp_pi_mul_I] at h2
  norm_num at h2

open scoped Matrix.Norms.L2Operator in
/-- **The insertion bounds at a `U(1)` connection of the walk window, the terminal input
discharged** (`AffineSignedPerm.insertionBounds_coarseOperatorC_of_terminalInput` at the source's
chamber data with `hF`, `hS` from `exists_blockMajorantNorm_inv_blockedOperatorC_window_le` at the
weight one and the face neighbours of the blocks; QED3.tex 31a47c5 l.18222–18227 with
eq:interacting-terminal-input l.17409–17413). WEAKER than the print, first: `C_K' = 1328 𝒮²` for
the proof's `C_K = 226 𝒮²`; `𝒮`, `M₀`, `c_δ` existential (not the calibrated `C^F (24/γ^F)³`,
l.17440); `U(1)` links `u` and phases `φ`; the window and the two closeness hypotheses (the print
reads the phases off the connection, l.17329–17331); the curve data, the smallness
`146 ε 𝒮 ≤ 1/2` and the covariance `‖D_k⁻¹‖ ≤ g_1` are hypotheses, as in the original. The
constants are chosen before `L`, `k`, `N'`, the mass, the window, the connection and the curve.
For `T ∈ [0, 1]` the insertion `X(T) = D_k(u, φ)⁻¹ (D_k(u e^{T c}, φ e^{T d}) - D_k(u, φ))` has
`‖X(T)‖ ≤ 2 g_1 C_K' ε` and `‖X(T)‖_{𝔖_1} ≤ 4 g_1 C_K' ε |P|`. -/
theorem exists_insertionBounds_coarseOperatorC_window {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → Circle)
        (φ : (Fin 3 → ZMod (L ^ k * N')) → Circle)
        (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N')) → Circle) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        ‖(u (linkEquiv (x, ν)) : ℂ) -
          gaugeLinkField (ZMod.torusCast (L ^ k * N')) (g j) (linkEquiv (x, ν))‖ ≤ δ) →
      (∀ j, ∃ c₁ : (Fin 3 → ZMod N') → Circle, ∀ x, x ∈ cubeSites sc K' (cubeNeighbours j) →
        ‖(φ x : ℂ) - (g j x * c₁ (torusBlockIndex (L ^ k) N' x) : Circle)‖ ≤
          ((L ^ k : ℕ) : ℝ) * δ) →
      ∀ (c : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ)
        (P : Finset (Fin 3 → ZMod N')) (ε θ h 𝔦 : ℝ), 0 ≤ ε → 0 ≤ θ → 0 ≤ h → θ * h ≤ 8 →
        𝔦 ≤ 1 / 4 →
      (∀ x, bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N' (siteCast rfl x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N'
            (siteCast rfl (chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3)).1) ∈
            P) →
      (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      ∀ (U : ℂ → (Fin 3 → ZMod (L ^ k * N')) → ℂˣ) (d : (Fin 3 → ZMod (L ^ k * N')) → ℂ),
      (∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) →
      (∀ x, ‖d x‖ ≤
        3 / 2 * ε * (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P then 1 else 0)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (fun l ↦ (u l : ℂ) * Complex.exp (t * c l)) x
          (Fin.last 3)‖ ≤ θ) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        ‖(((fun x ↦ Circle.toUnits (φ x)) * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        ‖(((((fun x ↦ Circle.toUnits (φ x)) * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
          Real.exp (3 * 𝔦 / 2)) →
      146 * ε * 𝒮 ≤ 1 / 2 → ∀ g₁ : ℝ,
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x)))⁻¹‖ ≤ g₁ →
      ∀ T ∈ Set.Icc (0 : ℝ) 1,
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ (u l : ℂ) * Complex.exp (T * c l)) ((fun x ↦ Circle.toUnits (φ x)) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x)))‖ ≤ 2 * g₁ * (1328 * 𝒮 ^ 2) * ε ∧
      traceNorm ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ (u l : ℂ) * Complex.exp (T * c l)) ((fun x ↦ Circle.toUnits (φ x)) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x)))) ≤ 4 * g₁ * (1328 * 𝒮 ^ 2) * ε * #P := by
  obtain ⟨ϑ, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_le hρ
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N' _ μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM
    u φ g δ hδ hδℓ hu hφ c P ε θ h 𝔦 hε hθ hh hθh h𝔦 hcP hcε hhop U d hU hd hz hψ hψ' hsmall g₁
    hD T hT ↦ ?_⟩
  obtain ⟨hF, -, hS⟩ := H L hL hL1 k hk N' μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM u φ g δ hδ hδℓ
    hu hφ
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : (0 : ℝ) ≤ blockPenaltyCoeff (L : ℝ) k := by
    have hbm := sub_le_blockPenaltyCoeff hL1' hk
    have h1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1'.le
    linarith
  exact insertionBounds_coarseOperatorC_of_terminalInput (ZMod.torusCast (L ^ k * N'))
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
    sum_smul_bondDirection_standard hη hb0 hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one) (by simp) hε hθ hh hθh
    h𝔦 hcP hcε hhop (fun x ↦ Circle.toUnits (φ x)) d hU hd hz hψ hψ' h𝒮 hF hS hsmall hD hT

/-- **`|g_D^0| ≤ B_1` at a `U(1)` connection of the walk window, the terminal input discharged**
(`AffineSignedPerm.norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput` at the source's
chamber data with `hF`, `hS` from `exists_blockMajorantNorm_inv_blockedOperatorC_window_le` at the
weight one, the face neighbours of the blocks, the `(L^k)³` sites of every block and the unit
modulus of the phases; QED3.tex 31a47c5 eq:interacting-free-coarse-log l.18169–18172, `B_1`
l.18180, condition l.18190, proof l.18220–18235, with eq:interacting-terminal-input
l.17409–17413). WEAKER than the print, first: `C_K' = 1328 𝒮²` for the proof's `C_K`; `𝒮`, `M₀`,
`c_δ` existential (not the calibrated constants, l.17440); `U(1)` links `u` and phases `φ`; the
window and the two closeness hypotheses (the print reads the phases off the connection,
l.17329–17331); the curve data, `146 ε 𝒮 ≤ 1/2`, `0 < μ` and the condition `2 g_1 C_K' x ≤ 1/2`
are hypotheses, as in the original. The constants are chosen before `L`, `k`, `N'`, the mass, the
window, the connection and the curve. For `T ∈ [0, 1]` the trace of the logarithmic series of
`X(T)` has modulus at most `16 g_1 C_K' p x` (`g_1 = b₋⁻¹ + 4/μ₋`) and exponential
`det D_k(u e^{T c}, φ e^{T d}) / det D_k(u, φ)`. -/
theorem exists_norm_tsum_trace_log_coarseOperatorC_window {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → Circle)
        (φ : (Fin 3 → ZMod (L ^ k * N')) → Circle)
        (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N')) → Circle) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        ‖(u (linkEquiv (x, ν)) : ℂ) -
          gaugeLinkField (ZMod.torusCast (L ^ k * N')) (g j) (linkEquiv (x, ν))‖ ≤ δ) →
      (∀ j, ∃ c₁ : (Fin 3 → ZMod N') → Circle, ∀ x, x ∈ cubeSites sc K' (cubeNeighbours j) →
        ‖(φ x : ℂ) - (g j x * c₁ (torusBlockIndex (L ^ k) N' x) : Circle)‖ ≤
          ((L ^ k : ℕ) : ℝ) * δ) →
      ∀ (c : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ)
        (P : Finset (Fin 3 → ZMod N')) (ε θ h 𝔦 : ℝ), 0 ≤ ε → 0 ≤ θ → 0 ≤ h → θ * h ≤ 8 →
        𝔦 ≤ 1 / 4 →
      (∀ x, bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N' (siteCast rfl x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N'
            (siteCast rfl (chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3)).1) ∈
            P) →
      (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      ∀ (U : ℂ → (Fin 3 → ZMod (L ^ k * N')) → ℂˣ) (d : (Fin 3 → ZMod (L ^ k * N')) → ℂ),
      (∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) →
      (∀ x, ‖d x‖ ≤
        3 / 2 * ε * (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P then 1 else 0)) →
      0 < μ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (fun l ↦ (u l : ℂ) * Complex.exp (t * c l)) x
          (Fin.last 3)‖ ≤ θ) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        ‖(((fun x ↦ Circle.toUnits (φ x)) * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        ‖(((((fun x ↦ Circle.toUnits (φ x)) * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
          Real.exp (3 * 𝔦 / 2)) →
      146 * ε * 𝒮 ≤ 1 / 2 → ∀ bm μm : ℝ, 0 < bm → bm ≤ blockPenaltyCoeff L k → 0 < μm →
      μm ≤ μ → ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ p₀ xr : ℝ, (#P : ℝ) ≤ p₀ → ε ≤ xr →
      2 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * xr ≤ 1 / 2 →
      ‖∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N'))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (φ x)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ (u l : ℂ) * Complex.exp (T * c l)) ((fun x ↦ Circle.toUnits (φ x)) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x)))) ^ i).trace / i‖ ≤
        16 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * p₀ * xr ∧
      Complex.exp
          (∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N'))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (φ x)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ (u l : ℂ) * Complex.exp (T * c l)) ((fun x ↦ Circle.toUnits (φ x)) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x)))) ^ i).trace / i) =
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ (u l : ℂ) * Complex.exp (T * c l))
          ((fun x ↦ Circle.toUnits (φ x)) * U T)).det /
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x))).det := by
  obtain ⟨ϑ, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_le hρ
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N' _ μ hμ0 hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM
    u φ g δ hδ hδℓ hu hφ c P ε θ h 𝔦 hε hθ hh hθh h𝔦 hcP hcε hhop U d hU hd hμ hz hψ hψ' hsmall
    bm μm hbm0 hbm hμm0 hμm T hT p₀ xr hP hεx hcond ↦ ?_⟩
  obtain ⟨hF, -, hS⟩ := H L hL hL1 k hk N' μ hμ0 hμ1 sc K' hNK hdvd hodd hN3 h4 hM u φ g δ hδ
    hδℓ hu hφ
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : (0 : ℝ) < blockPenaltyCoeff (L : ℝ) k := by
    have hbm' := sub_le_blockPenaltyCoeff hL1' hk
    have h1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1'
    linarith
  exact norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput (ZMod.torusCast (L ^ k * N'))
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
    isHermitian_chamberGamma hρ.le (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hη hb0 hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one) (by simp) hε hθ hh hθh
    h𝔦 hcP hcε hhop (fun x ↦ Circle.toUnits (φ x)) d hU hd hμ (N := (L ^ k) ^ 3)
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) rfl e) u (fun x ↦ by simp) hz hψ hψ'
    h𝒮 hF hS hsmall hbm0 hbm hμm0 hμm hT hP hεx hcond

end AbelianGauge
