/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputWindowDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConnectionHolomorphic

/-!
# The terminal input on the domain `𝒲` with the real part in the gauge domain `R̃_*`

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413) on
`𝒲 = {A_r + 𝒞 : A_r ∈ R̃_* real, 𝒞 ∈ 𝔛_*}` (l.17416–17422). The gauge domain `R̃_k`
(l.6212–6221) is the carrier's split domain `LatticeGauge.Abelian.IsSplitGaugeRegular`: on every
enlarged cube `□†` the real part is a gradient up to `u₁ / n`, and the global part is at most
`t₁ / n`. Its reference (`IsSplitGaugeRegular.exists_cellReference`) gives one potential per cube
of the walk window, valid on the three cubes around it, as the print restricts the representative
of `□†` to a smaller enlargement (l.8746–8758, l.7213–7218). This is the closeness to a gradient
that the window asks (`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le`); with
the complex part bounded in sup norm the terminal input follows on `𝒲`
(`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_add_le`).

WEAKER than the print, first: the constants `ϑ`, `𝒮`, `M₀`, `c_δ`, `c_ε` are existential (not the
calibrated `C^F`, `𝒮 = C^F (24/γ^F)³`, l.17440); the entry `S_*` only; the carrier's window for
l.17306–17307; only the supremum clauses of `R̃_*` and of `𝔛_*` are read, with the smallness
`|q| u₁ ≤ c_δ`, `|q| (t₁ + t_C) ≤ c_ε` of the charge against carrier constants (the print's
`6 L ē₀^ε ≤ 1`, `4 C_V a' ē₀^ε ≤ 1`, l.7255–7257, at other constants); the Neumann route from the
`U(1)` walk bound, not the print's walk expansion at the complex connection.

* `LatticeGauge.Abelian.IsSplitGaugeRegular.exists_abs_mul_sub_gradient_le_of_real`: a real field
  of the gauge domain meets the window's closeness to a gradient, `δ = |q| (t₁ + u₁) / n`.
* `AbelianGauge.exists_blockMajorantNorm_inv_blockedOperatorC_window_splitGauge_add_le`: the entry
  `S_*` at `A + 𝒞`, `A` in the gauge domain, `𝒞` small in sup norm.

## References

* QED3.tex 31a47c5: l.6211–6221, l.7213–7224, l.7255–7257, l.8721–8758, l.17409–17422, l.17440.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **A real field of the gauge domain `R̃_k` is close to a gradient on the cube neighbourhoods of
the walk window** (QED3.tex 31a47c5 l.6212–6221: on each `□†` the real part is gauge equivalent
to a field below the thresholds; l.8746–8758: the representative restricted to a smaller
enlargement; l.7213–7218). Only the supremum clauses of the domain are read. On the torus of side
`n N = s_c K`, for a real cell field `B` whose link reading lies in the split gauge domain
(`B = B₀ + B₁`, `n |B₁| ≤ t₁` on the torus, `B₀` real with `n |B₀ - dν| ≤ u₁` on every enlarged
cube), the cubes enlarged by `R ≥ (3 s_c / 2 + n + 1) / n` blocks, and every charge `q`: there are
real `f_j` with `|q B - (f_j(x + e_μ) - f_j(x))| ≤ |q| (t₁ + u₁) / n` on the links based in the
three cubes around every window cube `j`, the closeness asked by
`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le` at `δ = |q| (t₁ + u₁) / n`.
The potentials are those of `IsSplitGaugeRegular.exists_cellReference`. -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.exists_abs_mul_sub_gradient_le_of_real
    {n N M d sc K : ℕ} [NeZero n] [NeZero N] {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : CubicalCell (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1)) 1 → ℝ}
    (hB : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃
      fun l ↦ (B (LatticeLink.equivCubicalCell l) : ℂ))
    (hM : 0 < M) (hNK : sc * K = n * N) (hR : (3 * sc / 2 + n + 1) / n ≤ R) (q : ℝ) :
    ∃ f : (Fin (d + 1) → ZMod K) → (Fin (d + 1) → ZMod (n * N)) → ℝ,
      ∀ j x μ, x ∈ cubeSites sc K (cubeNeighbours j) →
        |q * B (linkEquiv (x, μ)) - (f j (x + Pi.single μ 1) - f j x)| ≤
          |q| * ((t₁ + u₁) / n) := by
  obtain ⟨A₀, ν, hν, hnear, -⟩ := hB.exists_cellReference (ℓ := 0) hM hNK
    (by rw [add_zero]; exact hR) (ZMod.torusCast (n * N)) (fun μ ↦ ZMod.torusCast_single _ μ)
  refine ⟨fun j y ↦ q * ν j y, fun j x μ hx ↦ ?_⟩
  have h1 := hν j x μ ⟨x, (torusDist_self x).le, hx⟩
  rw [ZMod.torusCast_single] at h1
  have h2 := hnear (C := 0) (Z := 0) (tC := 0) (tZ := 0) (fun _ ↦ by simp) (fun _ ↦ by simp)
    0 0 (by simp) (linkEquiv (x, μ))
  simp only [add_zero, zero_smul, Pi.add_apply, Pi.zero_apply, mul_zero, Equiv.apply_symm_apply,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  calc |q * B (linkEquiv (x, μ)) - (q * ν j (x + Pi.single μ 1) - q * ν j x)|
      = |q| * |(B (linkEquiv (x, μ)) - A₀ (linkEquiv (x, μ))) +
          (A₀ (linkEquiv (x, μ)) - (ν j (x + Pi.single μ 1) - ν j x))| := by
        rw [← abs_mul]
        congr 1
        ring
    _ ≤ |q| * (t₁ / n + u₁ / n) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h2 h1)) (abs_nonneg q)
    _ = |q| * ((t₁ + u₁) / n) := by ring

/-- **The entry `S_*` of eq:interacting-terminal-input on the domain `𝒲`, with the real part in
the gauge domain** (QED3.tex 31a47c5 l.17409–17413 on `𝒲 = {A_r + 𝒞}`, l.17416–17422; `R̃_k`
l.6212–6221; the restriction to the cube neighbourhoods l.8746–8758, l.7213–7218). WEAKER than the
print, first: `ϑ`, `𝒮`, `M₀`, `c_δ`, `c_ε` existential (not the calibrated `C^F`,
`𝒮 = C^F (24/γ^F)³`, l.17440); the entry `S_*` only; the carrier's window for l.17306–17307
(chamber data, odd `L > 1`, `k ≥ 1`, the window `s_c K' = L^k N'`); only the supremum clauses of
`R̃_*` and of `𝔛_*` are read; the charge is small against carrier constants, `|q| u₁ ≤ c_δ` and
`|q| (t₁ + t_C) ≤ c_ε` (at the print's thresholds `t_{1,*} = e_*^{-3/4+ε}`, l.6211, and
`‖𝒞‖_∞ < e_*^{-1+2ε}`, l.8729, with `q = e_*` these ask `e_*^{1/4+ε}` and `e_*^{1/4+ε} + e_*^{2ε}`
below carrier constants, as the print's `6 L ē₀^ε ≤ 1`, `4 C_V a' ē₀^ε ≤ 1` do, l.7255–7257); the
Neumann route from the `U(1)` walk bound. The field `A` of the gauge domain may be complex (its
global part is); at a point of `𝒲` it is the real `A_r`. At the source's chamber data with
`ρ > 0`, for odd `L > 1`, `k ≥ 1`, every `N'`, mass `0 ≤ μ ≤ 1`, window `s_c K' = L^k N'` with
`s_c ≥ M₀ L^k`, cubes `M > 0` enlarged by `R ≥ (3 s_c / 2 + L^k + 1) / L^k` blocks, `A` in the
split gauge domain at scale `L^k` with bounds `t₁` (global) and `u₁` (local), `𝒞` with
`L^k ‖𝒞‖_∞ ≤ t_C` and a charge `q` as above: the physical blocked operator
`F_k(e^{iq(A + 𝒞)}, e^{iqτ_k(A + 𝒞)})` (links and averaging phases read off the connection) is
invertible, `‖F_k⁻¹‖_{e^{(ϑ/2) d₁}} ≤ 𝒮` and `‖F_k⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one.
PROOF: the real reference `A₀` of `IsSplitGaugeRegular.exists_cellReference` is the real part
(close to a gradient on the cube neighbourhoods, `δ = |q| u₁ / L^k`), `A + 𝒞 - A₀` the complex
part (`θ = (t₁ + t_C) / L^k`), and
`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_add_le`. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_window_splitGauge_add_le {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧ ∃ cε : ℝ, 0 < cε ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ M : ℕ, 0 < M → ∀ {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ},
      (3 * sc / 2 + ((L ^ k : ℕ) : ℝ) + 1) / ((L ^ k : ℕ) : ℝ) ≤ R →
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      IsSplitGaugeRegular (L ^ k) N' M R θ t₁ t₂ t₃ u₁ u₂ u₃ A →
      ∀ (𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (tC : ℝ),
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖𝒞 l‖ ≤ tC) →
      ∀ q : ℝ, |q| * u₁ ≤ cδ → |q| * (t₁ + tC) ≤ cε →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (expLinkC q (fun c ↦ (A + 𝒞) (LatticeLink.equivCubicalCell.symm c)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q
            (fun c ↦ (A + 𝒞) (LatticeLink.equivCubicalCell.symm c)))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (expLinkC q (fun c ↦ (A + 𝒞) (LatticeLink.equivCubicalCell.symm c)))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q
              (fun c ↦ (A + 𝒞) (LatticeLink.equivCubicalCell.symm c))))⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (expLinkC q (fun c ↦ (A + 𝒞) (LatticeLink.equivCubicalCell.symm c)))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q
              (fun c ↦ (A + 𝒞) (LatticeLink.equivCubicalCell.symm c))))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, cε, hcε, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_add_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, cε, hcε, ?_⟩
  intro L _ hL hL1 k hk N' _ μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM M hM0 R θ t₁ t₂ t₃ u₁ u₂
    u₃ hR A hA 𝒞 tC h𝒞 q hqδ hqε
  obtain ⟨A₀, ν, hν, hnear, -⟩ := hA.exists_cellReference (ℓ := 0) hM0 hNK
    (by rw [add_zero]; exact hR) (ZMod.torusCast (L ^ k * N'))
    (fun μ ↦ ZMod.torusCast_single _ μ)
  have hn : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hgrad : ∀ j x ν', x ∈ cubeSites sc K' (cubeNeighbours j) →
      |q * A₀ (linkEquiv (x, ν')) - (q * ν j (x + Pi.single ν' 1) - q * ν j x)| ≤
        |q| * (max u₁ 0 / ((L ^ k : ℕ) : ℝ)) := fun j x ν' hx ↦ by
    have h1 := hν j x ν' ⟨x, (torusDist_self x).le, hx⟩
    rw [ZMod.torusCast_single] at h1
    calc |q * A₀ (linkEquiv (x, ν')) - (q * ν j (x + Pi.single ν' 1) - q * ν j x)|
        = |q| * |A₀ (linkEquiv (x, ν')) - (ν j (x + Pi.single ν' 1) - ν j x)| := by
          rw [← abs_mul]
          congr 1
          ring
      _ ≤ |q| * (max u₁ 0 / ((L ^ k : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left
          (h1.trans (div_le_div_of_nonneg_right (le_max_left u₁ 0) hn.le)) (abs_nonneg q)
  have hC : ∀ c, ‖(A + 𝒞) (LatticeLink.equivCubicalCell.symm c) - (A₀ c : ℂ)‖ ≤
      (t₁ + tC) / ((L ^ k : ℕ) : ℝ) := fun c ↦ by
    have h2 := hnear (C := 𝒞) (Z := 0) (tC := tC) (tZ := 0) h𝒞 (fun _ ↦ by simp) 0 0
      (by simp) c
    simpa only [zero_smul, add_zero, mul_zero] using h2
  have hδℓ : |q| * (max u₁ 0 / ((L ^ k : ℕ) : ℝ)) * ((L ^ k : ℕ) : ℝ) ≤ cδ := by
    rw [mul_assoc, div_mul_cancel₀ _ hn.ne']
    rcases le_total u₁ 0 with h | h
    · rw [max_eq_right h, mul_zero]
      exact hcδ.le
    · rw [max_eq_left h]
      exact hqδ
  have hθℓ : |q| * ((t₁ + tC) / ((L ^ k : ℕ) : ℝ)) * ((L ^ k : ℕ) : ℝ) ≤ cε := by
    rw [mul_assoc, div_mul_cancel₀ _ hn.ne']
    exact hqε
  have key := H L hL hL1 k hk N' μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q A₀
    (fun j y ↦ q * ν j y) (|q| * (max u₁ 0 / ((L ^ k : ℕ) : ℝ)))
    (mul_nonneg (abs_nonneg q) (div_nonneg (le_max_right u₁ 0) hn.le)) hδℓ hgrad
    (fun c ↦ (A + 𝒞) (LatticeLink.equivCubicalCell.symm c) - (A₀ c : ℂ))
    ((t₁ + tC) / ((L ^ k : ℕ) : ℝ)) hC hθℓ
  have e : ∀ c, (A₀ c : ℂ) + ((A + 𝒞) (LatticeLink.equivCubicalCell.symm c) - (A₀ c : ℂ)) =
      (A + 𝒞) (LatticeLink.equivCubicalCell.symm c) := fun c ↦ by ring
  simp only [e] at key
  exact key

end AbelianGauge
