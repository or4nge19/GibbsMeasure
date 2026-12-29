/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputWindowComplex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputNestedPhase
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge

/-!
# The terminal input at a point `A_r + 𝒞` of the domain `𝒲`

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413) on the domain
`𝒲 = {A_r + 𝒞 : A_r ∈ R̃_* real, 𝒞 ∈ 𝔛_*}` (l.17416–17422): at the lattice-unit field
`B + C`, `B = η_* A_r` real and `C = η_* 𝒞` complex, and the charge `q = e_*`, the links
`e^{iq(B + C)}` (`AffineSignedPerm.expLinkC`) and the averaging phases
`AffineSignedPerm.nestedPhase` of `B + C` (l.17329–17331), the phases read off the connection.
The real part `B` meets the print's closeness on the cube neighbourhoods (`q B` within `δ` of a
gradient, l.7213–7224), as in `exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le`;
the complex part is bounded in sup norm as a whole (`𝔛_*`: `‖𝒞‖_∞ < e_*^{-1+2ε}`, l.8728–8730).

WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ`, `c_ε` existential (not the calibrated `C^F`,
`𝒮 = C^F (24/γ^F)³`, l.17440); the entry `S_*` only; the complex part enters through the
smallness `|q| θ L^k ≤ c_ε` of its sup norm `θ` (at a point of `𝒲`, `|q| θ L^k = e_* ‖𝒞‖_∞ <
e_*^{2ε}`: the statement applies when `e_*^{2ε} ≤ c_ε`); the Neumann route from the `U(1)` walk
bound, not the print's walk expansion at the complex connection.

* `exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_add_le`: the statement.

## References

* QED3.tex 31a47c5: l.7213–7224, l.8728–8730, l.17329–17342, l.17409–17422, l.17440.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **eq:interacting-terminal-input at a connection `B + C` with a real part of the walk window
and a small complex part, the averaging phases read off the connection** (QED3.tex 31a47c5
l.17409–17413 on the domain `𝒲` of l.17416–17422, `B = η_* A_r`, `C = η_* 𝒞`, `q = e_*`, the
phases l.17329–17331). WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ`, `c_ε` existential (not
the calibrated `C^F`, `𝒮 = C^F (24/γ^F)³`, l.17440); the entry `S_*` only; the carrier's window for
l.17306–17307; the real part's closeness on the cube neighbourhoods; the complex part through
`|q| θ L^k ≤ c_ε`, `θ` its sup norm (the print's `𝔛_*` gives `|q| θ L^k < e_*^{2ε}`, l.8729); the
Neumann route from the `U(1)` walk bound. At the source's chamber data with `ρ > 0`, for odd
`L > 1`, `k ≥ 1`, every `N'`, mass `0 ≤ μ ≤ 1`, window `sc K' = L^k N'` with `sc ≥ M₀ L^k`, charge
`q`, real field `B` with `q B` within `δ ≤ c_δ L^{-k}` of the gradient of a real `f_j` on the cube
neighbourhood of every cube `j`, and complex field `C` with `‖C‖_∞ ≤ θ`, `|q| θ L^k ≤ c_ε`: the
physical blocked operator `F_k(e^{iq(B + C)}, e^{iqτ_k(B + C)})` is invertible,
`‖F_k⁻¹‖_{e^{(ϑ/2) d₁}} ≤ 𝒮` and `‖F_k⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one. At `C = 0`,
`θ = 0` it is `exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le`'s conclusion
with a constant at most twice its constant. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_add_le {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧ ∃ cε : ℝ, 0 < cε ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (B : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ)
        (f : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N')) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * B (linkEquiv (x, ν)) - (f j (x + Pi.single ν 1) - f j x)| ≤ δ) →
      ∀ (C : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) (θ : ℝ),
      (∀ l, ‖C l‖ ≤ θ) → |q| * θ * ((L ^ k : ℕ) : ℝ) ≤ cε →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (expLinkC q (fun l ↦ (B l : ℂ) + C l))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ) + C l))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (expLinkC q (fun l ↦ (B l : ℂ) + C l))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ) + C l)))⁻¹ :
              ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (expLinkC q (fun l ↦ (B l : ℂ) + C l))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ) + C l)))⁻¹ :
              ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, cε, hcε, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_complex_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ / 3, by positivity, min (cε / 12) (1 / 12), by positivity,
    fun L _ hL hL1 k hk N' _ μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q B f δ hδ hδℓ hB C θ hC
      hqθ ↦ ?_⟩
  -- the real part, as in the real statement
  have hz : expLinkC q (fun l ↦ (B l : ℂ)) = fun l ↦ ((Circle.exp (q * B l) : Circle) : ℂ) := by
    funext l
    rw [Circle.coe_exp]
    simp only [expLinkC]
    congr 1
    push_cast
    ring
  have hreal : ∀ x : Fin 3 → ZMod (L ^ k * N'), ∃ r : ℝ,
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift (fun l ↦ (B l : ℂ)) (x, 1) =
        (r : ℂ) := fun x ↦ ⟨_, nestedPhaseMap_ofReal _ _ _ _ _ _⟩
  choose r hr using hreal
  have hψ : ∀ x, nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ)) x =
      Circle.toUnits (Circle.exp (q * r x)) := fun x ↦ Units.ext (by
    rw [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, nestedPhase, coe_expPhaseC, hr x]
    congr 1
    push_cast
    ring)
  have hδ3 : 0 ≤ 3 * δ := by linarith
  have hδℓ3 : 3 * δ * ((L ^ k : ℕ) : ℝ) ≤ cδ := by linarith
  -- the complex part
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hC (linkEquiv (0, 0)))
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (NeZero.pos L)
  have hqθ0 : 0 ≤ |q| * θ := mul_nonneg (abs_nonneg q) hθ0
  have hmin : |q| * θ * ((L ^ k : ℕ) : ℝ) ≤ 1 / 12 := hqθ.trans (min_le_right _ _)
  have hmin' : |q| * θ * ((L ^ k : ℕ) : ℝ) ≤ cε / 12 := hqθ.trans (min_le_left _ _)
  have hqθ1 : |q| * θ ≤ |q| * θ * ((L ^ k : ℕ) : ℝ) := le_mul_of_one_le_right hqθ0 hLk1
  have hqθ' : |q| * θ ≤ 1 / 2 := by linarith
  have hε : 0 ≤ 12 * |q| * θ := by nlinarith
  have hεℓ : 12 * |q| * θ * ((L ^ k : ℕ) : ℝ) ≤ cε := by nlinarith
  have hzC : ∀ l, ‖expLinkC q (fun l ↦ (B l : ℂ) + C l) l -
        ((Circle.exp (q * B l) : Circle) : ℂ)‖ ≤ 12 * |q| * θ ∧
      ‖(expLinkC q (fun l ↦ (B l : ℂ) + C l) l)⁻¹ -
        ((Circle.exp (q * B l) : Circle) : ℂ)⁻¹‖ ≤ 12 * |q| * θ := fun l ↦ by
    have h := norm_expLinkC_sub_circleExp_le q (A := fun l ↦ (B l : ℂ) + C l) (A₀ := B)
      (θ₁ := θ) (l := l) (by simpa using hC l) hqθ'
    have h2 : 2 * |q| * θ ≤ 12 * |q| * θ := by nlinarith
    exact ⟨h.1.trans h2, h.2.trans h2⟩
  have hre : ∀ v, (nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
      (fun l ↦ (B l : ℂ)) v).im = 0 := fun v ↦ by
    rw [nestedPhaseMap_ofReal]
    exact Complex.ofReal_im _
  have hτD : ∀ v, ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun l ↦ (B l : ℂ) + C l) v -
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift (fun l ↦ (B l : ℂ)) v‖ ≤
        3 * ((L ^ k : ℕ) : ℝ) * θ := fun v ↦ by
    rw [← Pi.sub_apply, ← map_sub]
    refine (norm_nestedPhaseMap_le_of_block hL _ v θ fun y μ _ ↦ ?_).trans (le_of_eq ?_)
    · simpa using hC (linkEquiv (y, μ))
    · push_cast
      ring
  have hqΛ : 2 * |q| * (3 * ((L ^ k : ℕ) : ℝ) * θ) ≤ 1 := by nlinarith
  have hratio : ∀ x x', torusBlockIndex (L ^ k) N' x = torusBlockIndex (L ^ k) N' x' →
      ‖(nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ) + C l) x : ℂ)⁻¹ *
          nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ) + C l) x' -
        ((Circle.exp (q * r x) : Circle) : ℂ)⁻¹ * (Circle.exp (q * r x') : Circle)‖ ≤
        ((L ^ k : ℕ) : ℝ) * (12 * |q| * θ) := fun x x' _ ↦ by
    have h1 := norm_expPhaseC_ratio_sub_le q
      (nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift)
      (A := fun l ↦ (B l : ℂ) + C l) (A₀ := B) hre hτD hqΛ (x, 1) (x', 1)
    simp only [hr x, hr x', Complex.ofReal_re, Units.val_inv_eq_inv_val,
      AffineSignedPerm.coe_toUnits] at h1
    exact h1.trans (le_of_eq (by ring))
  refine H L hL hL1 k hk N' μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM (fun l ↦ Circle.exp (q * B l))
    (fun x ↦ Circle.exp (q * r x)) (fun j y ↦ Circle.exp (f j y)) (3 * δ) hδ3 hδℓ3
    (fun j x ν hx ↦ ?_)
    (fun j ↦ ⟨fun y ↦ (Circle.exp (f j (torusBlockCenter (L ^ k) N' y)))⁻¹, fun x hx ↦ ?_⟩)
    (expLinkC q (fun l ↦ (B l : ℂ) + C l))
    (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ) + C l)) (12 * |q| * θ) hε hεℓ
    hzC hratio
  · have h1 := norm_expLinkC_sub_gaugeLinkField_le (ZMod.torusCast (L ^ k * N')) q B (f j) x ν
    rw [ZMod.torusCast_single, hz] at h1
    exact h1.trans ((hB j x ν hx).trans (by linarith))
  · have h1 := norm_nestedPhase_sub_gauge_le hL hdvd q B (f j) _ (hB j) hx
    rw [hψ x, Circle.toUnits_apply, Units.val_mk0] at h1
    refine h1.trans_eq ?_
    push_cast
    ring

end AbelianGauge
