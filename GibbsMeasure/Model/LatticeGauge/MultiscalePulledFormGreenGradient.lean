/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenWeighted
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradientSecondJet

/-!
# The covariant differences of the constrained Green operator of the pulled form

T. Bałaban, CMP 99 (1985), 389, Theorem 3.13 (stated after (3.153)): the bounds (3.42), (3.47)
hold for the operator `𝔊` of (3.148). This file gives the covariant-difference entry for
`𝔊 = (1 - H_π Qb) G - P Pᴴ` of the pulled form (3.126) at `Δ_π^{(2)} = 0`, on a source of one cell.
On such a source the correction `(A - G̃ 𝒲) u` has a source `s₀ = Aᴴ f - 𝒲ᴴ G̃ f` whose covariant
differences are not bounded uniformly in the depth, but whose transported Hölder norm is; the
Schauder step at a Hölder source then bounds the covariant differences of `A u`.

* `norm_grad_euclideanField_mulVec_le_add_of_greenCorrection`: the gradient form of
  `norm_euclideanField_mulVec_le_add_of_greenCorrection`.
* `exists_norm_grad_wardCorrection_hessianCurlDefect_le_of_holder`: the covariant differences of
  the correction on the solutions of `u = s + Θ u` from the transported Hölder norm of `s`.
* `exists_norm_pathHolonomy_wardSource_hessianCurlDefect_le`: that norm of `s₀`.
* `exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le`: on a source of one cell,
  `‖D_{μ'} (𝔊 f)(·, ν)(x)‖ ≤ (C₀ + C₁ ε_J) m_f ℓ(x) e^{-(μ/256) D(x, c₀)}`.

Readings as in `exists_norm_pullbackGauge_constrainedGreen_mulVec_le`: all links of the torus in
the place of a domain with Dirichlet conditions (p. 417), the plaquette bound in the place of
(3.35) with the bound `ε_J ℓ⁻³` of the current, the averages of (3.15) a READING of `Q_j(U)`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40)–(3.47), (3.116)–(3.153), Theorem 3.13.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Layer

omit [DecidableEq κ] in
/-- The transported difference of `f - g` is at most those of `f` and of `g`. -/
theorem norm_map_euclideanField_sub_sub_le {Y : Type*} (f g : Y × κ → ℂ)
    (T : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (z₁ z₂ : Y) :
    ‖T (euclideanField (f - g) z₁) - euclideanField (f - g) z₂‖ ≤
      ‖T (euclideanField f z₁) - euclideanField f z₂‖ +
        ‖T (euclideanField g z₁) - euclideanField g z₂‖ := by
  have e : ∀ a₁ b₁ c₁ d₁ : EuclideanSpace ℂ κ,
      (a₁ - b₁) - (c₁ - d₁) = (a₁ - c₁) - (b₁ - d₁) := fun _ _ _ _ ↦ by abel
  rw [euclideanField_sub, euclideanField_sub, map_sub, e]
  exact norm_sub_le _ _

/-- **A weight `ℓ` traded for `ℓ⁻¹` at the cost of a rate**: for `ℓ > 0`, `X, r, D ≥ 0`,
`ℓ² ≤ M e^{θ D}` and `λ' + θ ≤ λ`, `X ℓ r e^{-λ D} ≤ X M ℓ⁻¹ r e^{-λ' D}`. -/
theorem mul_mul_mul_exp_le_mul_zpow_neg_one {X ℓ M r θ D lam lam' : ℝ} (hX : 0 ≤ X)
    (hℓ : 0 < ℓ) (hr : 0 ≤ r) (hD : 0 ≤ D) (hM : ℓ ^ 2 ≤ M * Real.exp (θ * D))
    (hlam : lam' + θ ≤ lam) :
    X * ℓ * r * Real.exp (-(lam * D)) ≤ X * M * ℓ ^ (-1 : ℤ) * r * Real.exp (-(lam' * D)) := by
  have hi : 0 < ℓ ^ (-1 : ℤ) := zpow_pos hℓ _
  have hM0 : 0 ≤ M :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact (sq_nonneg ℓ).trans hM)
      (Real.exp_pos (θ * D))
  have e1 : ℓ ^ 2 * ℓ ^ (-1 : ℤ) = ℓ := by
    rw [_root_.zpow_neg_one, sq, mul_assoc, mul_inv_cancel₀ hℓ.ne', mul_one]
  have h2 : Real.exp (θ * D) * Real.exp (-(lam * D)) ≤ Real.exp (-(lam' * D)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hlam) hD])
  calc X * ℓ * r * Real.exp (-(lam * D))
      = X * r * ℓ ^ (-1 : ℤ) * ℓ ^ 2 * Real.exp (-(lam * D)) := by
        rw [mul_assoc (X * r) (ℓ ^ (-1 : ℤ)) (ℓ ^ 2), mul_comm (ℓ ^ (-1 : ℤ)) (ℓ ^ 2), e1]
        ring
    _ ≤ X * r * ℓ ^ (-1 : ℤ) * (M * Real.exp (θ * D)) * Real.exp (-(lam * D)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM
          (mul_nonneg (mul_nonneg hX hr) hi.le)) (Real.exp_pos _).le
    _ = X * M * ℓ ^ (-1 : ℤ) * r * (Real.exp (θ * D) * Real.exp (-(lam * D))) := by ring
    _ ≤ X * M * ℓ ^ (-1 : ℤ) * r * Real.exp (-(lam' * D)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (mul_nonneg hX hM0) hi.le) hr)

/-- `mul_mul_mul_exp_le_mul_zpow_neg_one` without the factor `r`. -/
theorem mul_mul_exp_le_mul_zpow_neg_one {X ℓ M θ D lam lam' : ℝ} (hX : 0 ≤ X) (hℓ : 0 < ℓ)
    (hD : 0 ≤ D) (hM : ℓ ^ 2 ≤ M * Real.exp (θ * D)) (hlam : lam' + θ ≤ lam) :
    X * ℓ * Real.exp (-(lam * D)) ≤ X * M * ℓ ^ (-1 : ℤ) * Real.exp (-(lam' * D)) := by
  simpa only [mul_one] using mul_mul_mul_exp_le_mul_zpow_neg_one hX hℓ zero_le_one hD hM hlam

/-- **A weight `ℓ⁻¹` traded back for `ℓ` at the cost of a rate**: for `ℓ > 0`, `Y, M', D ≥ 0`,
`M ≤ M' ℓ² e^{θ D}` and `λ' + θ ≤ λ`, `Y M ℓ⁻¹ e^{-λ D} ≤ Y M' ℓ e^{-λ' D}`. -/
theorem mul_mul_zpow_neg_one_mul_exp_le {Y ℓ M M' θ D lam lam' : ℝ} (hY : 0 ≤ Y) (hM' : 0 ≤ M')
    (hℓ : 0 < ℓ) (hD : 0 ≤ D) (hM : M ≤ M' * ℓ ^ 2 * Real.exp (θ * D))
    (hlam : lam' + θ ≤ lam) :
    Y * M * ℓ ^ (-1 : ℤ) * Real.exp (-(lam * D)) ≤ Y * M' * ℓ * Real.exp (-(lam' * D)) := by
  have hi : 0 < ℓ ^ (-1 : ℤ) := zpow_pos hℓ _
  have e1 : ℓ ^ 2 * ℓ ^ (-1 : ℤ) = ℓ := by
    rw [_root_.zpow_neg_one, sq, mul_assoc, mul_inv_cancel₀ hℓ.ne', mul_one]
  have h2 : Real.exp (θ * D) * Real.exp (-(lam * D)) ≤ Real.exp (-(lam' * D)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hlam) hD])
  calc Y * M * ℓ ^ (-1 : ℤ) * Real.exp (-(lam * D))
      ≤ Y * (M' * ℓ ^ 2 * Real.exp (θ * D)) * ℓ ^ (-1 : ℤ) * Real.exp (-(lam * D)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM hY) hi.le) (Real.exp_pos _).le
    _ = Y * M' * (ℓ ^ 2 * ℓ ^ (-1 : ℤ)) * (Real.exp (θ * D) * Real.exp (-(lam * D))) := by ring
    _ ≤ Y * M' * (ℓ ^ 2 * ℓ ^ (-1 : ℤ)) * Real.exp (-(lam' * D)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hY hM') (by rw [e1]; exact hℓ.le))
    _ = Y * M' * ℓ * Real.exp (-(lam' * D)) := by rw [e1]

/-- **The constant of the covariant differences of the correction, traded back to `ℓ`**: the two
bounds `C₃ (X₁ M + X₂ M) ℓ⁻¹ e^{-λ D}` and `C₄ ε_J X₁ M ℓ⁻¹ e^{-λ D}` add up to at most
`(C₃ (X₁ + X₂) + C₄ ε_J X₁) M' ℓ e^{-λ' D}` when `M ≤ M' ℓ² e^{θ D}` and `λ' + θ ≤ λ`. -/
theorem mul_add_mul_zpow_neg_one_mul_exp_le {C₃ C₄ εJ X₁ X₂ M M' ℓ θ D lam lam' : ℝ}
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hεJ : 0 ≤ εJ) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hM' : 0 ≤ M')
    (hℓ : 0 < ℓ) (hD : 0 ≤ D) (hM : M ≤ M' * ℓ ^ 2 * Real.exp (θ * D))
    (hlam : lam' + θ ≤ lam) :
    C₃ * (X₁ * M + X₂ * M) * ℓ ^ (-1 : ℤ) * Real.exp (-(lam * D)) +
        C₄ * εJ * (X₁ * M) * ℓ ^ (-1 : ℤ) * Real.exp (-(lam * D)) ≤
      (C₃ * (X₁ + X₂) + C₄ * εJ * X₁) * M' * ℓ * Real.exp (-(lam' * D)) := by
  have hY : 0 ≤ C₃ * (X₁ + X₂) + C₄ * εJ * X₁ := by positivity
  refine le_of_eq_of_le ?_ (mul_mul_zpow_neg_one_mul_exp_le hY hM' hℓ hD hM hlam)
  ring

/-- **The constant of the covariant differences of the constrained Green operator on a source of
one cell** (real arithmetic): for nonnegative data with `ε_J ≤ ε_J*`,
`C E m ℓ e + (C₃ ((C₁ + C₂ ε_J) m + (C_H + C_H′ ε_J) m) + C₄ ε_J ((C₁ + C₂ ε_J) m)) P ℓ e ≤
(C E + P C₃ (C₁ + C_H) + P (C₃ (C₂ + C_H′) + C₄ C₁ + C₄ C₂ ε_J*) ε_J) m ℓ e`. -/
theorem add_mul_le_add_mul_mul_of_le {C E m C₁ C₂ CH CH' C₃ C₄ P εJ εJs ℓ e : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hP : 0 ≤ P) (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs) (hm : 0 ≤ m)
    (hℓ : 0 ≤ ℓ) (he : 0 ≤ e) :
    C * E * m * ℓ * e + (C₃ * ((C₁ + C₂ * εJ) * m + (CH + CH' * εJ) * m) +
        C₄ * εJ * ((C₁ + C₂ * εJ) * m)) * P * ℓ * e ≤
      (C * E + P * C₃ * (C₁ + CH) +
        P * (C₃ * (C₂ + CH') + C₄ * C₁ + C₄ * C₂ * εJs) * εJ) * m * ℓ * e := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP hC₄) hC₂)
    hεJ) (sub_nonneg.2 hεJs)) hm) (mul_nonneg hℓ he)
  nlinarith [h]

/-- `ℓ(y)² ≤ L² ℓ(c)² e^{2 θ D(c, y)}`, `θ = log L / (ϱ - 1)`, on a multiscale geometry separated
at `ϱ > 1` (`layerScale_zpow_le_mul_exp_layerDist` at `p = 2`). -/
theorem layerScale_sq_le_mul_exp_layerDist {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (c y : ι → ZMod n) :
    layerScale L k Ω y ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω c ^ 2 *
      Real.exp (2 * (Real.log L / (ϱ - 1)) * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω c y) := by
  have h := layerScale_zpow_le_mul_exp_layerDist hgeom hϱ hsep 2 c y
  have e2 : ((2 : ℤ).natAbs : ℝ) = 2 := by norm_num
  rw [e2, show (2 : ℤ).natAbs = 2 from rfl, zpow_two, zpow_two] at h
  simpa only [sq] using h

/-- **A bound at `ℓ^{0+1}` with the decay read at the corner `r(x)` of the cell of `x`, read at
the site**: `‖v‖ ≤ C e^{λ d} m ℓ(x) e^{-λ D(x, c₀)}` for `0 ≤ λ ≤ λ'`. -/
theorem norm_le_mul_exp_mul_of_layerCorner {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {lam lam' C m : ℝ} (hlam : 0 ≤ lam) (hll : lam ≤ lam') (hC : 0 ≤ C) (hm : 0 ≤ m)
    (c₀ x : ι → ZMod n) {v : E}
    (h : ‖v‖ ≤ C * (L : ℝ) ^ (0 : ℤ).natAbs * m * layerScale L k Ω x ^ ((0 : ℤ) + 1) *
      Real.exp (-(lam' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c₀))) :
    ‖v‖ ≤ C * Real.exp (lam * Fintype.card ι) * m * layerScale L k Ω x *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) := by
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have he := exp_neg_mul_layerDist_layerCorner_le hgeom hlam hll x c₀
  have e1 : C * (L : ℝ) ^ (0 : ℤ).natAbs * m * layerScale L k Ω x ^ ((0 : ℤ) + 1) =
      C * m * layerScale L k Ω x := by
    rw [Int.natAbs_zero, pow_zero, zero_add, zpow_one, mul_one]
  rw [e1] at h
  refine h.trans ((mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg hC hm) hx.le)).trans_eq ?_)
  ring

end Layer


section Ward

variable {n : ℕ} [NeZero n]

/-- **The covariant differences of the constrained Green operator of the pulled form on a datum,
from those of `G̃` and of the Ward correction** (the gradient form of
`norm_euclideanField_mulVec_le_add_of_greenCorrection`, with its objects and hypotheses): for a
matrix `Dg` on the site fields, if `Dg` of the `ν`-component of `G̃ f` is at most `B₀(x)` at
`(x, μ')` and, at every solution `u` of `u = s₀ + Θ u`, those of `A u` and `G̃ 𝒲 u` add up to at
most `B₁(x)`, then `Dg` of the `ν`-component of `G_p f` is at most `B₀(x) + B₁(x)`. -/
theorem norm_grad_euclideanField_mulVec_le_add_of_greenCorrection {C : Type*} [Fintype C]
    [DecidableEq C]
    (Rl Gon N₁ : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs T Gp : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Qb : Matrix C (((ι → ZMod n) × ι) × κ) ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (Dg : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (hR : Rlᴴ = Rl) (hRR : Rl * Rl = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (hGt : Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
        (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)
    (hN : (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
      (Hs * P))) * N₁ = Rl)
    (hGp : Gp = (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ -
      (P - (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ * (Hs * P)) * N₁ *
        (Pᴴ - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)))
    (f : ((ι → ZMod n) × ι) × κ → ℂ) (B₀ B₁ : (ι → ZMod n) → ℝ)
    (hK₀ : ∀ x ν μ', ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
        ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤ B₀ x)
    (hW : ∀ u : (ι → ZMod n) × κ → ℂ,
      u = ((fun w : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ (Dᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
          fun w : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun l' ↦
              (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
                ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) +
        (fun w : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
            fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
            fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      ∀ x ν μ', ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ +
        ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
            (x, μ')‖ ≤
        B₁ x)
    (x : ι → ZMod n) (ν μ' : ι) :
    ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦ (Gp *ᵥ f) ((s.1, ν), s.2)) (x, μ')‖ ≤
      B₀ x + B₁ x := by
  obtain ⟨u, hu, hc⟩ := exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection Rl Gon N₁ G'
    Hs T D Ds P Qb Gt hR hRR hG hH hDs hGon hP hGt hN f
  have hK : (fun l' : ((ι → ZMod n) × ι) × κ ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1) ⟨l', Or.inl (mem_univ _)⟩) =
      ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *ᵥ f := by
    rw [← hGt]
    exact (submatrix_mulVec_equiv Gt f
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm).symm
  have hsplit : Gp *ᵥ f = (fun l' : ((ι → ZMod n) × ι) × κ ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1) ⟨l', Or.inl (mem_univ _)⟩) -
        ((D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) -
          fun l' : ((ι → ZMod n) × ι) × κ ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩) := by
    rw [hGp, sub_mulVec, hc, ← hK]
  have hcomp : (fun s : (ι → ZMod n) × κ ↦ (Gp *ᵥ f) ((s.1, ν), s.2)) =
      (fun s : (ι → ZMod n) × κ ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
        ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) -
        ((fun s : (ι → ZMod n) × κ ↦
          (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) -
          fun s : (ι → ZMod n) × κ ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) :=
    funext fun s ↦ congrFun hsplit ((s.1, ν), s.2)
  rw [hcomp, mulVec_sub, mulVec_sub, euclideanField_sub, euclideanField_sub]
  exact (norm_sub_le _ _).trans
    (add_le_add (hK₀ x ν μ') ((norm_sub_le _ _).trans (hW u hu x ν μ')))

end Ward

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- **The covariant differences of the correction `(A - G̃ 𝒲) u` on the solutions of
`u = s + Θ u` from the transported Hölder norm of the source**
(`exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le` at `Ξ = 0`, the multiplier `φ_m = 0`):
for `L ≥ 3`, `a > 0` and `0 < β < 1` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there
are `C₃, C₄ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the
geometry, the separation and the background, such that if `‖s(y)‖ ≤ A' ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}`
and the transported differences of `s` along the words `w` of length at most `ℓ(y)` are at most
`A₁ ℓ(y)⁻¹ (|w| / ℓ(y))^β e^{-(μ/256) D(y, c₀)}`, then
`‖D_{μ'} (A u)(·, ν)(x)‖ ≤ C₃ (A' + A₁) ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}` and
`‖D_{μ'} (G̃ 𝒲 u)(·, ν)(x)‖ ≤ C₄ ε_J A' ℓ(x)⁻¹ e^{-(μ/256) D(x, c₀)}`. -/
theorem exists_norm_grad_wardCorrection_hessianCurlDefect_le_of_holder [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₃ C₄ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W *
                            torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ A₁ : ℝ,
        (∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
          (w.length : ℝ) ≤ layerScale L k Ω y →
          ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
                (fun l ↦ 𝒜 (W l)) y w :
                unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
            euclideanField s y‖ ≤
          A₁ * layerScale L k Ω y ^ (-1 : ℤ) * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ fun s' ↦
              (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                      fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s'.1, ν₁), s'.2)) (x, μ')‖ ≤
            C₃ * (A' + A₁) * layerScale L k Ω x ^ (-1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν₁), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
            C₄ * εJ * A' * layerScale L k Ω x ^ (-1 : ℤ) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  refine (exists_norm_grad_wardCorrection_hessianCurlDefect_sub_le b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj hβ0 hβ1).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun C₅ h ↦ h.elim fun Bs h ↦
    h.elim fun εs h ↦ h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨C₃, C₄, εs, εJs, ϱs, νs, H.1, H.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε hεs hW εJ hεJ hεJs hJ Qb hQb c₀ u s A' hu hs A₁
      hH x ν₁ μ' ↦ ?_⟩
  have key := H.2.2.2.2.2.2 N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε hεs hW εJ hεJ hεJs hJ Qb hQb
    (fun _ _ ↦ 0) 0 le_rfl H.2.2.2.1.le (fun c i ↦ by simp) (fun c i ↦ by simp) 0
    (by ext p q; simp only [Matrix.zero_apply, Matrix.of_apply, zero_mul, Finset.sum_const_zero])
    c₀ u s A' (by simpa only [sub_zero] using hu) hs A₁ hH x ν₁ μ'
  simp only [sub_zero, mul_zero, add_zero] at key
  exact key

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder bound of the source `s₀ = Aᴴ f - 𝒲ᴴ G̃ f` for a source `f` of one
cell, at the weight `ℓ`** (the Hölder form of `exists_norm_wardSource_hessianCurlDefect_le`, under
its hypotheses): for `β₀ < 1` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are
`C₁, C₂ ≥ 0`, `ε_* > 0`, `ϱ_*` and `ν_*` with
`‖T_w s₀(x_w) - s₀(x)‖ ≤ (C₁ + C₂ ε_J) m_f ℓ(x) (|w| / ℓ(x))^β e^{-(μ/256) D(x, c₀)}` for every
word `w` from `x` of length at most `ℓ(x)` and every `0 ≤ β ≤ β₀`. Proof:
`IsUniformAveragingFrame.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le` at
`q = 0` for `Aᴴ f = R G′⁻¹ Dᴴ f`, and
`IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le` at `q = 2`
on the value of `G̃ f` (`exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow`), at the
contour frame. -/
theorem exists_norm_pathHolonomy_wardSource_hessianCurlDefect_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₁ C₂ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
      ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (mf : ℝ), 0 ≤ mf →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ mf) →
      ∀ s : (ι → ZMod (towerSize L N K)) × κ → ℂ, s = ((fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
          fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
                      fun l' ↦ (((1 - constrainedMinimizer
                        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                          (cellKernelMatrix L k Ω
                            (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
                        (Qb.submatrix id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                        Qb.submatrix id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                          (cellKernelMatrix L k Ω
                            (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
                        fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ f j.1)
                          ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          euclideanField s x‖ ≤
          (C₁ + C₂ * εJ) * mf * layerScale L k Ω x * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, _ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  refine (hΦ.exists_norm_pathHolonomy_landau_inv_conjTranspose_sub_zpow_le hγ hε₀ hC hCad hρ
    hL2 ha 0 hβ₀).elim fun CA h ↦ h.elim fun lamA h ↦ h.elim fun ϱA h ↦ h.elim fun εA h ↦
      h.elim fun νA HA ↦ ?_
  refine (hΦ.exists_norm_pathHolonomy_gaugeDefect_conjTranspose_zpow_le b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha 2).elim
      fun CW h ↦ h.elim fun lamW h ↦ h.elim fun ϱW h ↦ h.elim fun εW h ↦ h.elim fun νW HW ↦ ?_
  obtain ⟨μ₃, hμ₃, H3⟩ := exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hCA := HA.1
  have hlamA := HA.2.1
  have hεA := HA.2.2.1
  have hCW := HW.1
  have hlamW := HW.2.1
  have hεW := HW.2.2.1
  refine ⟨min μ₃ (min (256 * lamA) (256 * lamW)),
    lt_min hμ₃ (lt_min (by positivity) (by positivity)), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C, εs₃, ϱs₃, νs₃, hC0, hεs₃, H3'⟩ := H3 μ hμ (hμ₀.trans (min_le_left _ _))
  have hμ8 : 0 ≤ μ / 8 / 32 := by positivity
  have hμA : μ / 8 / 32 ≤ lamA := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hμW : μ / 8 / 32 ≤ lamW := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  refine ⟨CA * Real.exp (μ / 8 / 32 * Fintype.card ι),
    CW * (C * Real.exp (μ / 8 / 32 * Fintype.card ι)), min εA (min εW εs₃),
    max ϱA (max ϱW ϱs₃), max (max νA νW) νs₃, by positivity, by positivity,
    lt_min hεA (lt_min hεW hεs₃),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hJ Qb hQb c₀ hc₀ f mf hmf hfc
      hfm s hs x w hw β hβ hββ₀ ↦ ?_⟩
  have hsep' : ∀ r : ℝ, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun r hr j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hϱA : ϱA ≤ ϱ := (le_max_left ϱA (max ϱW ϱs₃)).trans hϱ
  have hϱW : ϱW ≤ ϱ := (le_max_left ϱW ϱs₃).trans ((le_max_right _ _).trans hϱ)
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_right ϱW ϱs₃).trans ((le_max_right _ _).trans hϱ)
  have hNA : νA ≤ N := (le_max_left νA νW).trans ((le_max_left _ _).trans hN)
  have hNW : νW ≤ N := (le_max_right νA νW).trans ((le_max_left _ _).trans hN)
  have hN₃ : νs₃ ≤ N := (le_max_right (max νA νW) νs₃).trans hN
  have hεA' : ε ≤ εA := hεs.trans (min_le_left _ _)
  have hεW' : ε ≤ εW := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ εs₃ := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hf0 : ∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField f l‖ ≤
      mf * Real.exp (μ / 8 / 32 * Fintype.card ι) * layerScale L k Ω l.1 ^ (0 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀)) := fun l ↦ by
    have h1 := norm_euclideanField_le_zpow_zero_of_cell (lam := μ / 8 / 32) hL0 c₀ f hmf hfc
      hfm l.1 l.2
    have he := exp_neg_mul_layerDist_layerCorner_le hgeom hμ8 le_rfl l.1 c₀
    refine h1.trans ((mul_le_mul_of_nonneg_left he (mul_nonneg hmf
      (zpow_nonneg (layerScale_pos hL0 _).le _))).trans_eq ?_)
    ring
  have hA := HA.2.2.2 N K k Ω hgeom hkK (Nat.zero_le _) hNA (hsep' ϱA hϱA) univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hεA' hW (μ / 8 / 32) hμ8 hμA c₀ f _ hf0 x w hw β hβ
    hββ₀
  have hG := H3' N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃' hW Qb hQb 0 (by norm_num) c₀
    (fun j ↦ f j.1) mf (μ / 8 / 32) le_rfl
    (norm_euclideanField_le_zpow_zero_of_cell hL0 c₀ f hmf hfc hfm)
  have hK₀ := norm_euclideanField_le_zpow_two_of_layerCorner hgeom hμ8 hC0 hmf c₀ _ hG
  have hY := HW.2.2.2 N K k Ω hgeom hkK (Nat.zero_le _) hNW (hsep' ϱW hϱW) univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hεW' hW εJ hεJ hJ (μ / 8 / 32) hμ8 hμW c₀ _ _ hK₀ x w
    hw β (hββ₀.trans hβ₀.le)
  subst hs
  refine (norm_map_euclideanField_sub_sub_le _ _ _ _ _).trans ((add_le_add hA hY).trans_eq ?_)
  rw [show (0 : ℤ) + 1 = 1 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **The covariant differences of the constrained Green operator of the pulled form on a source
of one cell at the print's objects, one power of the scale below its values** (the gradient form
of `exists_norm_pullbackGauge_constrainedGreen_mulVec_le`, under its hypotheses and readings; of
the shape of the covariant-difference entry of (3.42) that T. Bałaban, CMP 99 (1985), 389,
Theorem 3.13 states for `𝔊` of (3.148), here at `Δ_π^{(2)} = 0`): for `L ≥ 3` and `a > 0` there
is `μ₀ > 0` such that for every
`0 < μ ≤ μ₀` there are `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the
volume, the depth, the geometry, the separation and the background, with
`‖D_{μ'} (𝔊 f)(·, ν)(x)‖ ≤ (C₀ + C₁ ε_J) m_f ℓ(x) e^{-(μ/256) D(x, c₀)}`. Proof:
`norm_grad_euclideanField_mulVec_le_add_of_greenCorrection`; `D G̃ f` by
`exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` at `p = 0`; the correction by
`exists_norm_grad_wardCorrection_hessianCurlDefect_le_of_holder` at `β = 1/2`, its source by
`exists_norm_wardSource_hessianCurlDefect_le` and
`exists_norm_pathHolonomy_wardSource_hessianCurlDefect_le`, the weight `ℓ` of the source traded
for `ℓ(c₀)² ℓ⁻¹` and back (`layerScale_sq_le_mul_exp_layerDist`) at the cost of the rates
`4μ → 2μ → μ`, for `ϱ ≥ 2 + 512 log L / μ`. -/
theorem exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
      ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (mf : ℝ), 0 ≤ mf →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ mf) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) ((s.1, ν₁), s.2)) (x, μ')‖ ≤
          (C₀ + C₁ * εJ) * mf * layerScale L k Ω x *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL0 : 0 < L := by omega
  refine (exists_pullbackGauge_constrainedGreen_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun ν₀ hS3 ↦ ?_
  obtain ⟨μ₃, hμ₃, H3⟩ := exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ
    htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨μ₅, hμ₅, H5⟩ := exists_norm_wardSource_hessianCurlDefect_le b τ htr hb (ι := ι) hL ha
    proj hproj
  obtain ⟨μ₆, hμ₆, H6⟩ := exists_norm_pathHolonomy_wardSource_hessianCurlDefect_le b τ htr hb
    (ι := ι) hL ha proj hproj (β₀ := 1 / 2) (by norm_num)
  obtain ⟨μ₄, hμ₄, H4⟩ := exists_norm_grad_wardCorrection_hessianCurlDefect_le_of_holder b τ htr
    hb (ι := ι) (κ := κ) hL ha proj hproj (β := 1 / 2) (by norm_num) (by norm_num)
  have hm₀ : 0 < min (min μ₃ μ₄) (min μ₅ μ₆) := lt_min (lt_min hμ₃ hμ₄) (lt_min hμ₅ hμ₆)
  refine ⟨min (min μ₃ μ₄) (min μ₅ μ₆) / 4, div_pos hm₀ (by norm_num), fun μ hμ hμ₀ ↦ ?_⟩
  have hm : 4 * μ ≤ min (min μ₃ μ₄) (min μ₅ μ₆) := by linarith only [hμ₀]
  have h₃ : 4 * μ ≤ μ₃ := hm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₄ : 2 * μ ≤ μ₄ := by
    linarith only [hm.trans ((min_le_left _ _).trans (min_le_right _ _)), hμ]
  have h₅ : 4 * μ ≤ μ₅ := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₆ : 4 * μ ≤ μ₆ := hm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ4 : 0 < 4 * μ := by positivity
  have hμ2 : 0 < 2 * μ := by positivity
  obtain ⟨C, εs₃, ϱs₃, νs₃, hC0, hεs₃, H3'⟩ := H3 (4 * μ) hμ4 h₃
  refine (H5 (4 * μ) hμ4 h₅).elim fun C₁c h ↦ h.elim fun C₂c h ↦ h.elim fun εs₅ h ↦
    h.elim fun ϱs₅ h ↦ h.elim fun νs₅ H₅ ↦ ?_
  refine (H6 (4 * μ) hμ4 h₆).elim fun CH h ↦ h.elim fun CH' h ↦ h.elim fun εs₆ h ↦
    h.elim fun ϱs₆ h ↦ h.elim fun νs₆ H₆ ↦ ?_
  refine (H4 (2 * μ) hμ2 h₄).elim fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun εs₄ h ↦
    h.elim fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦ h.elim fun νs₄ H₄ ↦ ?_
  have hC₁c := H₅.1
  have hC₂c := H₅.2.1
  have hεs₅ := H₅.2.2.1
  have hCH := H₆.1
  have hCH' := H₆.2.1
  have hεs₆ := H₆.2.2.1
  have hC₃ := H₄.1
  have hC₄ := H₄.2.1
  have hεs₄ := H₄.2.2.1
  have hεJs₄ := H₄.2.2.2.1
  have hμ8 : 0 ≤ μ / 8 / 32 := by positivity
  have hμ48 : μ / 8 / 32 ≤ 4 * μ / 8 / 32 := by linarith only [hμ]
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hR : 0 ≤ 512 * Real.log L / μ := div_nonneg (mul_nonneg (by norm_num) hlog) hμ.le
  refine ⟨C * Real.exp (μ / 8 / 32 * Fintype.card ι) +
      (L : ℝ) ^ 2 * (L : ℝ) ^ 2 * C₃ * (C₁c + CH),
    (L : ℝ) ^ 2 * (L : ℝ) ^ 2 * (C₃ * (C₂c + CH') + C₄ * C₁c + C₄ * C₂c * εJs₄),
    min (min ε₁ εs₃) (min εs₄ (min εs₅ εs₆)), εJs₄,
    max (max (max ϱ₀ ϱs₃) (max ϱs₄ (max ϱs₅ ϱs₆))) (2 + 512 * Real.log L / μ),
    max (max ν₀ νs₃) (max νs₄ (max νs₅ νs₆)), by positivity, by positivity,
    lt_min (lt_min hS3.1 hεs₃) (lt_min hεs₄ (lt_min hεs₅ hεs₆)), hεJs₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ Pm hPm c₀ hc₀ f mf hmf hfc hfm x ν₁ μ' ↦ ?_⟩
  have hN₀ : ν₀ ≤ N := (le_max_left ν₀ νs₃).trans ((le_max_left _ _).trans hN)
  have hN₃ : νs₃ ≤ N := (le_max_right ν₀ νs₃).trans ((le_max_left _ _).trans hN)
  have hN₄ : νs₄ ≤ N := (le_max_left νs₄ (max νs₅ νs₆)).trans ((le_max_right _ _).trans hN)
  have hN₅ : νs₅ ≤ N := (le_max_left νs₅ νs₆).trans
    ((le_max_right νs₄ _).trans ((le_max_right _ _).trans hN))
  have hN₆ : νs₆ ≤ N := (le_max_right νs₅ νs₆).trans
    ((le_max_right νs₄ _).trans ((le_max_right _ _).trans hN))
  have hϱ' : max (max ϱ₀ ϱs₃) (max ϱs₄ (max ϱs₅ ϱs₆)) ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱR : 2 + 512 * Real.log L / μ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left ϱ₀ ϱs₃).trans ((le_max_left _ _).trans hϱ')
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_right ϱ₀ ϱs₃).trans ((le_max_left _ _).trans hϱ')
  have hϱ₄ : ϱs₄ ≤ ϱ := (le_max_left ϱs₄ (max ϱs₅ ϱs₆)).trans ((le_max_right _ _).trans hϱ')
  have hϱ₅ : ϱs₅ ≤ ϱ := (le_max_left ϱs₅ ϱs₆).trans
    ((le_max_right ϱs₄ _).trans ((le_max_right _ _).trans hϱ'))
  have hϱ₆ : ϱs₆ ≤ ϱ := (le_max_right ϱs₅ ϱs₆).trans
    ((le_max_right ϱs₄ _).trans ((le_max_right _ _).trans hϱ'))
  have hε₁ : ε ≤ ε₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃ : ε ≤ εs₃ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄ : ε ≤ εs₄ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₅ : ε ≤ εs₅ :=
    hεs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₆ : ε ≤ εs₆ :=
    hεs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hϱ1 : 1 < ϱ := by linarith only [hϱR, hR]
  have hθ : Real.log L / (ϱ - 1) ≤ μ / 512 := by
    rw [div_le_iff₀ (by linarith only [hϱ1])]
    have h1 : 512 * Real.log L / μ * μ = 512 * Real.log L := div_mul_cancel₀ _ hμ.ne'
    nlinarith only [mul_nonneg hμ.le (show 0 ≤ ϱ - 2 - 512 * Real.log L / μ by
      linarith only [hϱR]), h1, hμ]
  have hrate₁ : 2 * μ / 8 / 32 + 2 * (Real.log L / (ϱ - 1)) ≤ 4 * μ / 8 / 32 := by
    linarith only [hθ, hμ]
  have hrate₂ : μ / 8 / 32 + 2 * (Real.log L / (ϱ - 1)) ≤ 2 * μ / 8 / 32 := by
    linarith only [hθ]
  have hMy : ∀ y : ι → ZMod (towerSize L N K), layerScale L k Ω y ^ 2 ≤
      (L : ℝ) ^ 2 * layerScale L k Ω c₀ ^ 2 * Real.exp (2 * (Real.log L / (ϱ - 1)) *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀) := fun y ↦ by
    have h := layerScale_sq_le_mul_exp_layerDist hgeom hϱ1 hsep c₀ y
    rwa [layerDist_comm (Nat.cast_nonneg L) c₀ y] at h
  have hMx : ∀ x' : ι → ZMod (towerSize L N K),
      (L : ℝ) ^ 2 * layerScale L k Ω c₀ ^ 2 ≤
        (L : ℝ) ^ 2 * (L : ℝ) ^ 2 * layerScale L k Ω x' ^ 2 *
          Real.exp (2 * (Real.log L / (ϱ - 1)) * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              x' c₀) := fun x' ↦
    (mul_le_mul_of_nonneg_left (layerScale_sq_le_mul_exp_layerDist hgeom hϱ1 hsep x'
      c₀) (sq_nonneg _)).trans_eq (by ring)
  have hX₁ : 0 ≤ (C₁c + C₂c * εJ) * mf := by positivity
  have hX₂ : 0 ≤ (CH + CH' * εJ) * mf := by positivity
  have hS := hS3.2 N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₁ (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    Dm hDm Rℓ hRℓ Pm hPm _ rfl
  refine hS.1.elim fun N₁ hNe ↦ ?_
  have hid := hS.2 N₁ hNe
  have hsrc := fun y ↦ (H₅.2.2.2 N K k Ω hgeom hkK hN₅ ϱ hϱ₅ hsep W ε hε0 hε₅ hW εJ hεJ hJ Qb
    hQb c₀ hc₀ f mf hmf hfc hfm y).trans (mul_mul_exp_le_mul_zpow_neg_one hX₁
      (layerScale_pos hL0 y) (layerDist_nonneg (Nat.cast_nonneg L) _ _) (hMy y) hrate₁)
  have hhol := fun y w hw ↦ (H₆.2.2.2 N K k Ω hgeom hkK hN₆ ϱ hϱ₆ hsep W ε hε0 hε₆ hW εJ hεJ hJ
    Qb hQb c₀ hc₀ f mf hmf hfc hfm _ rfl y w hw (1 / 2) (by norm_num) le_rfl).trans
      (mul_mul_mul_exp_le_mul_zpow_neg_one hX₂ (layerScale_pos hL0 y)
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (layerScale_pos hL0 y).le) _)
        (layerDist_nonneg (Nat.cast_nonneg L) _ _) (hMy y) hrate₁)
  subst hWb hQ' hDm hRℓ hPm
  have hB6 := submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq b τ htr hb Ω W
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (L : ℝ) ^ (c.1.1.1.1 : ℕ))
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
        Ω W c z 𝒜)) a
  have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  refine (norm_grad_euclideanField_mulVec_le_add_of_greenCorrection
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) N₁
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) (torusHessianMatrix b τᵣ W) _ _
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ _ Qb _ (torusDiffMatrix (fun l ↦ 𝒜 (W l)))
    hRp.isSelfAdjoint hRp.isIdempotentElem
    isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) rfl rfl rfl hB6.1 hNe
    hid f
    (fun x' ↦ C * Real.exp (μ / 8 / 32 * Fintype.card ι) * mf * layerScale L k Ω x' *
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x' c₀)))
    (fun x' ↦ (C₃ * ((C₁c + C₂c * εJ) * mf + (CH + CH' * εJ) * mf) +
        C₄ * εJ * ((C₁c + C₂c * εJ) * mf)) * ((L : ℝ) ^ 2 * (L : ℝ) ^ 2) *
          layerScale L k Ω x' *
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x' c₀)))
    (fun x' ν' μ'' ↦ norm_le_mul_exp_mul_of_layerCorner hgeom hμ8 hμ48 hC0 hmf c₀ x'
      (H3' N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb 0 (by norm_num) c₀
        (fun j ↦ f j.1) mf (4 * μ / 8 / 32) le_rfl
        (norm_euclideanField_le_zpow_zero_of_cell hL0 c₀ f hmf hfc hfm) x' ν' μ''))
    (fun u hu x' ν' μ'' ↦ (H₄.2.2.2.2 N K k Ω hgeom hkK hN₄ ϱ hϱ₄ hsep W ε hε0 hε₄ hW εJ hεJ hεJs
      hJ Qb hQb c₀ u _ ((C₁c + C₂c * εJ) * mf * ((L : ℝ) ^ 2 * layerScale L k Ω c₀ ^ 2)) hu
      hsrc ((CH + CH' * εJ) * mf * ((L : ℝ) ^ 2 * layerScale L k Ω c₀ ^ 2)) hhol x' ν'
      μ'').elim fun h1 h2 ↦ (add_le_add h1 h2).trans
        (mul_add_mul_zpow_neg_one_mul_exp_le hC₃ hC₄ hεJ hX₁ hX₂ (by positivity)
          (layerScale_pos hL0 x') (layerDist_nonneg (Nat.cast_nonneg L) _ _) (hMx x') hrate₂))
    x ν₁ μ').trans ?_
  exact add_mul_le_add_mul_mul_of_le hC₂c hC₄ (by positivity) hεJ hεJs hmf hx.le
    (Real.exp_pos _).le

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_map_euclideanField_sub_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_map_euclideanField_sub_sub_le

/-- info:
'LatticeGauge.Multiscale.mul_mul_mul_exp_le_mul_zpow_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_mul_exp_le_mul_zpow_neg_one

/-- info:
'LatticeGauge.Multiscale.mul_mul_exp_le_mul_zpow_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_exp_le_mul_zpow_neg_one

/-- info:
'LatticeGauge.Multiscale.mul_mul_zpow_neg_one_mul_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_zpow_neg_one_mul_exp_le

/-- info:
'LatticeGauge.Multiscale.mul_add_mul_zpow_neg_one_mul_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_add_mul_zpow_neg_one_mul_exp_le

/-- info:
'LatticeGauge.Multiscale.add_mul_le_add_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_mul_le_add_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.layerScale_sq_le_mul_exp_layerDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_sq_le_mul_exp_layerDist

/-- info:
'LatticeGauge.Multiscale.norm_le_mul_exp_mul_of_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_le_mul_exp_mul_of_layerCorner

/-- info:
'LatticeGauge.Multiscale.norm_grad_euclideanField_mulVec_le_add_of_greenCorrection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_grad_euclideanField_mulVec_le_add_of_greenCorrection

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_wardCorrection_hessianCurlDefect_le_of_holder

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_wardSource_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pathHolonomy_wardSource_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_le
