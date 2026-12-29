/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant

/-!
# The local Dirac primitives as M-cube polymer families

NLM1's `M_k(X, B)` is indexed by polymers `X` of `M`-cubes; the walk-expansion primitives
`weakenedDiracPrimitive … X' … Z` (`Model/ChamberDirac/CoarseCovarianceComplex`) are indexed by
sets `Z` of weakening parameters, the parameter set `X' k` of the corner `k` being the parameters
its walks carry. **Identification:** the parametrix cubes are the `M`-cubes (side `s` fine sites
per `M`-cube, `s K = N`), the parameters are the `M`-cubes, `κ' = Fin 3 → ZMod K` (the corner torus
is the `M`-cube torus), and `X' = cubeNeighbours`. Then
`M_k(X, B) = weakenedDiracPrimitive … X' … X` with `Z = X`, and the sum over `Z` in
`∑_Z M(Z) = a b'² 𝒬 F_∞⁻¹ 𝒬♯` (`exists_weakenedFamiliesC_spec`) is the polymer sum of NLM1.
A nonzero entry of a walk-support polymer kernel at `X' = cubeNeighbours` has a face-connected `X`
(`AffineSignedPerm.preconnected_of_polymerKernel_apply_ne_zero` and its left form), which is the
connectivity hypothesis of the bounds below.

The weakening factor `r^{-#Z}` of `exists_weakenedFamiliesC_spec` is the polymer decay: for a
wall-connected `X` and `r = e^{κ_r} ≥ 1`, `r^{-#X} ≤ r⁻¹ e^{-κ_r d_M(X)}`
(`inv_pow_card_le_exp_neg_size`, from `d_M(X) ≤ |X|_M - 1`), and the row count is
`|X|_M ≤ c_X e^{d_M(X)}` (`card_le_sizeConst_mul_exp_size`).

* `blockMajorant_le_exp_neg_size`: the block majorant bound of the spec,
  `|M(Z)|(y, y') ≤ K r^{-#Z} e^{-ϑ d_Y(y, y')}`, becomes the polymer bound
  `|M(X)|(y, y') ≤ K r⁻¹ e^{-κ_r d_M(X)} e^{-ϑ d_Y(y, y')}` on connected `X`.
* `card_mul_sum_blockMajorant_le`: `|X|_M` rows times the row bound,
  `c_X K r⁻¹ c_γ e^{-(log r - 1) d_M(X)}`.
* `sum_blockMajorant_le_exp_neg_size`: summed over the second index with
  `∑_{y'} e^{-ϑ d_Y(y, y')} ≤ c_γ`, the row bound `K r⁻¹ c_γ e^{-κ_r d_M(X)}` of NLM1's
  derivation of eq:rgnl-M-bound ("count `4 M³ |X|_M` rows and sum the exponential kernel in its
  second index").

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.3, eq:rgnl-M-bound.
* FBM1: *Chamber fermion locality and local integration*, eq:local-coarse-families.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge.Polymer

variable {N : ℕ}

/-- **`|X|_M ≤ c_X e^{d_M(X)}`** for a wall-connected polymer ([RN1, eq:polymer-size-tree], as
used in NLM1's derivation of eq:rgnl-M-bound). -/
theorem card_le_sizeConst_mul_exp_size {X : Finset (Fin 3 → ZMod N)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected) :
    (X.card : ℝ) ≤ sizeConst * Real.exp (size N X) := by
  refine (card_le_sizeConst_mul hX).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [sizeConst]))
  linarith [Real.add_one_le_exp (size N X)]

/-- **The weakening factor is the polymer decay**: for a wall-connected `X` and `r ≥ 1`,
`r^{-#X} ≤ r⁻¹ e^{-(log r) d_M(X)}` (from `d_M(X) ≤ |X|_M - 1`). -/
theorem inv_pow_card_le_exp_neg_size {X : Finset (Fin 3 → ZMod N)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected) {r : ℝ} (hr : 1 ≤ r) :
    (r ^ X.card)⁻¹ ≤ r⁻¹ * Real.exp (-Real.log r * size N X) := by
  have hr0 : 0 < r := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hsz := size_le_card_sub_one hX
  have hpow : r ^ X.card = Real.exp (Real.log r * X.card) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0]
  have hinv : r⁻¹ = Real.exp (-Real.log r) := by
    rw [Real.exp_neg, Real.exp_log hr0]
  rw [hpow, ← Real.exp_neg, hinv, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

variable {Y m n' R : Type*} [Fintype m] [Fintype n'] [SeminormedAddCommGroup R] [DecidableEq Y]

/-- **eq:rgnl-M-bound, the entry form**: the block majorant bound of
`exists_weakenedFamiliesC_spec`, `|M(Z)|(y, y') ≤ K r^{-#Z} e^{-ϑ d_Y(y, y')}`, at the `M`-cube
polymer `Z = X` (connected, `r ≥ 1`) is `|M(X)|(y, y') ≤ K r⁻¹ e^{-(log r) d_M(X)} e^{-ϑ d_Y}`. -/
theorem blockMajorant_le_exp_neg_size {p : m → Y} {q : n' → Y}
    {Mk : Finset (Fin 3 → ZMod N) → Matrix m n' R} {K ϑ r : ℝ} {dY : Y → Y → ℝ}
    (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hM : ∀ (Z : Finset (Fin 3 → ZMod N)) y y', blockMajorant p q (Mk Z) y y' ≤
      K / r ^ Z.card * Real.exp (-(ϑ * dY y y')))
    {X : Finset (Fin 3 → ZMod N)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected) (y y' : Y) :
    blockMajorant p q (Mk X) y y' ≤
      K * r⁻¹ * Real.exp (-Real.log r * size N X) * Real.exp (-(ϑ * dY y y')) := by
  refine (hM X y y').trans ?_
  rw [div_eq_mul_inv, mul_assoc K r⁻¹]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inv_pow_card_le_exp_neg_size hX hr) hK) (Real.exp_pos _).le

/-- **eq:rgnl-M-bound, the row form**: summing the polymer bound over the second index with
`∑_{y'} e^{-ϑ d_Y(y, y')} ≤ c_γ` gives `K r⁻¹ c_γ e^{-(log r) d_M(X)}` per row; with
`|X|_M ≤ c_X e^{d_M(X)}` rows (`card_le_sizeConst_mul_exp_size`) this is NLM1's derivation. -/
theorem sum_blockMajorant_le_exp_neg_size [Fintype Y] {p : m → Y} {q : n' → Y}
    {Mk : Finset (Fin 3 → ZMod N) → Matrix m n' R} {K ϑ r cγ : ℝ} {dY : Y → Y → ℝ}
    (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hM : ∀ (Z : Finset (Fin 3 → ZMod N)) y y', blockMajorant p q (Mk Z) y y' ≤
      K / r ^ Z.card * Real.exp (-(ϑ * dY y y')))
    (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {X : Finset (Fin 3 → ZMod N)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected) (y : Y) :
    ∑ y', blockMajorant p q (Mk X) y y' ≤
      K * r⁻¹ * Real.exp (-Real.log r * size N X) * cγ := by
  have hK' : 0 ≤ K * r⁻¹ * Real.exp (-Real.log r * size N X) := by
    have : 0 < r := by linarith
    positivity
  calc ∑ y', blockMajorant p q (Mk X) y y'
      ≤ ∑ y', K * r⁻¹ * Real.exp (-Real.log r * size N X) * Real.exp (-(ϑ * dY y y')) :=
        sum_le_sum fun y' _ ↦ blockMajorant_le_exp_neg_size hK hr hM hX y y'
    _ = K * r⁻¹ * Real.exp (-Real.log r * size N X) * ∑ y', Real.exp (-(ϑ * dY y y')) := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcγ y) hK'

/-- **eq:rgnl-M-bound, rows times row bound**: `|X|_M` rows of the row bound give
`c_X K r⁻¹ c_γ e^{-(log r - 1) d_M(X)}`; with `r = e^{κ_w}` this is NLM1's
`c_X c_γ C e^{-(κ_w - 1) d_M(X)}` before the factor `4 M³` of chamber labels per cube. -/
theorem card_mul_sum_blockMajorant_le [Fintype Y] {p : m → Y} {q : n' → Y}
    {Mk : Finset (Fin 3 → ZMod N) → Matrix m n' R} {K ϑ r cγ : ℝ} {dY : Y → Y → ℝ}
    (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hM : ∀ (Z : Finset (Fin 3 → ZMod N)) y y', blockMajorant p q (Mk Z) y y' ≤
      K / r ^ Z.card * Real.exp (-(ϑ * dY y y')))
    (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {X : Finset (Fin 3 → ZMod N)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected) (y : Y) :
    (X.card : ℝ) * ∑ y', blockMajorant p q (Mk X) y y' ≤
      sizeConst * K * r⁻¹ * cγ * Real.exp (-(Real.log r - 1) * size N X) := by
  have hrow := sum_blockMajorant_le_exp_neg_size hK hr hM hcγ hX y
  have hrow0 : 0 ≤ ∑ y', blockMajorant p q (Mk X) y y' :=
    sum_nonneg fun y' _ ↦ blockMajorant_nonneg _ _ _ _ _
  have hcard := card_le_sizeConst_mul_exp_size hX
  have hr0 : 0 < r := by linarith
  calc (X.card : ℝ) * ∑ y', blockMajorant p q (Mk X) y y'
      ≤ sizeConst * Real.exp (size N X) *
          (K * r⁻¹ * Real.exp (-Real.log r * size N X) * cγ) :=
        mul_le_mul hcard hrow hrow0 (by norm_num [sizeConst]; positivity)
    _ = sizeConst * K * r⁻¹ * cγ * Real.exp (-(Real.log r - 1) * size N X) := by
        rw [show -(Real.log r - 1) * size N X = size N X + -Real.log r * size N X by ring,
          Real.exp_add]
        ring

end AbelianGauge.Polymer
