/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleWindow
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasEnergy

/-!
# The multiscale Green function between norms weighted by powers of the scale

On the torus `(ℤ/n)^ι` with nested domains of blocks, the multiscale covariant operator
`B = Dᴴ D + Qᴴ W Q` with Dirichlet conditions outside `S` (`multiscaleOperatorOn`) has the
inverse `G'`. Its natural bounds (Combes–Thomas with the lower bound `γ ℓ⁻²`) put the scale on
the source side, `‖G' f‖_{γ ℓ⁻²} ≤ C ‖ℓ f‖`. This file moves powers of the scale across `G'`:

* **Lipschitz weights** (`weight_bounds_of_lipschitz`,
  `re_dotProduct_multiscaleOperator_exp_conj_of_lipschitz`): every weight `w` with
  `|w x - w y| ≤ ε d(x, y)` (`d` the layer distance) moves by at most `ε / ℓ` along a bond and
  `2 d ε` in a cell, so conjugating `B` by `exp w` costs at most `multiscaleError … ε`, as for the
  distance weights of `LatticeGauge.MultiscaleGreen`.
* **Weighted bounds of `G'`, `D G'`, `G' Dᴴ`, `D G' Dᴴ`** with the weight `exp w` on both sides
  (`multiscaleOperatorOn_exp_bounds`), from
  `GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasEnergy`.
* **The scale as a Lipschitz weight** (`logScaleWeight`): `ψ x = min_y (log ℓ(y) + θ d(x, y))`,
  `θ = log L / (ϱ - 1)`, is `θ`-Lipschitz in the layer distance (`abs_logScaleWeight_sub_le`) and
  `log ℓ(x) - log L ≤ ψ x ≤ log ℓ(x)` (`logScaleWeight_le`, `log_layerScale_sub_le_logScaleWeight`)
  under the separation `ϱ` of the domains, since `ℓ(x) ≤ L ℓ(y) e^{θ d(y, x)}`.
* **(3.12)** of T. Bałaban, CMP 102 (1985), 277, in the units of the fine lattice
  (`sum_cornerIndex_add_one_mul_exp_le`): `∑_c (d(x, c) + 1) e^{-a d(x, c)} ≤ C(d, L, a)` over the
  cell corners, uniformly in the volume, the depth and the domains.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Lipschitz weights -/

section Lipschitz

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- A weight `ε`-Lipschitz in the layer distance moves by at most `ε / ℓ` across a bond (`ℓ` the
scale of either end) and by at most `2 d ε` inside a cell. -/
theorem weight_bounds_of_lipschitz (hgeom : IsMultiscaleGeometry L k Ω)
    {w : (ι → ZMod n) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ x y, |w x - w y| ≤ ε * layerDist 𝕋 (L : ℝ) k Ω x y) :
    (∀ z μ, |w z - w (z + Pi.single μ 1)| ≤ ε / layerScale L k Ω z ∧
        |w z - w (z + Pi.single μ 1)| ≤ ε / layerScale L k Ω (z + Pi.single μ 1)) ∧
      ∀ x y, layerCorner L k Ω x = layerCorner L k Ω y →
        |w x - w y| ≤ 2 * Fintype.card ι * ε := by
  obtain ⟨hL, -, hΩ, hblock⟩ := hgeom
  refine ⟨fun z μ ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hb := layerDist_add_single_le (k := k) (Ω := Ω) hL z μ
    constructor
    · refine (hw _ _).trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hb.1 hε
    · refine (hw _ _).trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hb.2 hε
  · refine (hw x y).trans ?_
    rw [mul_comm (2 * (Fintype.card ι : ℝ))]
    exact mul_le_mul_of_nonneg_left (layerDist_le_of_layerCorner_eq hL hΩ hblock hxy) hε

/-- **The conjugation cost of the multiscale operator by a Lipschitz weight** `exp w` is at most
`multiscaleError` times the weighted norm `∑ γ ℓ⁻² ‖v‖²`. -/
theorem re_dotProduct_multiscaleOperator_exp_conj_of_lipschitz
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    (hQsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hQent : ∀ b y, ‖Q b y‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) {w : (ι → ZMod n) → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ x y, |w x - w y| ≤ ε * layerDist 𝕋 (L : ℝ) k Ω x y)
    (v : (ι → ZMod n) × κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) -
        multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε *
          ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ ((diagonal (fun x : (ι → ZMod n) × κ ↦
          (Real.exp (w x.1) : ℂ)) * multiscaleOperator L k Ω U Q a *
        diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ))) *ᵥ v)) := by
  obtain ⟨hbond, hcellw⟩ := weight_bounds_of_lipschitz hgeom hε hw
  have hgeom' := hgeom
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom'
  have hL0 : 0 < L := hL
  refine Matrix.re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian_weighted
    isHermitian_multiscaleOperator (a := fun x : (ι → ZMod n) × κ ↦ w x.1) (fun x ↦ ?_) v
  have hD := sum_cosh_sub_one_mul_norm_torusDiff_apply_le (U := U) hL hε hbond x
  have hQ := sum_cosh_sub_one_mul_norm_cellAverage_apply_le (Q := Q) hL0 hΩ hblock ha hQsupp
    hQent (fun c hc ↦ le_of_eq (card_filter_layerCorner_eq hL0 hLn hΩ hblock hc)) hcellw x
  have hℓ : 0 < layerScale L k Ω x.1 ^ 2 := by
    have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1
    positivity
  calc ∑ y, (Real.cosh (w x.1 - w y.1) - 1) * ‖multiscaleOperator L k Ω U Q a x y‖
      ≤ ∑ y, ((Real.cosh (w x.1 - w y.1) - 1) *
          ‖((torusDiffMatrix U)ᴴ * torusDiffMatrix U) x y‖ +
          (Real.cosh (w x.1 - w y.1) - 1) *
          ‖(Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) * Q)
            x y‖) := sum_le_sum fun y _ ↦ by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [Real.one_le_cosh (w x.1 - w y.1)])
        rw [multiscaleOperator, multiscaleOperatorW, Matrix.add_apply]
        exact norm_add_le _ _
    _ ≤ Fintype.card ι * (Fintype.card κ + 1) ^ 2 * (ε ^ 2 / 2 * Real.exp (ε ^ 2 / 2)) /
          layerScale L k Ω x.1 ^ 2 +
        (Real.cosh (2 * Fintype.card ι * ε) - 1) * a * Fintype.card κ ^ 2 /
          layerScale L k Ω x.1 ^ 2 := by
        rw [sum_add_distrib]
        exact add_le_add hD hQ
    _ = multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε *
          (γ / layerScale L k Ω x.1 ^ 2) := by
        rw [multiscaleError]
        field_simp

end Lipschitz

/-! ### The scale as a Lipschitz weight -/

section LogScale

variable {L : ℕ}

/-- **The scale as a Lipschitz weight**: `ψ x = min_y (log ℓ(y) + θ d(x, y))`, the largest
`θ`-Lipschitz function (in the layer distance) below `log ℓ`. -/
noncomputable def logScaleWeight (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (θ : ℝ)
    (x : ι → ZMod n) : ℝ :=
  univ.inf' univ_nonempty fun y ↦ Real.log (layerScale L k Ω y) + θ * layerDist 𝕋 (L : ℝ) k Ω x y

theorem logScaleWeight_le (θ : ℝ) (x : ι → ZMod n) :
    logScaleWeight L k Ω θ x ≤ Real.log (layerScale L k Ω x) := by
  refine (inf'_le _ (mem_univ x)).trans (le_of_eq ?_)
  rw [layerDist_self (Nat.cast_nonneg L), mul_zero, add_zero]

/-- `ψ` is `θ`-Lipschitz in the layer distance. -/
theorem abs_logScaleWeight_sub_le {θ : ℝ} (hθ : 0 ≤ θ) (x x' : ι → ZMod n) :
    |logScaleWeight L k Ω θ x - logScaleWeight L k Ω θ x'| ≤
      θ * layerDist 𝕋 (L : ℝ) k Ω x x' := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : ∀ x x' : ι → ZMod n, logScaleWeight L k Ω θ x ≤
      logScaleWeight L k Ω θ x' + θ * layerDist 𝕋 (L : ℝ) k Ω x x' := fun x x' ↦ by
    obtain ⟨y, -, hy⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι → ZMod n))
      fun y ↦ Real.log (layerScale L k Ω y) + θ * layerDist 𝕋 (L : ℝ) k Ω x' y
    have h1 : logScaleWeight L k Ω θ x ≤
        Real.log (layerScale L k Ω y) + θ * layerDist 𝕋 (L : ℝ) k Ω x y :=
      inf'_le _ (mem_univ y)
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x x' y
    have h2 : logScaleWeight L k Ω θ x' =
        Real.log (layerScale L k Ω y) + θ * layerDist 𝕋 (L : ℝ) k Ω x' y := hy
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left htri hθ]
  rw [abs_le]
  constructor
  · have := key x' x
    rw [layerDist_comm hL0 x' x] at this
    linarith
  · linarith [key x x']

/-- Under the separation `ϱ` of the domains, `log ℓ(x) - log L ≤ ψ x`, `θ = log L / (ϱ - 1)`. -/
theorem log_layerScale_sub_le_logScaleWeight (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (x : ι → ZMod n) :
    Real.log (layerScale L k Ω x) - Real.log L ≤
      logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  refine le_inf' _ _ fun y _ ↦ ?_
  have h := layerScale_le_mul_exp_layerDist (k := k) (Ω := Ω) hgeom.one_le hϱ hgeom.nested hsep
    y x
  have hℓy := layerScale_pos (k := k) (Ω := Ω) hL0 y
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hlog := Real.log_le_log hℓx h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hL0'.ne' hℓy.ne',
    Real.log_exp, layerDist_comm (Nat.cast_nonneg L) y x] at hlog
  linarith

/-- `ℓ(x)⁻¹ ≤ exp (-ψ x) ≤ L ℓ(x)⁻¹`. -/
theorem inv_layerScale_le_exp_neg_logScaleWeight_and (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (x : ι → ZMod n) :
    (layerScale L k Ω x)⁻¹ ≤ Real.exp (-logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x) ∧
      Real.exp (-logScaleWeight L k Ω (Real.log L / (ϱ - 1)) x) ≤
        L * (layerScale L k Ω x)⁻¹ := by
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have h1 := logScaleWeight_le (L := L) (k := k) (Ω := Ω) (Real.log L / (ϱ - 1)) x
  have h2 := log_layerScale_sub_le_logScaleWeight hgeom hϱ hsep x
  have e1 : (layerScale L k Ω x)⁻¹ = Real.exp (-Real.log (layerScale L k Ω x)) := by
    rw [Real.exp_neg, Real.exp_log hℓx]
  have e2 : (L : ℝ) * (layerScale L k Ω x)⁻¹ =
      Real.exp (Real.log L - Real.log (layerScale L k Ω x)) := by
    rw [Real.exp_sub, Real.exp_log hL0', Real.exp_log hℓx, div_eq_mul_inv]
  constructor
  · rw [e1]
    exact Real.exp_le_exp.2 (neg_le_neg h1)
  · rw [e2]
    exact Real.exp_le_exp.2 (by linarith)

end LogScale

/-! ### The weighted multiscale sum (3.12) -/

section Sum

variable {L : ℕ}

/-- **The multiscale sum with a polynomial factor** (T. Bałaban, CMP 102 (1985), 277, (3.12), in
the units of the fine lattice, through CMP 96 (1984) Lemma 2.1): over the cell corners,
`∑_c ℓ(c)⁻¹ (d(x, c) + 1) e^{-a d(x, c)} ≤ (1 + 2 / a) S(d, L, a / 2)` for
`2 d log L ≤ (a / 4)(ϱ - 1)`, uniformly in the volume, the depth and the domains. -/
theorem sum_cornerIndex_add_one_mul_exp_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 2 / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
        (layerScale L k Ω c)⁻¹ * ((layerDist 𝕋 (L : ℝ) k Ω x c + 1) *
          Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c))) ≤
      (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 2) := by
  have hL0 : 0 < L := hgeom.one_le
  have hterm : ∀ c, (layerScale L k Ω c)⁻¹ * ((layerDist 𝕋 (L : ℝ) k Ω x c + 1) *
      Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c))) ≤
        (1 + 2 / a) * Real.exp (-(a / 2 * layerDist 𝕋 (L : ℝ) k Ω x c)) := fun c ↦ by
    set t := layerDist 𝕋 (L : ℝ) k Ω x c
    have ht : 0 ≤ t := layerDist_nonneg (Nat.cast_nonneg L) x c
    have hℓ : (layerScale L k Ω c)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le c)
    have hpoly : t + 1 ≤ (1 + 2 / a) * Real.exp (a / 2 * t) := by
      have h1 := Real.add_one_le_exp (a / 2 * t)
      have h2 : t + 1 ≤ (1 + 2 / a) * (a / 2 * t + 1) := by
        have : (2 / a) * (a / 2 * t) = t := by field_simp
        nlinarith [mul_nonneg (div_nonneg zero_le_two ha.le) zero_le_one]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hsplit : Real.exp (a / 2 * t) * Real.exp (-(a * t)) = Real.exp (-(a / 2 * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (layerScale L k Ω c)⁻¹ * ((t + 1) * Real.exp (-(a * t)))
        ≤ 1 * ((1 + 2 / a) * Real.exp (a / 2 * t) * Real.exp (-(a * t))) := by
          gcongr
    _ = (1 + 2 / a) * Real.exp (-(a / 2 * t)) := by rw [one_mul, mul_assoc, hsplit]
  calc ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
        (layerScale L k Ω c)⁻¹ * ((layerDist 𝕋 (L : ℝ) k Ω x c + 1) *
          Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c)))
      ≤ ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
          (1 + 2 / a) * Real.exp (-(a / 2 * layerDist 𝕋 (L : ℝ) k Ω x c)) :=
        sum_le_sum fun c _ ↦ hterm c
    _ = (1 + 2 / a) * ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
          Real.exp (-(a / 2 * layerDist 𝕋 (L : ℝ) k Ω x c)) := (mul_sum _ _ _).symm
    _ ≤ (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 2) := by
        gcongr
        exact sum_exp_neg_layerDist_layerCorner_le hgeom.one_le hgeom.pow_dvd hϱ hgeom.nested
          hgeom.block hsep (half_pos ha) hcond x

end Sum

end LatticeGauge.Multiscale
