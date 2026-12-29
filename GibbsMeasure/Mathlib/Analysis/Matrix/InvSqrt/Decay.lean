/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomas
public import GibbsMeasure.Mathlib.Analysis.Matrix.InvSqrt
public import Mathlib.Algebra.Order.Star.Real

/-!
# Exponential decay of the resolvents and of the inverse square root of a local positive matrix

Let `d` be a symmetric function on a finite index set with `d a a = 0` and a **triangle defect**
`φ ≥ 0`, `d a c ≤ d a b + d b c + φ` (the distance between supports of basis vectors). Let `T` be
real symmetric with `T ≥ t₀ > 0` and `|T a b| ≤ C e^{-g d(a, b)}`, `g > 0`, and let
`S ≥ e^{g φ / 2} ∑_b (d(a, b) + φ) e^{-g d(a, b) / 2}` for every `a`. For `0 ≤ θ ≤ g / 2` with
`θ C S ≤ t₀ / 2` and every `x ≥ 0`,

  `|(x + T)⁻¹ a c| ≤ (t₀ / 2 + x)⁻¹ e^{-θ d(a, c)}`
  (`Matrix.abs_inv_smul_one_add_apply_le_of_defect`),

  `|T^{-1/2} a c| ≤ √(2 / t₀) e^{-θ d(a, c)}`
  (`Matrix.abs_cfc_inv_sqrt_apply_le_of_defect`),

in particular for `θ = min (g / 2) (t₀ / (2 C S))`
(`Matrix.abs_inv_smul_one_add_apply_le_and_abs_cfc_inv_sqrt_apply_le`,
MBM1 Lemma 3.1). The resolvent bound is the Combes–Thomas
argument: conjugating by `exp (θ d(·, c))` perturbs `T` by `E` with
`|E a b| ≤ θ C e^{g φ / 2} (d(a, b) + φ) e^{-g d(a, b) / 2}`, which the Schur test bounds by
`t₀ / 2` (`Matrix.mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec_of_sum_le`). The square root
follows from `T^{-1/2} = π⁻¹ ∫₀^∞ x^{-1/2} (x + T)⁻¹ dx`
(`Matrix.cfc_inv_sqrt_apply_eq_integral_Ioi`) and `π⁻¹ ∫₀^∞ x^{-1/2} (x + s)⁻¹ dx = s^{-1/2}`.
-/

@[expose] public section

open Finset Real Set MeasureTheory

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Conjugation by an exponential with an entrywise error bound.** If `γ ‖v‖² ≤ ⟨v, A v⟩` and the
row and column sums of `|exp (a x - a y) - 1| |A x y|` are at most `s`, then
`exp a · A · exp (-a)` satisfies the lower bound with `γ - s`. -/
theorem mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec_of_sum_le {A : Matrix ι ι ℝ}
    {γ s : ℝ} (hs : 0 ≤ s) (hA : ∀ v, γ * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (A *ᵥ v)) {a : ι → ℝ}
    (hrow : ∀ x, ∑ y, |exp (a x - a y) - 1| * |A x y| ≤ s)
    (hcol : ∀ y, ∑ x, |exp (a x - a y) - 1| * |A x y| ≤ s) (v : ι → ℝ) :
    (γ - s) * (star v ⬝ᵥ v) ≤
      star v ⬝ᵥ ((diagonal (fun x ↦ exp (a x)) * A * diagonal (fun x ↦ exp (-a x))) *ᵥ v) := by
  set D : Matrix ι ι ℝ := diagonal (fun x ↦ exp (a x)) * A * diagonal (fun x ↦ exp (-a x)) - A
    with hD
  have hDapp : ∀ x y, D x y = (exp (a x - a y) - 1) * A x y := by
    intro x y
    rw [hD, Matrix.sub_apply, mul_diagonal, diagonal_mul, sub_eq_add_neg (a x), exp_add]
    ring
  have hrow' : ∀ x, ∑ y, ‖D x y‖ ≤ s := fun x ↦ by
    simpa [hDapp, abs_mul] using hrow x
  have hcol' : ∀ y, ∑ x, ‖D x y‖ ≤ s := fun y ↦ by
    simpa [hDapp, abs_mul] using hcol y
  have hS := norm_star_dotProduct_mulVec_le_of_row_col_sum_le hs hrow' hcol' v
  rw [Real.sqrt_mul_self hs] at hS
  have hsplit : diagonal (fun x ↦ exp (a x)) * A * diagonal (fun x ↦ exp (-a x)) = A + D := by
    rw [hD, add_sub_cancel]
  have hvv : star v ⬝ᵥ v = ∑ i, ‖v i‖ ^ 2 := by
    simpa using re_star_dotProduct_self (𝕜 := ℝ) v
  rw [hsplit, add_mulVec, dotProduct_add, sub_mul, hvv]
  have h1 := hA v
  rw [hvv] at h1
  have h2 := neg_le_of_abs_le ((le_of_eq (Real.norm_eq_abs _).symm).trans hS)
  linarith

/-- `|exp u - 1| ≤ |u| exp |u|`. -/
theorem _root_.Real.abs_exp_sub_one_le_abs_mul_exp_abs (u : ℝ) :
    |exp u - 1| ≤ |u| * exp |u| := by
  refine (abs_exp_sub_one_le_exp_abs_sub_one u).trans ?_
  have := add_one_le_exp (-|u|)
  have h := exp_pos |u|
  have : exp (-|u|) * exp |u| = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  nlinarith

variable {T : Matrix ι ι ℝ} {d : ι → ι → ℝ} {φ t₀ C g S θ : ℝ}

/-- **Combes–Thomas for a distance with a triangle defect.** -/
theorem abs_inv_smul_one_add_apply_le_of_defect (ht₀ : 0 < t₀) (hT : (T - t₀ • 1).PosSemidef)
    (hd0 : ∀ a, d a a = 0) (hdsymm : ∀ a b, d a b = d b a)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c + φ)
    (hTd : ∀ a b, |T a b| ≤ C * exp (-(g * d a b)))
    (hS : ∀ a, exp (g * φ / 2) * ∑ b, (d a b + φ) * exp (-(g * d a b / 2)) ≤ S)
    (hθ0 : 0 ≤ θ) (hθg : θ ≤ g / 2) (hθS : θ * C * S ≤ t₀ / 2) {x : ℝ} (hx : 0 ≤ x)
    (a c : ι) : |(x • 1 + T)⁻¹ a c| ≤ (t₀ / 2 + x)⁻¹ * exp (-(θ * d a c)) := by
  have hdlip : ∀ a b z, |d a z - d b z| ≤ d a b + φ := fun a b z ↦ by
    rw [abs_le]
    constructor
    · have := hdtri b a z; rw [hdsymm b a] at this; linarith
    · have := hdtri a b z; linarith
  have hdφ : ∀ a b, 0 ≤ d a b + φ := fun a b ↦ (abs_nonneg _).trans (hdlip a b b)
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hTd c c)
    rw [hd0, mul_zero, neg_zero, exp_zero, mul_one] at h
    exact h
  -- the lower bound `t₀ ‖v‖² ≤ ⟨v, T v⟩`
  have hlow : ∀ v : ι → ℝ, t₀ * (star v ⬝ᵥ v) ≤ star v ⬝ᵥ (T *ᵥ v) := fun v ↦ by
    have h := hT.re_dotProduct_nonneg v
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
    simp only [RCLike.re_to_real] at h
    linarith
  set w : ι → ℝ := fun z ↦ θ * d z c
  -- the conjugation error
  have herr : ∀ a b, |exp (w a - w b) - 1| * |T a b| ≤
      θ * C * (exp (g * φ / 2) * ((d a b + φ) * exp (-(g * d a b / 2)))) := by
    intro a b
    have hu : |w a - w b| ≤ θ * (d a b + φ) := by
      simp only [w, ← mul_sub, abs_mul, abs_of_nonneg hθ0]
      exact mul_le_mul_of_nonneg_left (hdlip a b c) hθ0
    have hexp : exp |w a - w b| ≤ exp (g * d a b / 2) * exp (g * φ / 2) := by
      rw [← exp_add]
      refine exp_le_exp.2 (hu.trans ?_)
      nlinarith [hdφ a b]
    calc |exp (w a - w b) - 1| * |T a b|
        ≤ (|w a - w b| * exp |w a - w b|) * (C * exp (-(g * d a b))) :=
          mul_le_mul (abs_exp_sub_one_le_abs_mul_exp_abs _) (hTd a b) (abs_nonneg _)
            (by positivity)
      _ ≤ (θ * (d a b + φ) * (exp (g * d a b / 2) * exp (g * φ / 2))) *
            (C * exp (-(g * d a b))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hu hexp (exp_pos _).le
            (mul_nonneg hθ0 (hdφ a b))) (by positivity)
      _ = θ * C * (exp (g * φ / 2) * ((d a b + φ) * exp (-(g * d a b / 2)))) := by
          have : exp (g * d a b / 2) * exp (-(g * d a b)) = exp (-(g * d a b / 2)) := by
            rw [← exp_add]; ring_nf
          calc _ = θ * C * exp (g * φ / 2) * (d a b + φ) *
                (exp (g * d a b / 2) * exp (-(g * d a b))) := by ring
            _ = _ := by rw [this]; ring
  have hθCS : 0 ≤ θ * C := mul_nonneg hθ0 hC
  have hrow : ∀ a, ∑ b, |exp (w a - w b) - 1| * |T a b| ≤ t₀ / 2 := fun a ↦
    (sum_le_sum fun b _ ↦ herr a b).trans <| by
      rw [← mul_sum, ← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hS a) hθCS).trans hθS
  have hcol : ∀ b, ∑ a, |exp (w a - w b) - 1| * |T a b| ≤ t₀ / 2 := fun b ↦ by
    calc ∑ a, |exp (w a - w b) - 1| * |T a b|
        ≤ ∑ a, θ * C * (exp (g * φ / 2) * ((d b a + φ) * exp (-(g * d b a / 2)))) :=
          sum_le_sum fun a _ ↦ (herr a b).trans_eq (by rw [hdsymm a b])
      _ = θ * C * (exp (g * φ / 2) * ∑ a, (d b a + φ) * exp (-(g * d b a / 2))) := by
          rw [mul_sum, mul_sum]
      _ ≤ t₀ / 2 := (mul_le_mul_of_nonneg_left (hS b) hθCS).trans hθS
  have hconj := mul_re_dotProduct_le_re_dotProduct_exp_conj_mulVec_of_sum_le
    (by linarith) hlow hrow hcol
  -- shift by `x` and invert
  have hconj' : ∀ v : ι → ℝ, (t₀ / 2 + x) * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ ((diagonal (fun z ↦ ((exp (w z) : ℝ) : ℝ)) * (T + x • 1) *
        diagonal (fun z ↦ ((exp (-w z) : ℝ) : ℝ))) *ᵥ v)) := fun v ↦ by
    have := add_re_mul_re_dotProduct_le_of_exp_conj (𝕜 := ℝ) (A := T) (c := t₀ - t₀ / 2)
      (a := w) (fun v ↦ by simpa using hconj v) x v
    simpa [show t₀ - t₀ / 2 = t₀ / 2 by ring] using this
  have hunit : IsUnit (T + x • 1) := isUnit_add_smul_one_of_mul_re_dotProduct_le (𝕜 := ℝ)
    (γ := t₀) (fun v ↦ by simpa using hlow v) (by simp; linarith)
  have hent := norm_apply_le_inv_of_mul_eq_one (by linarith) hconj'
    (exp_conj_mul_exp_conj_inv hunit w) a c
  have key : exp (θ * d a c) * |(T + x • 1)⁻¹ a c| ≤ (t₀ / 2 + x)⁻¹ := by
    rw [mul_diagonal, diagonal_mul] at hent
    simpa [w, hd0, abs_of_pos (exp_pos _)] using hent
  rw [show x • 1 + T = T + x • 1 from add_comm _ _]
  calc |(T + x • 1)⁻¹ a c| = exp (-(θ * d a c)) * (exp (θ * d a c) * |(T + x • 1)⁻¹ a c|) := by
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    _ ≤ exp (-(θ * d a c)) * (t₀ / 2 + x)⁻¹ := mul_le_mul_of_nonneg_left key (exp_pos _).le
    _ = (t₀ / 2 + x)⁻¹ * exp (-(θ * d a c)) := mul_comm _ _

omit [Fintype ι] in
/-- A matrix `T ≥ t₀ > 0` is positive definite. -/
theorem posDef_of_posSemidef_sub_smul_one (ht₀ : 0 < t₀) (hT : (T - t₀ • 1).PosSemidef) :
    T.PosDef := by
  simpa using Matrix.PosDef.posSemidef_add hT (Matrix.PosDef.one.smul ht₀)

/-- **Exponential decay of the inverse square root** of a local positive matrix:
`|T^{-1/2} a c| ≤ √(2 / t₀) e^{-θ d(a, c)}`. -/
theorem abs_cfc_inv_sqrt_apply_le_of_defect (ht₀ : 0 < t₀) (hT : (T - t₀ • 1).PosSemidef)
    (hd0 : ∀ a, d a a = 0) (hdsymm : ∀ a b, d a b = d b a)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c + φ)
    (hTd : ∀ a b, |T a b| ≤ C * exp (-(g * d a b)))
    (hS : ∀ a, exp (g * φ / 2) * ∑ b, (d a b + φ) * exp (-(g * d a b / 2)) ≤ S)
    (hθ0 : 0 ≤ θ) (hθg : θ ≤ g / 2) (hθS : θ * C * S ≤ t₀ / 2) (a c : ι) :
    |cfc (fun t : ℝ ↦ (√t)⁻¹) T a c| ≤ √(2 / t₀) * exp (-(θ * d a c)) := by
  have hPD := posDef_of_posSemidef_sub_smul_one ht₀ hT
  have hpos := hPD.eigenvalues_pos
  rw [cfc_inv_sqrt_apply_eq_integral_Ioi hPD.1 hpos a c]
  set e := exp (-(θ * d a c))
  have hs : 0 < t₀ / 2 := by linarith
  have hbound : ∀ x ∈ Ioi (0 : ℝ), ‖(√x)⁻¹ * (x • 1 + T)⁻¹ a c‖ ≤
      e * ((√x)⁻¹ * (x + t₀ / 2)⁻¹) := fun x hx ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sqrt_nonneg x)]
    have h := abs_inv_smul_one_add_apply_le_of_defect ht₀ hT hd0 hdsymm hdtri hTd hS hθ0 hθg hθS
      (le_of_lt hx) a c
    rw [add_comm (t₀ / 2)] at h
    calc (√x)⁻¹ * |(x • 1 + T)⁻¹ a c| ≤ (√x)⁻¹ * ((x + t₀ / 2)⁻¹ * e) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 (sqrt_nonneg x))
      _ = e * ((√x)⁻¹ * (x + t₀ / 2)⁻¹) := by ring
  have hint := (integrableOn_Ioi_inv_sqrt_mul_inv_add hs).const_mul e
  have hle := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hbound))
  rw [integral_const_mul, integral_Ioi_inv_sqrt_mul_inv_add hs, Real.norm_eq_abs] at hle
  rw [abs_mul, abs_inv, abs_of_pos pi_pos]
  calc π⁻¹ * |∫ x in Ioi 0, (√x)⁻¹ * (x • 1 + T)⁻¹ a c| ≤ π⁻¹ * (e * (π * (√(t₀ / 2))⁻¹)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 pi_pos.le)
    _ = √(2 / t₀) * e := by
        rw [← Real.sqrt_inv, inv_div]
        field_simp

/-- The rate `θ = min (g / 2) (t₀ / (2 C S))` of MBM1 Lemma 3.1 satisfies the hypotheses. -/
theorem min_mul_le_of_nonneg (ht₀ : 0 < t₀) (hg : 0 < g) (hCS : 0 ≤ C * S) :
    0 ≤ min (g / 2) (t₀ / (2 * C * S)) ∧ min (g / 2) (t₀ / (2 * C * S)) ≤ g / 2 ∧
      min (g / 2) (t₀ / (2 * C * S)) * C * S ≤ t₀ / 2 := by
  refine ⟨le_min (by linarith) ?_, min_le_left _ _, ?_⟩
  · rw [mul_assoc]; positivity
  · rcases hCS.eq_or_lt with h0 | hpos
    · rw [mul_assoc, ← h0, mul_zero]; linarith
    · calc min (g / 2) (t₀ / (2 * C * S)) * C * S = min (g / 2) (t₀ / (2 * C * S)) * (C * S) := by
            ring
        _ ≤ t₀ / (2 * C * S) * (C * S) := mul_le_mul_of_nonneg_right (min_le_right _ _) hCS
        _ = t₀ / 2 := by rw [mul_assoc]; field_simp; exact div_self hpos.ne'

/-- **MBM1 Lemma 3.1** (`lem:positive-root-locality`): with `θ = min (g / 2) (t₀ / (2 C S))`,
`|(x + T)⁻¹ a c| ≤ (t₀ / 2 + x)⁻¹ e^{-θ d(a, c)}` for `x ≥ 0` and
`|T^{-1/2} a c| ≤ √(2 / t₀) e^{-θ d(a, c)}`. -/
theorem abs_inv_smul_one_add_apply_le_and_abs_cfc_inv_sqrt_apply_le (ht₀ : 0 < t₀)
    (hT : (T - t₀ • 1).PosSemidef) (hd0 : ∀ a, d a a = 0) (hdsymm : ∀ a b, d a b = d b a)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c + φ) (hg : 0 < g)
    (hTd : ∀ a b, |T a b| ≤ C * exp (-(g * d a b)))
    (hS : ∀ a, exp (g * φ / 2) * ∑ b, (d a b + φ) * exp (-(g * d a b / 2)) ≤ S)
    (hCS : 0 ≤ C * S) (a c : ι) :
    (∀ x, 0 ≤ x → |(x • 1 + T)⁻¹ a c| ≤
      (t₀ / 2 + x)⁻¹ * exp (-(min (g / 2) (t₀ / (2 * C * S)) * d a c))) ∧
    |cfc (fun t : ℝ ↦ (√t)⁻¹) T a c| ≤
      √(2 / t₀) * exp (-(min (g / 2) (t₀ / (2 * C * S)) * d a c)) := by
  obtain ⟨h0, hg2, hθS⟩ := min_mul_le_of_nonneg ht₀ hg hCS
  exact ⟨fun x hx ↦ abs_inv_smul_one_add_apply_le_of_defect ht₀ hT hd0 hdsymm hdtri hTd hS h0
    hg2 hθS hx a c, abs_cfc_inv_sqrt_apply_le_of_defect ht₀ hT hd0 hdsymm hdtri hTd hS h0 hg2
    hθS a c⟩

end Matrix
