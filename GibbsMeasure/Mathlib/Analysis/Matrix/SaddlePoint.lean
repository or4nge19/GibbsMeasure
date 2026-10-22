/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Act
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomas
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Saddle-point systems: the inverse and its decay

For `E : Matrix X X ℝ` and a constraint `C : Matrix Y X ℝ`, the saddle-point (bordered) problem
`C x = B`, `E x - Cᵀ μ = ρ` is solved through the saddle form `M = E + Cᵀ C` (`saddleForm`) and
the propagator of the constraint `S = C M⁻¹ Cᵀ` (`saddlePropagator`): with the minimiser
`H = M⁻¹ Cᵀ S⁻¹`, the Green's function `G = M⁻¹ - H C M⁻¹` and the multipliers `Λ = S⁻¹ - 1`,
`G' = -S⁻¹ C M⁻¹` (`saddleMinimizer`, `saddleGreen`, `saddleMultiplier`,
`saddleGreenMultiplier`), for `M` and `S` invertible,

  `C x = B ∧ E x - Cᵀ μ = ρ ↔ x = H B + G ρ ∧ μ = Λ B + G' ρ`

for vectors with values in any real vector space (`saddle_iff`; the right inverse
`C H = 1`, `C G = 0`, `E H - Cᵀ Λ = 0`, `E G - Cᵀ G' = 1` and the left inverse `H C + G E = 1`,
`G Cᵀ = 0`, `G' Cᵀ = -1`, `G' E + Λ C = 0`). For `E = Dᵀ D` this is the constrained minimiser
of `‖D x‖²` on `{C x = B}` (`H = constrainedMinimizer M⁻¹ C`).

**Lower bound of the propagator** (`inv_mul_dotProduct_le_dotProduct_saddlePropagator_mulVec`).
For symmetric `E`, a coercive saddle form `γ ‖v‖² ≤ ⟨v, M v⟩ ≤ m ‖v‖²` and a right inverse `R` of
the constraint with `‖R w‖² ≤ r ‖w‖²`, `(m r)⁻¹ ‖w‖² ≤ ⟨w, S w⟩`, by Cauchy–Schwarz for the form of
`M` (`sq_dotProduct_mulVec_le`).

**Decay, uniformly in the number of indices** (`exists_abs_saddle_apply_le`). With positions in a
pseudometric space, if `M` is coercive with constant `γ`, `S` bounded below by `σ`, the kernels
of `M` and `C` are at most `c e^{-δ d}`, and the exponential sums of the positions are bounded by
given functions `κX`, `κY` of the rate, then the kernels of `H`, `G`, `Λ`, `G'` are at most
`K e^{-ε d}` with `K`, `ε` depending on `γ, σ, c, δ, κX, κY` only. The proof is the Combes–Thomas
estimate for `M` and `S` (`abs_inv_apply_le_of_mul_dotProduct_le`, from
`Matrix.norm_inv_add_smul_one_apply_le_of_norm_apply_le`) and the composition of decaying kernels
(`abs_mul_apply_le_of_exp`).
-/

@[expose] public section

open Finset

universe u

namespace Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-! ### The inverse of the bordered matrix -/

section Algebra

variable (E : Matrix X X ℝ) (C : Matrix Y X ℝ)

/-- **The saddle form** `M = E + Cᵀ C` of the problem `C x = B`, `E x - Cᵀ μ = ρ`. -/
def saddleForm : Matrix X X ℝ :=
  E + Cᵀ * C

/-- **The propagator of the constraint** `S = C M⁻¹ Cᵀ`. -/
noncomputable def saddlePropagator : Matrix Y Y ℝ :=
  C * (saddleForm E C)⁻¹ * Cᵀ

/-- **The minimiser** `H = M⁻¹ Cᵀ S⁻¹`: `B ↦ x` for `ρ = 0`. -/
noncomputable def saddleMinimizer : Matrix X Y ℝ :=
  (saddleForm E C)⁻¹ * Cᵀ * (saddlePropagator E C)⁻¹

/-- **The Green's function** `G = M⁻¹ - H C M⁻¹`: `ρ ↦ x` for `B = 0`. -/
noncomputable def saddleGreen : Matrix X X ℝ :=
  (saddleForm E C)⁻¹ - saddleMinimizer E C * C * (saddleForm E C)⁻¹

/-- **The multiplier of the minimiser** `Λ = S⁻¹ - 1`: `B ↦ μ` for `ρ = 0`. -/
noncomputable def saddleMultiplier : Matrix Y Y ℝ :=
  (saddlePropagator E C)⁻¹ - 1

/-- **The multiplier of the Green's function** `G' = -S⁻¹ C M⁻¹`: `ρ ↦ μ` for `B = 0`. -/
noncomputable def saddleGreenMultiplier : Matrix Y X ℝ :=
  -((saddlePropagator E C)⁻¹ * C * (saddleForm E C)⁻¹)

variable {E C}

omit [DecidableEq X] in
theorem dotProduct_self_nonneg' (v : X → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

theorem isUnit_det_of_mul_dotProduct_le {A : Matrix X X ℝ} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) : IsUnit A.det := by
  refine isUnit_iff_ne_zero.2 fun hA ↦ ?_
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hA
  have h1 := h v
  rw [hAv, dotProduct_zero] at h1
  have h2 : v ⬝ᵥ v = 0 := le_antisymm (by nlinarith [dotProduct_self_nonneg' v])
    (dotProduct_self_nonneg' v)
  exact hv (dotProduct_self_eq_zero.1 h2)

omit [DecidableEq X] [DecidableEq Y] in
theorem mul_eq_saddleForm_mul_sub {Z : Type*} (F : Matrix X Z ℝ) :
    E * F = saddleForm E C * F - Cᵀ * (C * F) := by
  rw [saddleForm, Matrix.add_mul, Matrix.mul_assoc]
  abel

omit [DecidableEq X] [DecidableEq Y] in
theorem mul_eq_mul_saddleForm_sub {Z : Type*} (F : Matrix Z X ℝ) :
    F * E = F * saddleForm E C - F * Cᵀ * C := by
  rw [saddleForm, Matrix.mul_add, Matrix.mul_assoc]
  abel

variable (hM : IsUnit (saddleForm E C).det) (hS : IsUnit (saddlePropagator E C).det)
include hM hS

omit hM in
theorem mul_saddleMinimizer : C * saddleMinimizer E C = 1 := by
  rw [saddleMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← saddlePropagator,
    mul_nonsing_inv _ hS]

omit hS in
theorem saddleForm_mul_saddleMinimizer :
    saddleForm E C * saddleMinimizer E C = Cᵀ * (saddlePropagator E C)⁻¹ := by
  rw [saddleMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hM,
    Matrix.one_mul]

omit hM in
theorem mul_saddleGreen : C * saddleGreen E C = 0 := by
  rw [saddleGreen, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_saddleMinimizer hS, Matrix.one_mul, sub_self]

omit hM in
theorem saddleGreen_mul_transpose : saddleGreen E C * Cᵀ = 0 := by
  have h : saddleMinimizer E C * C * (saddleForm E C)⁻¹ * Cᵀ =
      saddleMinimizer E C * saddlePropagator E C := by
    simp only [saddlePropagator, Matrix.mul_assoc]
  rw [saddleGreen, Matrix.sub_mul, h, saddleMinimizer,
    Matrix.mul_assoc _ _ (saddlePropagator E C), nonsing_inv_mul _ hS, Matrix.mul_one, sub_self]

theorem saddle_mul_saddleMinimizer_sub :
    E * saddleMinimizer E C - Cᵀ * saddleMultiplier E C = 0 := by
  rw [mul_eq_saddleForm_mul_sub (C := C) (saddleMinimizer E C),
    saddleForm_mul_saddleMinimizer hM, mul_saddleMinimizer hS,
    saddleMultiplier, Matrix.mul_sub, Matrix.mul_one]
  abel

theorem saddle_mul_saddleGreen_sub :
    E * saddleGreen E C - Cᵀ * saddleGreenMultiplier E C = 1 := by
  have h₁ : saddleForm E C * saddleGreen E C =
      1 - Cᵀ * ((saddlePropagator E C)⁻¹ * C * (saddleForm E C)⁻¹) := by
    rw [saddleGreen, Matrix.mul_sub, mul_nonsing_inv _ hM, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, saddleForm_mul_saddleMinimizer hM]
    simp only [Matrix.mul_assoc]
  rw [mul_eq_saddleForm_mul_sub (C := C) (saddleGreen E C), h₁, mul_saddleGreen hS,
    Matrix.mul_zero, sub_zero,
    saddleGreenMultiplier, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]

theorem saddleMinimizer_mul_add_saddleGreen_mul :
    saddleMinimizer E C * C + saddleGreen E C * E = 1 := by
  have hGM : saddleGreen E C * saddleForm E C = 1 - saddleMinimizer E C * C := by
    rw [saddleGreen, Matrix.sub_mul, nonsing_inv_mul _ hM, Matrix.mul_assoc,
      nonsing_inv_mul _ hM, Matrix.mul_one]
  rw [mul_eq_mul_saddleForm_sub (C := C) (saddleGreen E C), hGM, saddleGreen_mul_transpose hS,
    Matrix.zero_mul,
    sub_zero]
  abel

omit hM in
theorem saddleGreenMultiplier_mul_transpose : saddleGreenMultiplier E C * Cᵀ = -1 := by
  rw [saddleGreenMultiplier, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc C, ← saddlePropagator, nonsing_inv_mul _ hS]

theorem saddleGreenMultiplier_mul_add_saddleMultiplier_mul :
    saddleGreenMultiplier E C * E + saddleMultiplier E C * C = 0 := by
  have h₁ : saddleGreenMultiplier E C * saddleForm E C = -((saddlePropagator E C)⁻¹ * C) := by
    rw [saddleGreenMultiplier, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ hM,
      Matrix.mul_one]
  rw [mul_eq_mul_saddleForm_sub (C := C) (saddleGreenMultiplier E C), h₁,
    saddleGreenMultiplier_mul_transpose hS,
    saddleMultiplier, Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul]
  abel

/-- **The saddle-point problem with values in a real module**: `C x = B ∧ E x - Cᵀ μ = ρ` if and
only if `x = H B + G ρ` and `μ = Λ B + G' ρ`. -/
theorem saddle_iff {A : Type*} [AddCommGroup A] [Module ℝ A] {B : Y → A} {ρ : X → A}
    {x : X → A} {μ : Y → A} :
    matrixAct C x = B ∧ matrixAct E x - matrixAct Cᵀ μ = ρ ↔
      x = matrixAct (saddleMinimizer E C) B + matrixAct (saddleGreen E C) ρ ∧
        μ = matrixAct (saddleMultiplier E C) B + matrixAct (saddleGreenMultiplier E C) ρ := by
  constructor
  · rintro ⟨hC, hE⟩
    have hE' : matrixAct E x = ρ + matrixAct Cᵀ μ := by rw [← hE, sub_add_cancel]
    have ex := congrArg (matrixAct · x) (saddleMinimizer_mul_add_saddleGreen_mul hM hS)
    simp only [add_matrixAct, matrixAct_mul (saddleMinimizer E C),
      matrixAct_mul (saddleGreen E C), one_matrixAct, hC, hE', matrixAct_add] at ex
    rw [← matrixAct_mul, saddleGreen_mul_transpose hS, zero_matrixAct, add_zero] at ex
    have eμ := congrArg (matrixAct · μ) (saddleGreenMultiplier_mul_transpose (E := E) hS)
    simp only [matrixAct_mul (saddleGreenMultiplier E C), neg_matrixAct, one_matrixAct] at eμ
    have e₀ := congrArg (matrixAct · x)
      (saddleGreenMultiplier_mul_add_saddleMultiplier_mul hM hS)
    simp only [add_matrixAct, matrixAct_mul (saddleGreenMultiplier E C),
      matrixAct_mul (saddleMultiplier E C), hC, hE', zero_matrixAct, matrixAct_add] at e₀
    rw [eμ] at e₀
    refine ⟨ex.symm, ?_⟩
    rw [← sub_eq_zero, ← neg_eq_zero, ← e₀]
    abel
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [matrixAct_add, ← matrixAct_mul, ← matrixAct_mul, mul_saddleMinimizer hS,
        mul_saddleGreen hS, one_matrixAct, zero_matrixAct, add_zero]
    · have e₁ := congrArg (matrixAct · B) (saddle_mul_saddleMinimizer_sub hM hS)
      have e₂ := congrArg (matrixAct · ρ) (saddle_mul_saddleGreen_sub hM hS)
      simp only [sub_matrixAct, matrixAct_mul E, matrixAct_mul Cᵀ, zero_matrixAct,
        one_matrixAct] at e₁ e₂
      rw [matrixAct_add, matrixAct_add]
      calc _ = (matrixAct E (matrixAct (saddleMinimizer E C) B) -
            matrixAct Cᵀ (matrixAct (saddleMultiplier E C) B)) +
          (matrixAct E (matrixAct (saddleGreen E C) ρ) -
            matrixAct Cᵀ (matrixAct (saddleGreenMultiplier E C) ρ)) := by abel
        _ = ρ := by rw [e₁, e₂, zero_add]

end Algebra

/-! ### Bounds on the propagator -/

section Bounds

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem saddleForm_transpose {E : Matrix X X ℝ} (hE : Eᵀ = E) (C : Matrix Y X ℝ) :
    (saddleForm E C)ᵀ = saddleForm E C := by
  rw [saddleForm, transpose_add, hE, transpose_mul, transpose_transpose]

omit [DecidableEq X] in
/-- **Cauchy–Schwarz for a symmetric form with nonnegative diagonal.** -/
theorem sq_dotProduct_mulVec_le {M : Matrix X X ℝ} (hM : Mᵀ = M)
    (hpos : ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v)) (a z : X → ℝ) :
    (a ⬝ᵥ (M *ᵥ z)) ^ 2 ≤ (a ⬝ᵥ (M *ᵥ a)) * (z ⬝ᵥ (M *ᵥ z)) := by
  have hsym : z ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have h := discrim_le_zero (K := ℝ) (a := z ⬝ᵥ (M *ᵥ z)) (b := -2 * (a ⬝ᵥ (M *ᵥ z)))
    (c := a ⬝ᵥ (M *ᵥ a)) fun t ↦ by
      have := hpos (a - t • z)
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hsym] at this
      nlinarith
  rw [discrim] at h
  nlinarith

/-- **The propagator of the constraint is bounded below** by `(m r)⁻¹`, for a symmetric `E`, a
coercive saddle form bounded above by `m`, and a right inverse `R` of the constraint with
`‖R w‖² ≤ r ‖w‖²`. -/
theorem inv_mul_dotProduct_le_dotProduct_saddlePropagator_mulVec {E : Matrix X X ℝ}
    {C : Matrix Y X ℝ} {R : Matrix X Y ℝ} (hR : C * R = 1) (hE : Eᵀ = E) {γ m r : ℝ}
    (hγ : 0 < γ) (hcoer : ∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (saddleForm E C *ᵥ v))
    (hm : ∀ v, v ⬝ᵥ (saddleForm E C *ᵥ v) ≤ m * (v ⬝ᵥ v))
    (hr : ∀ w, (R *ᵥ w) ⬝ᵥ (R *ᵥ w) ≤ r * (w ⬝ᵥ w)) (hmr : 0 < m * r) (w : Y → ℝ) :
    (m * r)⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (saddlePropagator E C *ᵥ w) := by
  set M := saddleForm E C
  have hMu := isUnit_det_of_mul_dotProduct_le hγ hcoer
  have hMs : Mᵀ = M := saddleForm_transpose hE C
  have hpos : ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v) := fun v ↦
    le_trans (mul_nonneg hγ.le (dotProduct_self_nonneg' v)) (hcoer v)
  set a := M⁻¹ *ᵥ (Cᵀ *ᵥ w)
  set z := R *ᵥ w
  have hMa : M *ᵥ a = Cᵀ *ᵥ w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
  have hS : w ⬝ᵥ (saddlePropagator E C *ᵥ w) = a ⬝ᵥ (M *ᵥ a) := by
    rw [hMa, dotProduct_comm a, saddlePropagator, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose]
  have haz : a ⬝ᵥ (M *ᵥ z) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, hMa, mulVec_transpose, ← dotProduct_mulVec,
      mulVec_mulVec, hR, one_mulVec]
  have hzz : z ⬝ᵥ (M *ᵥ z) ≤ m * r * (w ⬝ᵥ w) := by
    have h1 := hm z
    have h2 := hr w
    have hz0 := dotProduct_self_nonneg' z
    rcases hz0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h1
      nlinarith [dotProduct_self_nonneg' w]
    · have hm0 : 0 ≤ m := by nlinarith [hpos z]
      nlinarith
  have hcs := sq_dotProduct_mulVec_le hMs hpos a z
  rw [haz, ← hS] at hcs
  have hww := dotProduct_self_nonneg' w
  have hSw : 0 ≤ w ⬝ᵥ (saddlePropagator E C *ᵥ w) := by rw [hS]; exact hpos a
  rcases hww.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hSw
  · rw [inv_mul_le_iff₀ hmr]
    have : (w ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ (saddlePropagator E C *ᵥ w) * (m * r * (w ⬝ᵥ w)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hzz hSw)
    nlinarith

end Bounds

/-! ### Exponential decay, uniformly in the number of indices -/

section Decay

variable {T : Type*} [PseudoMetricSpace T]

omit [Fintype Y] [DecidableEq Y] in
/-- **Combes–Thomas for a coercive matrix with positions**: `γ ‖v‖² ≤ ⟨v, A v⟩`,
`|A x x'| ≤ c e^{-δ d(p x, p x')}` and `∑_{x'} e^{-(δ / 4) d(p x, p x')} ≤ κ` give
`|A⁻¹ x x'| ≤ 2 γ⁻¹ e^{-ε d(p x, p x')}`, `ε = min (δ / 2) (γ δ / (8 (c κ + 1)))`. -/
theorem abs_inv_apply_le_of_mul_dotProduct_le (p : X → T) {A : Matrix X X ℝ} {γ c δ κ : ℝ}
    (hγ : 0 < γ) (hc : 0 ≤ c) (hδ : 0 < δ) (hcoer : ∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hA : ∀ x x', |A x x'| ≤ c * Real.exp (-(δ * dist (p x) (p x'))))
    (hκ : ∀ x, ∑ x', Real.exp (-(δ / 4 * dist (p x) (p x'))) ≤ κ) (x x' : X) :
    |A⁻¹ x x'| ≤ 2 * γ⁻¹ *
      Real.exp (-(min (δ / 2) (γ * δ / (8 * (c * κ + 1))) * dist (p x) (p x'))) := by
  let _ : PseudoMetricSpace X := PseudoMetricSpace.induced p ‹_›
  have hκ0 : 0 ≤ κ := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ x)
  set ε := min (δ / 2) (γ * δ / (8 * (c * κ + 1)))
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεγ : 4 * ε * c * κ / δ ≤ γ / 2 := by
    have h1 : ε ≤ γ * δ / (8 * (c * κ + 1)) := min_le_right _ _
    have h2 : 0 ≤ c * κ := by positivity
    rw [div_le_iff₀ hδ]
    calc 4 * ε * c * κ = 4 * (c * κ) * ε := by ring
      _ ≤ 4 * (c * κ) * (γ * δ / (8 * (c * κ + 1))) := by gcongr
      _ ≤ γ / 2 * δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [mul_pos hγ hδ]
  have h := norm_inv_add_smul_one_apply_le_of_norm_apply_le (𝕜 := ℝ)
    (posSemidef_add_conjTranspose_sub_of_mul_dotProduct_le hcoer) hγ hc hδ
    (fun x x' ↦ by rw [Real.norm_eq_abs]; exact hA x x') hκ hε.le (min_le_left _ _) hεγ le_rfl
    x x'
  simp only [RCLike.ofReal_zero, zero_smul, add_zero, Real.norm_eq_abs, add_zero] at h
  exact h

/-- **Composition of decaying kernels**, in absolute values. -/
theorem abs_mul_apply_le_of_exp {I J K : Type*} [Fintype J] (p : I → T) (q : J → T)
    (r : K → T) {F : Matrix I J ℝ} {G : Matrix J K ℝ} {a b α β κ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hF : ∀ i j, |F i j| ≤ a * Real.exp (-(α * dist (p i) (q j))))
    (hG : ∀ j k, |G j k| ≤ b * Real.exp (-(β * dist (q j) (r k))))
    (hκ : ∀ i, ∑ j, Real.exp (-(min α β / 2 * dist (p i) (q j))) ≤ κ) (i : I) (k : K) :
    |(F * G) i k| ≤ a * b * κ * Real.exp (-(min α β / 2 * dist (p i) (r k))) := by
  have h := norm_mul_apply_le_of_exp (𝕜 := ℝ) p q r ha hb hα hβ
    (fun i j ↦ by rw [Real.norm_eq_abs]; exact hF i j)
    (fun j k ↦ by rw [Real.norm_eq_abs]; exact hG j k) hκ i k
  rwa [Real.norm_eq_abs] at h

theorem exp_neg_mul_dist_le_of_le {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    Real.exp (-(b * d)) ≤ Real.exp (-(a * d)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- **The inverse of a saddle-point system decays exponentially, uniformly in the number of
indices.** Given `γ, σ > 0`, `c ≥ 0`, `δ > 0` and bounds `κX t`, `κY t` on the exponential sums
of the positions, there are `C ≥ 0` and `ε > 0`, depending on these only, such that for every
saddle-point system with a coercive saddle form `γ ‖v‖² ≤ ⟨v, M v⟩`, a propagator bounded below
`σ ‖w‖² ≤ ⟨w, S w⟩`, and kernels of `M` and `C` at most `c e^{-δ d}`, the minimiser `H`, the
Green's function `G` and the multipliers `Λ`, `G'` have kernels at most `C e^{-ε d}`. -/
theorem exists_abs_saddle_apply_le (γ σ c δ : ℝ) (κX κY : ℝ → ℝ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hc : 0 ≤ c) (hδ : 0 < δ) (hκX0 : ∀ t, 0 ≤ κX t) (hκY0 : ∀ t, 0 ≤ κY t) :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ {X Y T' : Type u} [Fintype X] [Fintype Y] [DecidableEq X]
      [DecidableEq Y] [PseudoMetricSpace T'] (p : X → T') (q : Y → T') (E : Matrix X X ℝ)
      (C : Matrix Y X ℝ),
      (∀ (s : T') (t : ℝ), 0 < t → ∑ x, Real.exp (-(t * dist s (p x))) ≤ κX t) →
      (∀ (s : T') (t : ℝ), 0 < t → ∑ y, Real.exp (-(t * dist s (q y))) ≤ κY t) →
      (∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (saddleForm E C *ᵥ v)) →
      (∀ w, σ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (saddlePropagator E C *ᵥ w)) →
      (∀ x x', |saddleForm E C x x'| ≤ c * Real.exp (-(δ * dist (p x) (p x')))) →
      (∀ y x, |C y x| ≤ c * Real.exp (-(δ * dist (q y) (p x)))) →
      (∀ x y, |saddleMinimizer E C x y| ≤ K * Real.exp (-(ε * dist (p x) (q y)))) ∧
      (∀ x x', |saddleGreen E C x x'| ≤ K * Real.exp (-(ε * dist (p x) (p x')))) ∧
      (∀ y y', |saddleMultiplier E C y y'| ≤ K * Real.exp (-(ε * dist (q y) (q y')))) ∧
      (∀ y x, |saddleGreenMultiplier E C y x| ≤ K * Real.exp (-(ε * dist (q y) (p x)))) := by
  -- the rates and constants of the chain
  set ε₁ := min (δ / 2) (γ * δ / (8 * (c * κX (δ / 4) + 1)))
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (by have := hκX0 (δ / 4); positivity)
  set cM := 2 * γ⁻¹
  have hcM : 0 ≤ cM := by positivity
  set r₁ := min δ ε₁ / 2
  have hr₁ : 0 < r₁ := by simp [r₁, hδ, hε₁]
  set c₁ := c * cM * κX r₁
  set r₂ := min r₁ δ / 2
  have hr₂ : 0 < r₂ := by simp [r₂, hδ, hr₁]
  set c₂ := c₁ * c * κX r₂
  have hc₂ : 0 ≤ c₂ := by have := hκX0 r₁; have := hκX0 r₂; positivity
  set ε₂ := min (r₂ / 2) (σ * r₂ / (8 * (c₂ * κY (r₂ / 4) + 1)))
  have hε₂ : 0 < ε₂ := lt_min (by linarith) (by have := hκY0 (r₂ / 4); positivity)
  set cS := 2 * σ⁻¹
  have hcS : 0 ≤ cS := by positivity
  set r₃ := min ε₁ δ / 2
  have hr₃ : 0 < r₃ := by simp [r₃, hδ, hε₁]
  set c₃ := cM * c * κX r₃
  have hc₃ : 0 ≤ c₃ := by have := hκX0 r₃; positivity
  set r₄ := min r₃ ε₂ / 2
  have hr₄ : 0 < r₄ := by simp [r₄, hr₃, hε₂]
  set c₄ := c₃ * cS * κY r₄
  have hc₄ : 0 ≤ c₄ := by have := hκY0 r₄; positivity
  set r₅ := min r₄ δ / 2
  have hr₅ : 0 < r₅ := by simp [r₅, hr₄, hδ]
  set c₅ := c₄ * c * κY r₅
  have hc₅ : 0 ≤ c₅ := by have := hκY0 r₅; positivity
  set r₆ := min r₅ ε₁ / 2
  have hr₆ : 0 < r₆ := by simp [r₆, hr₅, hε₁]
  set c₆ := c₅ * cM * κX r₆
  have hc₆ : 0 ≤ c₆ := by have := hκX0 r₆; positivity
  set r₈ := min ε₂ δ / 2
  have hr₈ : 0 < r₈ := by simp [r₈, hε₂, hδ]
  set c₈ := cS * c * κY r₈
  have hc₈ : 0 ≤ c₈ := by have := hκY0 r₈; positivity
  set r₉ := min r₈ ε₁ / 2
  have hr₉ : 0 < r₉ := by simp [r₉, hr₈, hε₁]
  set c₉ := c₈ * cM * κX r₉
  have hc₉ : 0 ≤ c₉ := by have := hκX0 r₉; positivity
  set ε := min (min r₄ r₆) (min ε₂ r₉)
  have hε : 0 < ε := lt_min (lt_min hr₄ hr₆) (lt_min hε₂ hr₉)
  have hr₆ε₁ : r₆ ≤ ε₁ := by
    have : min r₅ ε₁ ≤ ε₁ := min_le_right _ _
    simp only [r₆]; linarith
  refine ⟨c₄ + cM + c₆ + (cS + 1) + c₉, ε, by positivity, hε,
    fun {X Y T'} _ _ _ _ _ p q E C hκX hκY hcoer hσS hMd hCd ↦ ?_⟩
  set M := saddleForm E C
  set S := saddlePropagator E C
  have hK : ∀ k, k ≤ c₄ + cM + c₆ + (cS + 1) + c₉ → 0 ≤ k → ∀ d : ℝ, 0 ≤ d → ∀ ρ, ε ≤ ρ →
      k * Real.exp (-(ρ * d)) ≤ (c₄ + cM + c₆ + (cS + 1) + c₉) * Real.exp (-(ε * d)) :=
    fun k hk hk0 d hd ρ hρ ↦ mul_le_mul hk (exp_neg_mul_dist_le_of_le hρ hd) (by positivity)
      (by positivity)
  -- M⁻¹
  have hMi : ∀ x x', |M⁻¹ x x'| ≤ cM * Real.exp (-(ε₁ * dist (p x) (p x'))) :=
    abs_inv_apply_le_of_mul_dotProduct_le p hγ hc hδ hcoer hMd
      fun x ↦ hκX (p x) (δ / 4) (by linarith)
  have hCt : ∀ x y, |Cᵀ x y| ≤ c * Real.exp (-(δ * dist (p x) (q y))) := fun x y ↦ by
    rw [transpose_apply, dist_comm]; exact hCd y x
  -- S and S⁻¹
  have h₁ := abs_mul_apply_le_of_exp q p p (hc) hcM hδ.le hε₁.le hCd hMi
    (fun y ↦ hκX (q y) _ hr₁)
  have hc₁ : 0 ≤ c₁ := by have := hκX0 r₁; positivity
  have h₂ := abs_mul_apply_le_of_exp q p q hc₁ hc hr₁.le hδ.le h₁ hCt
    (fun y ↦ hκX (q y) _ hr₂)
  have hSi : ∀ y y', |S⁻¹ y y'| ≤ cS * Real.exp (-(ε₂ * dist (q y) (q y'))) :=
    abs_inv_apply_le_of_mul_dotProduct_le q hσ hc₂ hr₂ hσS h₂
      fun y ↦ hκY (q y) (r₂ / 4) (by linarith)
  -- H
  have h₃ := abs_mul_apply_le_of_exp p p q hcM hc hε₁.le hδ.le hMi hCt
    (fun x ↦ hκX (p x) _ hr₃)
  have h₄ := abs_mul_apply_le_of_exp p q q hc₃ hcS hr₃.le hε₂.le h₃ hSi
    (fun x ↦ hκY (p x) _ hr₄)
  -- H C M⁻¹
  have h₅ := abs_mul_apply_le_of_exp p q p hc₄ hc hr₄.le hδ.le h₄ hCd
    (fun x ↦ hκY (p x) _ hr₅)
  have h₆ := abs_mul_apply_le_of_exp p p p hc₅ hcM hr₅.le hε₁.le h₅ hMi
    (fun x ↦ hκX (p x) _ hr₆)
  -- S⁻¹ C M⁻¹
  have h₈ := abs_mul_apply_le_of_exp q q p hcS hc hε₂.le hδ.le hSi hCd
    (fun y ↦ hκY (q y) _ hr₈)
  have h₉ := abs_mul_apply_le_of_exp q p p hc₈ hcM hr₈.le hε₁.le h₈ hMi
    (fun y ↦ hκX (q y) _ hr₉)
  refine ⟨fun x y ↦ ?_, fun x x' ↦ ?_, fun y y' ↦ ?_, fun y x ↦ ?_⟩
  · refine (h₄ x y).trans (hK _ (by linarith) hc₄ _ dist_nonneg _ ?_)
    exact (min_le_left _ _).trans (min_le_left _ _)
  · have hG : saddleGreen E C x x' = M⁻¹ x x' - (saddleMinimizer E C * C * M⁻¹) x x' := by
      rw [saddleGreen, Matrix.sub_apply]
    rw [hG]
    refine (abs_sub _ _).trans ?_
    have hd := dist_nonneg (x := p x) (y := p x')
    have e1 : cM * Real.exp (-(ε₁ * dist (p x) (p x'))) ≤
        cM * Real.exp (-(ε * dist (p x) (p x'))) :=
      mul_le_mul_of_nonneg_left (exp_neg_mul_dist_le_of_le
        (((min_le_left _ _).trans (min_le_right _ _)).trans hr₆ε₁) hd) hcM
    have e2 : c₆ * Real.exp (-(r₆ * dist (p x) (p x'))) ≤
        c₆ * Real.exp (-(ε * dist (p x) (p x'))) :=
      mul_le_mul_of_nonneg_left (exp_neg_mul_dist_le_of_le
        ((min_le_left _ _).trans (min_le_right _ _)) hd) hc₆
    calc _ ≤ cM * Real.exp (-(ε₁ * dist (p x) (p x'))) +
          c₆ * Real.exp (-(r₆ * dist (p x) (p x'))) := add_le_add (hMi x x') (h₆ x x')
      _ ≤ (cM + c₆) * Real.exp (-(ε * dist (p x) (p x'))) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · rw [saddleMultiplier, Matrix.sub_apply, Matrix.one_apply]
    refine (abs_sub _ _).trans ?_
    have hd := dist_nonneg (x := q y) (y := q y')
    have e1 : cS * Real.exp (-(ε₂ * dist (q y) (q y'))) ≤
        cS * Real.exp (-(ε * dist (q y) (q y'))) :=
      mul_le_mul_of_nonneg_left (exp_neg_mul_dist_le_of_le
        ((min_le_right _ _).trans (min_le_left _ _)) hd) hcS
    have e2 : |(if y = y' then 1 else 0 : ℝ)| ≤ Real.exp (-(ε * dist (q y) (q y'))) := by
      split_ifs with h
      · rw [h, dist_self, mul_zero, neg_zero, Real.exp_zero, abs_one]
      · rw [abs_zero]; exact (Real.exp_pos _).le
    calc _ ≤ cS * Real.exp (-(ε₂ * dist (q y) (q y'))) + Real.exp (-(ε * dist (q y) (q y'))) :=
          add_le_add (hSi y y') e2
      _ ≤ (cS + 1) * Real.exp (-(ε * dist (q y) (q y'))) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · rw [saddleGreenMultiplier, Matrix.neg_apply, abs_neg]
    refine (h₉ y x).trans (hK _ (by linarith) hc₉ _ dist_nonneg _ ?_)
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- **The Schur test for decaying kernels**: `|F i j| ≤ a e^{-α d(p i, q j)}` with exponential sums
over the rows at most `κJ` and over the columns at most `κI` gives
`∑ᵢ (F v)ᵢ² ≤ a² κJ κI ∑ⱼ vⱼ²`. -/
theorem sum_sq_mulVec_le_of_abs_apply_le_exp {I J : Type*} [Fintype I] [Fintype J] (p : I → T)
    (q : J → T) {F : Matrix I J ℝ} {a α κI κJ : ℝ} (ha : 0 ≤ a)
    (hF : ∀ i j, |F i j| ≤ a * Real.exp (-(α * dist (p i) (q j))))
    (hκJ : ∀ i, ∑ j, Real.exp (-(α * dist (p i) (q j))) ≤ κJ)
    (hκI : ∀ j, ∑ i, Real.exp (-(α * dist (p i) (q j))) ≤ κI) (hκJ0 : 0 ≤ κJ) (v : J → ℝ) :
    ∑ i, (F *ᵥ v) i ^ 2 ≤ a ^ 2 * κJ * κI * ∑ j, v j ^ 2 := by
  have h := sum_norm_sq_mulVec_le_of_row_col_sum_le (𝕜 := ℝ) (A := F) (R := a * κJ)
    (C := a * κI) (by positivity)
    (fun i ↦ by
      simp only [Real.norm_eq_abs]
      calc ∑ j, |F i j| ≤ ∑ j, a * Real.exp (-(α * dist (p i) (q j))) :=
            sum_le_sum fun j _ ↦ hF i j
        _ = a * ∑ j, Real.exp (-(α * dist (p i) (q j))) := by rw [mul_sum]
        _ ≤ a * κJ := mul_le_mul_of_nonneg_left (hκJ i) ha)
    (fun j ↦ by
      simp only [Real.norm_eq_abs]
      calc ∑ i, |F i j| ≤ ∑ i, a * Real.exp (-(α * dist (p i) (q j))) :=
            sum_le_sum fun i _ ↦ hF i j
        _ = a * ∑ i, Real.exp (-(α * dist (p i) (q j))) := by rw [mul_sum]
        _ ≤ a * κI := mul_le_mul_of_nonneg_left (hκI j) ha) v
  simp only [Real.norm_eq_abs, sq_abs] at h
  calc _ ≤ a * κJ * (a * κI) * ∑ j, v j ^ 2 := h
    _ = _ := by ring

end Decay

end Matrix
