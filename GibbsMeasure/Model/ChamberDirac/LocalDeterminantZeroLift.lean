/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceSupport
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-!
# The level-zero local determinant along a common lift

FBM1's level-zero local determinant term `localDeterminantZero`
(`Ẽ₀ = ∫₁^∞ (dy / y) Tr [F₀ G_y] - i ∫₀¹ Tr [S G_y] dy`) on two index types read along one finite
index set `T` (injections `e`, `e'`): the finite-matrix step of QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison, "Determinants" at zero (l.13233–13243: the traces
`Tr[F_0 S_{0,y}(X,B)]` and `Tr[γ_5 S_{0,y}(X,B)]` use only `X`, the two period signs cancel in a
trace, and the integrals agree).

* `localDeterminantZero_eq_of_submatrix`: if `G_y`, `G'_y` are supported on `e(T) × e(T)` and
  `e'(T) × e'(T)` for every `y > 0`, and the restrictions of `F₀, S, G_y` along `e` and of
  `F₀', S', G'_y` along `e'` are the conjugates `D (·) D⁻¹` and `D' (·) D'⁻¹` of one triple
  `F, S, G_y` (`D`, `D'` units, e.g. the antiperiodic signs of two tori), the two level-zero terms
  are equal. The level-zero form of `AffineSignedPerm.localDeterminant_eq_of_submatrix`
  (`Model/AbelianGauge/Renormalization/CoverDeterminant`), from the trace identity
  `Matrix.trace_mul_eq_of_submatrix`; the small-`y` integral is compared off `y = 0`.
* `localDeterminantZero_eq_of_submatrix_witness`: the hypotheses hold between a `1 × 1` triple
  and a `2 × 2` triple whose entries off the lift are arbitrary.

Searched (pin `d13f23b7`): Mathlib has `Matrix.trace_units_conj` and `Matrix.trace_mul_comm`, and
nothing on this model object; on the carrier `localDeterminantZero_submatrix` (one index type,
an equivalence) and `localDeterminantZero_conj` (one index type).

Not here: the restrictions at the chamber data of the step.
-/

@[expose] public section

open Matrix Complex MeasureTheory Set Function

namespace AffineSignedPerm

section Lift

variable {V V' T : Type*} [Fintype V] [Fintype V'] [Fintype T] [DecidableEq T]

/-- **The level-zero terms agree along a common lift** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13233–13243 at zero): if for every `y > 0` the resolvent families
`G_y`, `G'_y` are supported on `e(T) × e(T)`, `e'(T) × e'(T)`, and the restrictions of `F₀`, `S`,
`G_y` along `e` and of `F₀'`, `S'`, `G'_y` along `e'` are the conjugates `D (·) D⁻¹` and
`D' (·) D'⁻¹` of one triple `F, S_c, G_y` (`e`, `e'` injective, `D`, `D'` units), then
`localDeterminantZero F₀ S G = localDeterminantZero F₀' S' G'`: both traces are traces over `T`
(`Matrix.trace_mul_eq_of_submatrix`), equal on `(1, ∞)` and on `(0, 1]`. -/
theorem localDeterminantZero_eq_of_submatrix {e : T → V} {e' : T → V'} (he : Injective e)
    (he' : Injective e') {F S : Matrix V V ℂ} {G : ℝ → Matrix V V ℂ} {F' S' : Matrix V' V' ℂ}
    {G' : ℝ → Matrix V' V' ℂ} (Fc Sc : Matrix T T ℂ) (Gc : ℝ → Matrix T T ℂ)
    (D D' : (Matrix T T ℂ)ˣ)
    (hsupp : ∀ y > 0, ∀ a b, G y a b ≠ 0 → a ∈ range e ∧ b ∈ range e)
    (hsupp' : ∀ y > 0, ∀ a b, G' y a b ≠ 0 → a ∈ range e' ∧ b ∈ range e')
    (hF : F.submatrix e e = (D : Matrix T T ℂ) * Fc * (↑D⁻¹ : Matrix T T ℂ))
    (hF' : F'.submatrix e' e' = (D' : Matrix T T ℂ) * Fc * (↑D'⁻¹ : Matrix T T ℂ))
    (hS : S.submatrix e e = (D : Matrix T T ℂ) * Sc * (↑D⁻¹ : Matrix T T ℂ))
    (hS' : S'.submatrix e' e' = (D' : Matrix T T ℂ) * Sc * (↑D'⁻¹ : Matrix T T ℂ))
    (hG : ∀ y > 0, (G y).submatrix e e = (D : Matrix T T ℂ) * Gc y * (↑D⁻¹ : Matrix T T ℂ))
    (hG' : ∀ y > 0, (G' y).submatrix e' e' =
      (D' : Matrix T T ℂ) * Gc y * (↑D'⁻¹ : Matrix T T ℂ)) :
    localDeterminantZero F S G = localDeterminantZero F' S' G' := by
  have htr : ∀ y > 0, ∀ {W : Matrix V V ℂ} {W' : Matrix V' V' ℂ} {Wc : Matrix T T ℂ},
      W.submatrix e e = (D : Matrix T T ℂ) * Wc * (↑D⁻¹ : Matrix T T ℂ) →
      W'.submatrix e' e' = (D' : Matrix T T ℂ) * Wc * (↑D'⁻¹ : Matrix T T ℂ) →
      (W * G y).trace = (W' * G' y).trace := fun y hy W W' Wc hW hW' ↦ by
    rw [trace_mul_comm W, trace_mul_comm W']
    exact trace_mul_eq_of_submatrix he he' D D' (hsupp y hy) (hsupp' y hy) (hG y hy) hW
      (hG' y hy) hW'
  unfold localDeterminantZero
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [htr y (one_pos.trans (Set.mem_Ioi.1 hy)) hF hF']
  · congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hy
    exact htr y hy.1 hS hS'

/-- **Witness of `localDeterminantZero_eq_of_submatrix`**: its hypotheses hold between the `1 × 1`
triple `(a), (b), (g y)` and a `2 × 2` triple with the same `(0, 0)` entries, arbitrary entries
`c`, `d` off the lift of `Fin 1` at `0`, and the resolvent supported at `(0, 0)`; so the two
level-zero terms are equal (`D = D' = 1`). -/
theorem localDeterminantZero_eq_of_submatrix_witness (a b c d : ℂ) (g : ℝ → ℂ) :
    localDeterminantZero !![a] !![b] (fun y ↦ !![g y]) =
      localDeterminantZero !![a, c; d, c] !![b, d; c, d] (fun y ↦ !![g y, 0; 0, 0]) := by
  refine localDeterminantZero_eq_of_submatrix (e := id) (e' := fun _ : Fin 1 ↦ (0 : Fin 2))
    injective_id (fun _ _ _ ↦ Subsingleton.elim _ _) !![a] !![b] (fun y ↦ !![g y]) 1 1
    (fun _ _ i j _ ↦ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩) ?_ (by simp) ?_ (by simp) ?_ (fun _ _ ↦ by simp)
    fun _ _ ↦ ?_
  · intro y _ i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · ext i j
    fin_cases i
    fin_cases j
    simp

end Lift

end AffineSignedPerm
