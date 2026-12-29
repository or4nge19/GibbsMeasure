/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PrimitiveRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity
public import GibbsMeasure.Mathlib.Analysis.Matrix.RowSum

/-!
# The field map `H_k^#` and the shift `J_k^#`

NLM1 §5.2 (proof of Proposition 5.4) substitutes `ψ^# ↦ ψ^# + t J_k^# Ψ` in the activity, with
`H_k^#(s'', B) Φ = (H_k Φ, δ_{α,B} H_k Φ)` (the ordinary rows and the Hölder rows of the field map)
and `J_k^#(s'', B, Z) = H_k^#(s'', B + Z) - H_k^#(s'', B)`. The rows of `H_k^#` at the legs are the
columns of the evaluation matrix `evalMatrix H δ_U` of the old generators
(`AffineSignedPerm.evalMatrix`, `δ_U = Matrix.holderQuotient fst snd D U`).

* `evalMatrix_holderQuotient_apply_inr`, `differentiableOn_evalMatrix_holderQuotient_apply`: the
  Hölder columns are `δ_U H`; the entries of `evalMatrix H(t) δ_{U(t)}` are holomorphic.
* `sum_norm_evalMatrix_holderQuotient_sub_le` (`|J_k^#|_{1,∞} ≤ 16 C_w e^{3/4 - 9ε/2}`): for `H(t)`,
  `U(t)`
  holomorphic on the disc `|t| < r₁` (`contourRadius₁`) with ordinary and short-pair rows at most
  `C_w`, and long pairs (`1 ≤ D`, `|U| ≤ 3`), the rows of `H^#(1) - H^#(0)` are at most
  `16 C_w e^{3/4 - 9ε/2}` (`Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul`,
  `sum_norm_sharp_sub_le_contourRadius₁`), in rows of the transpose.
* `sum_norm_evalMatrix_one_kronecker_conj_le`, `sum_norm_evalMatrix_one_kronecker_conj_sub_le`
  (the barred rows, "the monomial matrices `𝖢^{±1}` preserve row norms"): conjugating the fields
  by `1 ⊗ W'`, `1 ⊗ W` with rows at most `1` keeps the row bounds of `H^#` and `J^#`
  (`Matrix.holderQuotient_mul_one_kronecker`: the Hölder quotient commutes with the spin action;
  `transpose_evalMatrix_one_kronecker_mul_mul`).
* `Matrix.sum_norm_fromBlocks_zero_zero_zero_le`, `Matrix.isLeft_of_fromBlocks_zero_zero_zero`:
  the shift on the generators `FirstLeg = (B₁ × s) ⊕ ActivityLeg` is `fromBlocks 0 0 J 0` (rows at
  the activity legs, columns at the unit labels), `J = (evalMatrix H(1) δ - evalMatrix H(0) δ)ᵀ`.
* `AffineSignedPerm.sum_norm_transpose_evalMatrix_mul_diagonal_le`,
  `AffineSignedPerm.sum_norm_evalMatrix_mul_diagonal_sub_le` (the source frame, rs104 (26)): column
  phases `R = diag(d)`, `‖d‖ ≤ ρ`, scale the evaluated rows by `ρ`; the Cauchy estimate of
  `H(t) R(t)` in a moving frame gives `16 ρ C_w e^{3/4 - 9ε/2}` from rows `4 C_w` of `H(t)`
  (`J ≠ Ĵ R` since `R_{B+Z} ≠ R_B`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2 (`H_k^#`, `J_k^#`) and §5.3
  (eq:rgnl-M-bound through eq:rgnl-W-bound).
-/

@[expose] public section

noncomputable section

open Finset Matrix Metric
open scoped Kronecker

namespace Matrix

variable {l m n o : Type*} {α : Type*} [NormedAddCommGroup α]

/-- The rows of `fromBlocks 0 0 J 0` are the rows of `J` and zero. -/
theorem sum_norm_fromBlocks_zero_zero_zero_le [Fintype l] [Fintype m] (J : Matrix o l α)
    {c : ℝ} (hc : 0 ≤ c) (hJ : ∀ i, ∑ j, ‖J i j‖ ≤ c) (i : n ⊕ o) :
    ∑ j : l ⊕ m, ‖fromBlocks (0 : Matrix n l α) (0 : Matrix n m α) J 0 i j‖ ≤ c := by
  rcases i with i | i
  · simpa using hc
  · simpa using hJ i

/-- The columns of `fromBlocks 0 0 J 0` that carry an entry are on the left. -/
theorem isLeft_of_fromBlocks_zero_zero_zero (J : Matrix o l α) {i : n ⊕ o} {j : l ⊕ m}
    (h : fromBlocks (0 : Matrix n l α) (0 : Matrix n m α) J 0 i j ≠ 0) : j.isLeft := by
  rcases i with i | i <;> rcases j with j | j <;> simp_all

/-- **The spin action commutes with the Hölder quotient** (scalar phases):
`δ_U (1 ⊗ W) = (1 ⊗ W) δ_U`. -/
theorem holderQuotient_mul_one_kronecker {Q V s 𝕜 : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] [RCLike 𝕜] (fst snd : Q → V)
    (D : Q → ℝ) (U : Q → 𝕜) (W : Matrix s s 𝕜) :
    holderQuotient (s := s) fst snd D U * ((1 : Matrix V V 𝕜) ⊗ₖ W) =
      ((1 : Matrix Q Q 𝕜) ⊗ₖ W) * holderQuotient (s := s) fst snd D U := by
  ext ⟨q, σ⟩ ⟨x, τ⟩
  rw [holderQuotient_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    sum_eq_single q (fun q' _ hq' ↦ sum_eq_zero fun σ' _ ↦ by
      simp [Ne.symm hq']) (by simp),
    sum_eq_single τ (fun σ' _ hσ' ↦ by
      simp [holderQuotient_apply_of_scalar, Ne.symm hσ']) (by simp)]
  simp only [kronecker_apply, one_apply_eq, one_mul, holderQuotient_apply_of_scalar,
    Matrix.one_apply, Prod.mk.injEq, and_true]
  simp only [eq_comm (a := x)]
  split_ifs <;> ring

/-- The rows of `1 ⊗ W` are the rows of `W`. -/
theorem sum_norm_one_kronecker_apply {V s 𝕜 : Type*} [Fintype V] [DecidableEq V] [Fintype s]
    [NormedRing 𝕜] (W : Matrix s s 𝕜) (i : V × s) :
    ∑ j, ‖((1 : Matrix V V 𝕜) ⊗ₖ W) i j‖ = ∑ τ, ‖W i.2 τ‖ := by
  rw [Fintype.sum_prod_type, sum_eq_single i.1 (fun y _ hy ↦ by
    simp [Ne.symm hy]) (by simp)]
  simp

/-- **Row norms under block-diagonal conjugation**: if the rows of `A`, `B`, `P` are at most `1`,
the rows of `fromBlocks A 0 0 B * X * P` are at most the bound `c` of the rows of `X`. -/
theorem sum_norm_fromBlocks_mul_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {R : Type*} [NormedRing R] (A : Matrix l l R) (B : Matrix m m R) (X : Matrix (l ⊕ m) n R)
    (P : Matrix n n R) {c : ℝ} (hA : ∀ i, ∑ j, ‖A i j‖ ≤ 1) (hB : ∀ i, ∑ j, ‖B i j‖ ≤ 1)
    (hP : ∀ i, ∑ j, ‖P i j‖ ≤ 1) (hX : ∀ i, ∑ j, ‖X i j‖ ≤ c) (i : l ⊕ m) :
    ∑ j, ‖(fromBlocks A 0 0 B * X * P) i j‖ ≤ c := by
  have hc : 0 ≤ c := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hX i)
  have hD : ∑ j, ‖fromBlocks A 0 0 B i j‖ ≤ 1 := by
    rcases i with i | i <;> simpa [Fintype.sum_sum_type] using by first | exact hA i | exact hB i
  refine (sum_norm_mul_apply_le_of_row_sum_le _ P hP i).trans ?_
  rw [mul_one]
  exact (sum_norm_mul_apply_le_of_row_sum_le _ X hX i).trans
    ((mul_le_mul_of_nonneg_right hD hc).trans_eq (one_mul c))

end Matrix

namespace AbelianGauge

open AffineSignedPerm

section Sharp

variable {V Q s K : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

/-- The Hölder column of the evaluation matrix is the Hölder quotient of the field map. -/
theorem evalMatrix_holderQuotient_apply_inr (fst snd : Q → V) (D : Q → ℝ) (U : Q → ℂ)
    (H : Matrix (V × s) K ℂ) (j : K) (q : Q × s) :
    evalMatrix H (holderQuotient (s := s) fst snd D U) j (Sum.inr q) =
      (holderQuotient (s := s) fst snd D U * H) q j :=
  rfl

/-- The entries of `evalMatrix H(t) δ_{U(t)}` are holomorphic where those of `H(t)` and the phases
are. -/
theorem differentiableOn_evalMatrix_holderQuotient_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fst snd : Q → V} {D : Q → ℝ} {U : E → Q → ℂ} {H : E → Matrix (V × s) K ℂ}
    {S : Set E}
    (hU : ∀ q, DifferentiableOn ℂ (fun t ↦ U t q) S)
    (hH : ∀ i j, DifferentiableOn ℂ (fun t ↦ H t i j) S) (j : K) (i : (V × s) ⊕ (Q × s)) :
    DifferentiableOn ℂ
      (fun t ↦ evalMatrix (H t) (holderQuotient (s := s) fst snd D (U t)) j i) S := by
  rcases i with a | q
  · simpa only [evalMatrix_apply_inl] using hH a j
  · simp only [evalMatrix_holderQuotient_apply_inr, holderQuotient_mul_apply, div_eq_mul_inv]
    exact (((hU q.1).mul (hH _ j)).sub (hH _ j)).mul_const _

variable [Fintype K]

/-- **NLM1's bound on `J_k^#`** (`|J_k^#|_{1,∞} ≤ 16 C_w e^{3/4 - 9ε/2}`, §5.3): on the disc
`|t| < r₁ = ½ e^{-3/4 + 9ε/2}`, `1 < r₁`, let `H(t)` and the phases `U(t)` be holomorphic, the
ordinary rows of `H(t)` and the short-pair Hölder rows of `δ_{U(t)} H(t)` at most `C_w`, and the
long pairs have `1 ≤ D`, `|U(t)| ≤ 3`. Then `J^# = (evalMatrix H(1) δ_{U(1)} -
evalMatrix H(0) δ_{U(0)})ᵀ` has rows at most `16 C_w e^{3/4 - 9ε/2}`. -/
theorem sum_norm_evalMatrix_holderQuotient_sub_le {fst snd : Q → V} {D : Q → ℝ}
    {U : ℂ → Q → ℂ} {H : ℂ → Matrix (V × s) K ℂ} (short : Q → Prop) {e ε C : ℝ} (he : 0 < e)
    (hr : 1 < contourRadius₁ e ε)
    (hU : ∀ q, DifferentiableOn ℂ (fun t ↦ U t q) (ball 0 (contourRadius₁ e ε)))
    (hH : ∀ i j, DifferentiableOn ℂ (fun t ↦ H t i j) (ball 0 (contourRadius₁ e ε)))
    (hrow : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ a, ∑ j, ‖H t a j‖ ≤ C)
    (hshort : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ q : Q × s, short q.1 →
      ∑ j, ‖(holderQuotient (s := s) fst snd D (U t) * H t) q j‖ ≤ C)
    (hlong : ∀ q, ¬ short q → 1 ≤ D q)
    (hlongU : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ q, ¬ short q → ‖U t q‖ ≤ 3)
    (i : (V × s) ⊕ (Q × s)) :
    ∑ j, ‖(evalMatrix (H 1) (holderQuotient (s := s) fst snd D (U 1)) -
        evalMatrix (H 0) (holderQuotient (s := s) fst snd D (U 0)))ᵀ i j‖ ≤
      16 * C * e ^ (3 / 4 - 9 * ε / 2) := by
  rw [transpose_sub]
  refine sum_norm_sharp_sub_le_contourRadius₁
    (O := fun t ↦ (evalMatrix (H t) (holderQuotient (s := s) fst snd D (U t)))ᵀ) he hr
    (fun i j ↦ differentiableOn_evalMatrix_holderQuotient_apply hU hH j i) (fun t ht i ↦ ?_) i
  obtain ⟨h₁, h₂, -, -⟩ := sum_norm_holderQuotient_mul_rows_le_four_mul (H t) (H t) fst snd D
    (U t) (U t) short (hrow t ht) (hrow t ht)
    (fun q hq ↦ ⟨hshort t ht q hq, hshort t ht q hq⟩)
    (fun q hq ↦ ⟨hlong q hq, hlongU t ht q hq, hlongU t ht q hq⟩)
  rcases i with a | q
  · simpa only [transpose_apply, evalMatrix_apply_inl] using h₁ a
  · simpa only [transpose_apply, evalMatrix_holderQuotient_apply_inr] using h₂ q

end Sharp

section Bar

variable {V Q s K : Type*} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s] [Fintype K]

/-- **The evaluation matrix of conjugated fields**: for `H' = (1 ⊗ W) H P`,
`(evalMatrix H' δ_U)ᵀ = diag(1 ⊗ W, 1 ⊗ W) (evalMatrix H δ_U)ᵀ P`. -/
theorem transpose_evalMatrix_one_kronecker_mul_mul [Fintype Q] [DecidableEq Q] (fst snd : Q → V)
    (D : Q → ℝ) (U : Q → ℂ) (W : Matrix s s ℂ) (H : Matrix (V × s) K ℂ) (P : Matrix K K ℂ) :
    (evalMatrix (((1 : Matrix V V ℂ) ⊗ₖ W) * H * P) (holderQuotient (s := s) fst snd D U))ᵀ =
      fromBlocks ((1 : Matrix V V ℂ) ⊗ₖ W) 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ W) *
        (evalMatrix H (holderQuotient (s := s) fst snd D U))ᵀ * P := by
  simp only [evalMatrix, transpose_fromCols, transpose_transpose, fromBlocks_mul_fromRows,
    Matrix.zero_mul, add_zero, zero_add, fromRows_mul, ← Matrix.mul_assoc,
    holderQuotient_mul_one_kronecker]

/-- **NLM1's barred rows** (§5.3, "the monomial matrices `𝖢^{±1}` preserve row norms, so the
barred rows have the same bounds"): if the rows of `W`, `W'` are at most `1`, the rows of
`(evalMatrix H̄(1) δ_{U(1)} - evalMatrix H̄(0) δ_{U(0)})ᵀ`, `H̄ = (1 ⊗ W') H (1 ⊗ W)`, are at most
any bound `c` of those for `H`. -/
theorem sum_norm_evalMatrix_one_kronecker_conj_sub_le [Finite Q] [DecidableEq K] {fst snd : Q → V}
    {D : Q → ℝ} {U₀ U₁ : Q → ℂ} {H₀ H₁ : Matrix (V × s) (K × s) ℂ} {W W' : Matrix s s ℂ} {c : ℝ}
    (hW : ∀ σ, ∑ τ, ‖W σ τ‖ ≤ 1) (hW' : ∀ σ, ∑ τ, ‖W' σ τ‖ ≤ 1)
    (h : ∀ i, ∑ j, ‖(evalMatrix H₁ (holderQuotient (s := s) fst snd D U₁) -
      evalMatrix H₀ (holderQuotient (s := s) fst snd D U₀))ᵀ i j‖ ≤ c) (i : (V × s) ⊕ (Q × s)) :
    ∑ j, ‖(evalMatrix (((1 : Matrix V V ℂ) ⊗ₖ W') * H₁ * ((1 : Matrix K K ℂ) ⊗ₖ W))
        (holderQuotient (s := s) fst snd D U₁) -
      evalMatrix (((1 : Matrix V V ℂ) ⊗ₖ W') * H₀ * ((1 : Matrix K K ℂ) ⊗ₖ W))
        (holderQuotient (s := s) fst snd D U₀))ᵀ i j‖ ≤ c := by
  classical
  have := Fintype.ofFinite Q
  rw [transpose_sub, transpose_evalMatrix_one_kronecker_mul_mul,
    transpose_evalMatrix_one_kronecker_mul_mul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact sum_norm_fromBlocks_mul_mul_le _ _ _ _
    (fun i ↦ (sum_norm_one_kronecker_apply W' i).trans_le (hW' i.2))
    (fun i ↦ (sum_norm_one_kronecker_apply W' i).trans_le (hW' i.2))
    (fun i ↦ (sum_norm_one_kronecker_apply W i).trans_le (hW i.2))
    (fun i ↦ by rw [← transpose_sub]; exact h i) i

/-- **NLM1's barred rows of `H^#`** (§5.3): if the rows of `W`, `W'` are at most `1`, the rows of
`(evalMatrix H̄ δ_U)ᵀ`, `H̄ = (1 ⊗ W') H (1 ⊗ W)`, are at most any bound `c` of those for `H`. -/
theorem sum_norm_evalMatrix_one_kronecker_conj_le [Finite Q] [DecidableEq K] {fst snd : Q → V}
    {D : Q → ℝ} {U : Q → ℂ} {H : Matrix (V × s) (K × s) ℂ} {W W' : Matrix s s ℂ} {c : ℝ}
    (hW : ∀ σ, ∑ τ, ‖W σ τ‖ ≤ 1) (hW' : ∀ σ, ∑ τ, ‖W' σ τ‖ ≤ 1)
    (h : ∀ i, ∑ j, ‖(evalMatrix H (holderQuotient (s := s) fst snd D U))ᵀ i j‖ ≤ c)
    (i : (V × s) ⊕ (Q × s)) :
    ∑ j, ‖(evalMatrix (((1 : Matrix V V ℂ) ⊗ₖ W') * H * ((1 : Matrix K K ℂ) ⊗ₖ W))
        (holderQuotient (s := s) fst snd D U))ᵀ i j‖ ≤ c := by
  classical
  have := Fintype.ofFinite Q
  rw [transpose_evalMatrix_one_kronecker_mul_mul]
  exact sum_norm_fromBlocks_mul_mul_le _ _ _ _
    (fun i ↦ (sum_norm_one_kronecker_apply W' i).trans_le (hW' i.2))
    (fun i ↦ (sum_norm_one_kronecker_apply W' i).trans_le (hW' i.2))
    (fun i ↦ (sum_norm_one_kronecker_apply W i).trans_le (hW i.2)) h i

end Bar

end AbelianGauge

namespace AffineSignedPerm

section Rows

open AbelianGauge

variable {V C Q : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- **Column phases scale the evaluated rows**: the rows of `(evalMatrix (H R) δ)ᵀ`,
`R = diag(d)`, are at most `ρ` times those of `(evalMatrix H δ)ᵀ` when `‖d‖ ≤ ρ`
(`transpose_evalMatrix_mul`). -/
theorem sum_norm_transpose_evalMatrix_mul_diagonal_le (H : Matrix C V ℂ) (δ : Matrix Q C ℂ)
    {d : V → ℂ} {ρc : ℝ} (hd : ∀ j, ‖d j‖ ≤ ρc) (i : C ⊕ Q) :
    ∑ j, ‖(evalMatrix (H * diagonal d) δ)ᵀ i j‖ ≤ ρc * ∑ j, ‖(evalMatrix H δ)ᵀ i j‖ := by
  rw [← transpose_evalMatrix_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hd j) (norm_nonneg _)

/-- **The Cauchy estimate in a moving column frame** (the native `J_k^#` bound in the source
frame, rs104 (26): `J = H(B_1) - H(B_0)` with `H(B_t) = Ĥ(B_t) R_{B_t}`, not `Ĵ R`): if the
evaluated rows of `Ĥ(t)` are at most `4 C_w` and the column phases `d(t)` at most `ρ` on the
disc `|t| < r₁`, both holomorphic, the rows of the difference of the evaluations of
`Ĥ(t) diag(d(t))` at `t = 1, 0` are at most `16 ρ C_w e^{3/4 - 9ε/2}`
(`sum_norm_sharp_sub_le_contourRadius₁`). -/
theorem sum_norm_evalMatrix_mul_diagonal_sub_le {H : ℂ → Matrix C V ℂ} {δ : ℂ → Matrix Q C ℂ}
    {d : ℂ → V → ℂ} {e ε Cw ρc : ℝ} (he : 0 < e) (hr : 1 < contourRadius₁ e ε) (hρc : 0 ≤ ρc)
    (hH : ∀ i j, DifferentiableOn ℂ (fun t ↦ (evalMatrix (H t) (δ t))ᵀ i j)
      (Metric.ball 0 (contourRadius₁ e ε)))
    (hd : ∀ j, DifferentiableOn ℂ (fun t ↦ d t j) (Metric.ball 0 (contourRadius₁ e ε)))
    (hS : ∀ t ∈ Metric.ball (0 : ℂ) (contourRadius₁ e ε), ∀ i,
      ∑ j, ‖(evalMatrix (H t) (δ t))ᵀ i j‖ ≤ 4 * Cw)
    (hdb : ∀ t ∈ Metric.ball (0 : ℂ) (contourRadius₁ e ε), ∀ j, ‖d t j‖ ≤ ρc) (i : C ⊕ Q) :
    ∑ j, ‖(evalMatrix (H 1 * diagonal (d 1)) (δ 1) -
        evalMatrix (H 0 * diagonal (d 0)) (δ 0))ᵀ i j‖ ≤
      16 * (ρc * Cw) * e ^ (3 / 4 - 9 * ε / 2) := by
  rw [transpose_sub]
  refine sum_norm_sharp_sub_le_contourRadius₁
    (O := fun t ↦ (evalMatrix (H t * diagonal (d t)) (δ t))ᵀ) he hr (fun i j ↦ ?_)
    (fun t ht i ↦ ?_) i
  · refine ((hH i j).mul (hd j)).congr fun t _ ↦ ?_
    simp only [← transpose_evalMatrix_mul, Matrix.mul_diagonal, Pi.mul_apply]
  · refine (sum_norm_transpose_evalMatrix_mul_diagonal_le (H t) (δ t) (hdb t ht) i).trans ?_
    calc ρc * ∑ j, ‖(evalMatrix (H t) (δ t))ᵀ i j‖ ≤ ρc * (4 * Cw) :=
          mul_le_mul_of_nonneg_left (hS t ht i) hρc
      _ = 4 * (ρc * Cw) := by ring

end Rows

end AffineSignedPerm
