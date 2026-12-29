/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Chart
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# Parametrices from Dirichlet local inverses

The local inverse of a cube with Dirichlet conditions outside a domain `p` (T. Bałaban, CMP 99
(1985), 389, (3.87): `G'_□` is the propagator of the domain of `□` with Dirichlet conditions
outside it) is the inverse of the compression `A↾p = A.submatrix val val` extended by zero:
`chartInverse π (A↾p)`, the chart `π = PEquiv.ofInjOn Subtype.val univ _` being the inclusion of
the subtype `{x // p x}` into `m` as a partial equivalence.

* `Matrix.cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal`: if the cutoff `f`
  is supported in `p` and `A↾p` is invertible, then `h A G h = h²`.
* `Matrix.mul_sum_chartInverse_submatrix_eq_one_sub`: hence, for a quadratic partition of unity
  `∑ᵢ fᵢ² = 1` with `fᵢ` supported in `pᵢ`, the parametrix identity
  `A ∑ᵢ hᵢ Gᵢ hᵢ = 1 - ∑ᵢ ⁅hᵢ, A⁆ Gᵢ hᵢ` (CMP 99, p. 409, `Δ'_a G'_0 = I - R'`).
* `Matrix.chartInverse_submatrix_congr`, `Matrix.lie_mul_chartInverse_submatrix_congr`,
  `Matrix.walkProd_chartInverse_submatrix_congr`: **locality**. The local inverse of `pᵢ` and the
  defect `⁅hᵢ, A⁆ Gᵢ` read `A` only on its columns in `pᵢ`, so a walk term
  `h G h ⁅h, A⁆ G h ⋯` reads `A` only on the columns in the domains of its cubes (the step of
  CMP 99, Corollary 3.8, from the locality of `A` to the locality of the terms).
* `Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix`: the random walk expansion of
  `A⁻¹` over these pieces under per-cube bounds and a finite-overlap count
  (`Matrix.isUnit_and_hasSum_walkProd_of_parametrix`).
* `Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul`: the same with
  the first factors `hᵢ Gᵢ hᵢ` read in a second weight `w'`, `w' x z ≤ w' x y * w y z`, and the
  walks converging in `w` (a uniform bound on the first factors where `w` itself gives none).
* `Matrix.cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal_of_apply_eq`,
  `Matrix.lie_cutoffDiagonal_eq_of_apply_eq`,
  `Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq`: **local operators**. The
  same expansion with the local inverses `Gᵢ` of local operators `Aᵢ` that agree with `A` on the
  rows and the columns of the support of `fᵢ`; the defects `⁅hᵢ, A⁆ = ⁅hᵢ, Aᵢ⁆` are equal.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. C, (3.87)–(3.90).
-/

@[expose] public section

noncomputable section

open Finset Parametrix PEquiv
open scoped NNReal

namespace Matrix

variable {ι m : Type*} [Fintype m] [DecidableEq m]

section Dirichlet

variable {p : m → Prop} [DecidablePred p]

/-- **The Dirichlet local inverse vanishes off its domain** (rows). -/
theorem chartInverse_ofInjOn_val_apply_of_not_left (A' : Matrix {x // p x} {x // p x} ℂ)
    {a : m} (ha : ¬ p a) (b : m) : chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
        Subtype.val_injective.injOn) A' a b = 0 :=
  toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left _ (Ring.inverse A')
    (ofInjOn_symm_apply_of_notMem fun x _ hx ↦ ha (by rw [← hx]; exact x.2)) b

/-- **The local right identity of a Dirichlet compression**: if the cutoff `f` is supported in
`p` and the compression `A↾p` is invertible, then `h A G h = h²` for the local inverse
`G = chartInverse π (A↾p)` and `h = diag f`. -/
theorem cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal {A : Matrix m m ℂ}
    (hA : IsUnit (A.submatrix (Subtype.val : {x // p x} → m)
      (Subtype.val : {x // p x} → m))) {f : m → ℝ}
    (hf : ∀ a, f a ≠ 0 → p a) :
    cutoffDiagonal f * A * chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
        Subtype.val_injective.injOn) (A.submatrix Subtype.val Subtype.val) *
        cutoffDiagonal f =
      cutoffDiagonal f * cutoffDiagonal f :=
  cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal _ hA fun a ha ↦
    ⟨⟨a, hf a ha⟩, ofInjOn_apply_of_mem (mem_univ _), fun y ↦ by
      rw [mul_toMatrix_symm_apply, ofInjOn_apply_of_mem (mem_univ _)]
      rfl⟩

/-- **The Dirichlet local inverse reads `A` only on `p × p`.** -/
theorem chartInverse_submatrix_congr {A A' : Matrix m m ℂ} (h : ∀ x y, p y → A x y = A' x y) :
    chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
        Subtype.val_injective.injOn) (A.submatrix (Subtype.val : {x // p x} → m)
      (Subtype.val : {x // p x} → m)) =
      chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
          Subtype.val_injective.injOn) (A'.submatrix Subtype.val Subtype.val) := by
  congr 1
  ext x y
  exact h _ _ y.2

/-- **The defect of a Dirichlet local inverse reads `A` only on the columns in `p`**: if `A` and
`A'` agree on every entry whose column lies in `p`, then `⁅h, A⁆ G = ⁅h, A'⁆ G'`. -/
theorem lie_mul_chartInverse_submatrix_congr (f : m → ℝ) {A A' : Matrix m m ℂ}
    (h : ∀ x y, p y → A x y = A' x y) :
    ⁅cutoffDiagonal f, A⁆ *
        chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
            Subtype.val_injective.injOn) (A.submatrix (Subtype.val : {x // p x} → m)
      (Subtype.val : {x // p x} → m)) =
      ⁅cutoffDiagonal f, A'⁆ *
        chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
            Subtype.val_injective.injOn) (A'.submatrix Subtype.val Subtype.val) := by
  rw [chartInverse_submatrix_congr h]
  ext x z
  simp only [Matrix.mul_apply]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hy : p y
  · rw [cutoffDiagonal, lie_diagonal_apply, lie_diagonal_apply, h x y hy]
  · rw [chartInverse_ofInjOn_val_apply_of_not_left _ hy, mul_zero, mul_zero]

/-- **The local right identity of a Dirichlet compression of a local operator**: if the cutoff
`f` is supported in `p`, the compression `A'↾p` is invertible and `A` agrees with `A'` on
the entries whose row lies in the support of `f` and whose column lies in `p`, then
`h A G' h = h²` for the local inverse `G' = chartInverse π (A'↾p)` and `h = diag f`. -/
theorem cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal_of_apply_eq
    {A A' : Matrix m m ℂ}
    (hA' : IsUnit (A'.submatrix (Subtype.val : {x // p x} → m)
      (Subtype.val : {x // p x} → m))) {f : m → ℝ}
    (hf : ∀ a, f a ≠ 0 → p a) (hAA' : ∀ x y, f x ≠ 0 → p y → A x y = A' x y) :
    cutoffDiagonal f * A * chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
        Subtype.val_injective.injOn) (A'.submatrix Subtype.val Subtype.val) *
        cutoffDiagonal f =
      cutoffDiagonal f * cutoffDiagonal f := by
  have key : cutoffDiagonal f * A * chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
      Subtype.val_injective.injOn) (A'.submatrix Subtype.val Subtype.val) =
      cutoffDiagonal f * A' * chartInverse (ofInjOn (Subtype.val : {x // p x} → m) univ
        Subtype.val_injective.injOn) (A'.submatrix Subtype.val Subtype.val) := by
    ext x z
    rw [Matrix.mul_assoc, Matrix.mul_assoc, cutoffDiagonal, diagonal_mul, diagonal_mul]
    by_cases hx : f x = 0
    · simp [hx]
    · congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : p y
      · rw [hAA' x y hx hy]
      · rw [chartInverse_ofInjOn_val_apply_of_not_left _ hy, mul_zero, mul_zero]
  rw [key]
  exact cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal hA' hf

/-- **The defect of a cutoff reads the operator only on the rows and columns of its support**:
if `A` and `A'` agree on every entry whose row or whose column lies in the support of `f`, then
`⁅h, A⁆ = ⁅h, A'⁆`, `h = diag f`. -/
theorem lie_cutoffDiagonal_eq_of_apply_eq {A A' : Matrix m m ℂ} {f : m → ℝ}
    (hrow : ∀ x y, f x ≠ 0 → A x y = A' x y) (hcol : ∀ x y, f y ≠ 0 → A x y = A' x y) :
    ⁅cutoffDiagonal f, A⁆ = ⁅cutoffDiagonal f, A'⁆ := by
  ext x y
  rw [cutoffDiagonal, lie_diagonal_apply, lie_diagonal_apply]
  by_cases hx : f x = 0
  · by_cases hy : f y = 0
    · simp [hx, hy]
    · rw [hcol x y hy]
  · rw [hrow x y hx]

end Dirichlet

section Family

variable [Fintype ι] {p : ι → m → Prop} [∀ i, DecidablePred (p i)]

/-- **A pointwise quadratic partition of unity is a matrix one**: `∑ᵢ fᵢ² = 1` gives
`∑ᵢ hᵢ hᵢ = 1` for `hᵢ = diag fᵢ`. -/
theorem sum_cutoffDiagonal_mul_self_eq_one (f : ι → m → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1) :
    ∑ i, cutoffDiagonal (f i) * cutoffDiagonal (f i) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [cutoffDiagonal, diagonal_mul_diagonal, diagonal_apply]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte]
    rw [← Complex.ofReal_one, ← hpart b]
    push_cast
    simp [sq]
  · simp [hab]

/-- **The parametrix of Dirichlet local inverses** (T. Bałaban, CMP 99 (1985), 389, p. 409:
`Δ'_a G'_0 = I - ∑ K(h_□) G'_□ h_□`). For a quadratic partition of unity `∑ᵢ fᵢ² = 1` with each
`fᵢ` supported in the domain `pᵢ`, and invertible compressions `A↾pᵢ`,
`A ∑ᵢ hᵢ Gᵢ hᵢ = 1 - ∑ᵢ ⁅hᵢ, A⁆ Gᵢ hᵢ`, `Gᵢ = chartInverse πᵢ (A↾pᵢ)`, `πᵢ` the inclusion of
`{x // pᵢ x}`. -/
theorem mul_sum_chartInverse_submatrix_eq_one_sub (A : Matrix m m ℂ)
    (hA : ∀ i, IsUnit (A.submatrix (Subtype.val : {x // p i x} → m)
      (Subtype.val : {x // p i x} → m)))
    (f : ι → m → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1) (hf : ∀ i a, f i a ≠ 0 → p i a) :
    A * ∑ i, cutoffDiagonal (f i) *
        chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
            Subtype.val_injective.injOn) (A.submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f i) =
      1 - ∑ i, ⁅cutoffDiagonal (f i), A⁆ *
        chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
            Subtype.val_injective.injOn) (A.submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f i) :=
  mul_sum_eq_one_sub (sum_cutoffDiagonal_mul_self_eq_one f hpart) fun i ↦
    cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal (hA i) (hf i)

omit [Fintype ι] in
/-- **A walk term reads `A` only on the columns in the domains of its cubes** (the step of
T. Bałaban, CMP 99 (1985), 389, Corollary 3.8: a term depends on `U` restricted to the domains of
its cubes): if `A` and `A'` agree on every entry whose column lies in the domain `p (ω j)` of a
cube of the walk `ω`, the walk terms of the Dirichlet parametrices of `A` and `A'` are equal. -/
theorem walkProd_chartInverse_submatrix_congr (f : ι → m → ℝ) {A A' : Matrix m m ℂ} {n : ℕ}
    (ω : Fin (n + 1) → ι) (h : ∀ j x y, p (ω j) y → A x y = A' x y) :
    walkProd (fun i ↦ cutoffDiagonal (f i) *
        chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
            Subtype.val_injective.injOn) (A.submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f i))
      (fun i ↦ ⁅cutoffDiagonal (f i), A⁆ *
        chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
            Subtype.val_injective.injOn) (A.submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f i)) ω =
    walkProd (fun i ↦ cutoffDiagonal (f i) *
        chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
            Subtype.val_injective.injOn) (A'.submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f i))
      (fun i ↦ ⁅cutoffDiagonal (f i), A'⁆ *
        chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
            Subtype.val_injective.injOn) (A'.submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f i)) ω :=
  walkProd_congr fun j ↦ ⟨by rw [chartInverse_submatrix_congr (h j)],
    by rw [lie_mul_chartInverse_submatrix_congr (f (ω j)) (h j)]⟩

/-- **The random walk expansion over Dirichlet local inverses** (T. Bałaban, CMP 99 (1985), 389,
Theorem 3.7, (3.90), from the bounds of the pieces). Under the hypotheses of
`mul_sum_chartInverse_submatrix_eq_one_sub`, if every row meets at most `Nₚ` of the pieces
`hᵢ Gᵢ hᵢ` and at most `Nₜ` of the defects `⁅hᵢ, A⁆ Gᵢ hᵢ`, and in the weighted row norm of a
positive submultiplicative weight `‖hᵢ Gᵢ hᵢ‖ ≤ c`, `‖⁅hᵢ, A⁆ Gᵢ hᵢ‖ ≤ ε`, `Nₜ ε < 1`, then `A` is
a unit, `A⁻¹` is the absolutely convergent sum of the walk terms, and
`‖A⁻¹‖ ≤ Nₚ c / (1 - Nₜ ε)`. -/
theorem isUnit_and_hasSum_walkProd_chartInverse_submatrix {w : m → m → ℝ≥0}
    (hw0 : ∀ x y, w x y ≠ 0) (hw : ∀ x y z, w x z ≤ w x y * w y z) (A : Matrix m m ℂ)
    (hA : ∀ i, IsUnit (A.submatrix (Subtype.val : {x // p i x} → m)
      (Subtype.val : {x // p i x} → m)))
    (f : ι → m → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1) (hf : ∀ i a, f i a ≠ 0 → p i a)
    {Nₚ Nₜ : ℕ} {c ε : ℝ≥0}
    (hNₚ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₚ ∧ ∀ i ∉ s, ∀ y,
      (cutoffDiagonal (f i) * chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
          Subtype.val_injective.injOn)
        (A.submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) x y = 0)
    (hNₜ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₜ ∧ ∀ i ∉ s, ∀ y,
      (⁅cutoffDiagonal (f i), A⁆ * chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
          Subtype.val_injective.injOn)
        (A.submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) x y = 0)
    (hc : ∀ i, weightedRowNorm w (cutoffDiagonal (f i) *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      (A.submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) ≤ c)
    (hε : ∀ i, weightedRowNorm w (⁅cutoffDiagonal (f i), A⁆ *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      (A.submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) ≤ ε) (hq : Nₜ * ε < 1) :
    IsUnit A ∧
      HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦
        walkProd (fun i ↦ cutoffDiagonal (f i) *
            chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
                Subtype.val_injective.injOn) (A.submatrix Subtype.val Subtype.val) *
              cutoffDiagonal (f i))
          (fun i ↦ ⁅cutoffDiagonal (f i), A⁆ *
            chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
                Subtype.val_injective.injOn) (A.submatrix Subtype.val Subtype.val) *
              cutoffDiagonal (f i)) ω.2) (Ring.inverse A) ∧
      weightedRowNorm w (Ring.inverse A) ≤ Nₚ * c / (1 - Nₜ * ε) :=
  isUnit_and_hasSum_walkProd_of_parametrix hw0 hw (sum_cutoffDiagonal_mul_self_eq_one f hpart)
    (fun i ↦ cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal (hA i) (hf i))
    hNₚ hNₜ hc hε hq

/-- **The random walk expansion over Dirichlet inverses of local operators, the first factors
read in a second weight**. Under the hypotheses of
`isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq` with the defects bounded in a
positive submultiplicative weight `w`, if `w'` is a positive weight with
`w' x z ≤ w' x y * w y z` and `‖hᵢ Gᵢ hᵢ‖_{w'} ≤ c`, then `A` is a unit, `A⁻¹` is the absolutely
convergent sum of the walk terms and `‖A⁻¹‖_{w'} ≤ Nₚ c / (1 - Nₜ ε)`: the walks converge in `w`,
and only their first factor is read in `w'` (`Matrix.hasSum_mul_walkProd_and_weightedRowNorm_le`
with the left factor `1`). -/
theorem isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul
    {w w' : m → m → ℝ≥0} (hw0 : ∀ x y, w x y ≠ 0) (hw : ∀ x y z, w x z ≤ w x y * w y z)
    (hw0' : ∀ x y, w' x y ≠ 0) (hw' : ∀ x y z, w' x z ≤ w' x y * w y z) (A : Matrix m m ℂ)
    (A' : ι → Matrix m m ℂ)
    (hA : ∀ i, IsUnit ((A' i).submatrix (Subtype.val : {x // p i x} → m)
      (Subtype.val : {x // p i x} → m)))
    (f : ι → m → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1) (hf : ∀ i a, f i a ≠ 0 → p i a)
    (hrow : ∀ i x y, f i x ≠ 0 → A x y = A' i x y) (hcol : ∀ i x y, f i y ≠ 0 → A x y = A' i x y)
    {Nₚ Nₜ : ℕ} {c ε : ℝ≥0}
    (hNₚ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₚ ∧ ∀ i ∉ s, ∀ y,
      (cutoffDiagonal (f i) * chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
          Subtype.val_injective.injOn)
        ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) x y = 0)
    (hNₜ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₜ ∧ ∀ i ∉ s, ∀ y,
      (⁅cutoffDiagonal (f i), A' i⁆ * chartInverse (ofInjOn (Subtype.val : {x // p i x} → m)
          univ Subtype.val_injective.injOn)
        ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) x y = 0)
    (hc : ∀ i, weightedRowNorm w' (cutoffDiagonal (f i) *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) ≤ c)
    (hε : ∀ i, weightedRowNorm w (⁅cutoffDiagonal (f i), A' i⁆ *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) ≤ ε) (hq : Nₜ * ε < 1) :
    IsUnit A ∧
      HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦
        walkProd (fun i ↦ cutoffDiagonal (f i) *
            chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
                Subtype.val_injective.injOn) ((A' i).submatrix Subtype.val Subtype.val) *
              cutoffDiagonal (f i))
          (fun i ↦ ⁅cutoffDiagonal (f i), A⁆ *
            chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
                Subtype.val_injective.injOn) ((A' i).submatrix Subtype.val Subtype.val) *
              cutoffDiagonal (f i)) ω.2) (Ring.inverse A) ∧
      weightedRowNorm w' (Ring.inverse A) ≤ Nₚ * c / (1 - Nₜ * ε) := by
  have hlie : ∀ i, ⁅cutoffDiagonal (f i), A⁆ = ⁅cutoffDiagonal (f i), A' i⁆ := fun i ↦
    lie_cutoffDiagonal_eq_of_apply_eq (hrow i) (hcol i)
  have hAS := mul_sum_eq_one_sub (A := A)
    (G := fun i ↦ chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
      Subtype.val_injective.injOn) ((A' i).submatrix Subtype.val Subtype.val))
    (sum_cutoffDiagonal_mul_self_eq_one f hpart)
    (fun i ↦ cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal_of_apply_eq (hA i)
      (hf i) fun x y hx _ ↦ hrow i x y hx)
  have hT : weightedRowNorm w (∑ i, (⁅cutoffDiagonal (f i), A⁆ *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)).map (‖·‖)) ≤ Nₜ * ε :=
    weightedRowNorm_sum_map_norm_le_of_card_le (fun x ↦ by simpa only [hlie] using hNₜ x)
      (fun i ↦ by rw [hlie]; exact hε i)
  obtain ⟨hU, hS, -⟩ := isUnit_and_hasSum_walkProd_of_weightedRowNorm hw0 hw hAS le_rfl hT hq
  have hP : weightedRowNorm w' (∑ i, (1 * (cutoffDiagonal (f i) *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i))).map (‖·‖)) ≤ Nₚ * c :=
    by simpa only [Matrix.one_mul] using weightedRowNorm_sum_map_norm_le_of_card_le hNₚ hc
  have hD := hasSum_mul_walkProd_and_weightedRowNorm_le hw0 hw hAS le_rfl hT hq hw0' hw' 1 hP
  rw [Matrix.one_mul] at hD
  exact ⟨hU, hS, hD.2⟩

/-- **The random walk expansion over Dirichlet inverses of local operators**. For a quadratic
partition of unity `∑ᵢ fᵢ² = 1`, each `fᵢ`
supported in `pᵢ`, local operators `Aᵢ` with invertible compressions `Aᵢ↾pᵢ` agreeing with `A` on
the entries whose row or column lies in the support of `fᵢ`, if every row meets at most `Nₚ` of
the pieces `hᵢ Gᵢ hᵢ` and at most `Nₜ` of the defects `⁅hᵢ, Aᵢ⁆ Gᵢ hᵢ`,
`Gᵢ = chartInverse πᵢ (Aᵢ↾pᵢ)`, and in the weighted row norm of a positive submultiplicative weight
`‖hᵢ Gᵢ hᵢ‖ ≤ c`, `‖⁅hᵢ, Aᵢ⁆ Gᵢ hᵢ‖ ≤ ε`, `Nₜ ε < 1`, then `A` is a unit, `A⁻¹` is the absolutely
convergent sum of the walk terms `hGh ⁅h, A⁆Gh ⋯` (the defects of the local and the global
operators are equal, `lie_cutoffDiagonal_eq_of_apply_eq`), and `‖A⁻¹‖ ≤ Nₚ c / (1 - Nₜ ε)`. -/
theorem isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq {w : m → m → ℝ≥0}
    (hw0 : ∀ x y, w x y ≠ 0) (hw : ∀ x y z, w x z ≤ w x y * w y z) (A : Matrix m m ℂ)
    (A' : ι → Matrix m m ℂ)
    (hA : ∀ i, IsUnit ((A' i).submatrix (Subtype.val : {x // p i x} → m)
      (Subtype.val : {x // p i x} → m)))
    (f : ι → m → ℝ) (hpart : ∀ x, ∑ i, f i x ^ 2 = 1) (hf : ∀ i a, f i a ≠ 0 → p i a)
    (hrow : ∀ i x y, f i x ≠ 0 → A x y = A' i x y) (hcol : ∀ i x y, f i y ≠ 0 → A x y = A' i x y)
    {Nₚ Nₜ : ℕ} {c ε : ℝ≥0}
    (hNₚ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₚ ∧ ∀ i ∉ s, ∀ y,
      (cutoffDiagonal (f i) * chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
          Subtype.val_injective.injOn)
        ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) x y = 0)
    (hNₜ : ∀ x, ∃ s : Finset ι, s.card ≤ Nₜ ∧ ∀ i ∉ s, ∀ y,
      (⁅cutoffDiagonal (f i), A' i⁆ * chartInverse (ofInjOn (Subtype.val : {x // p i x} → m)
          univ Subtype.val_injective.injOn)
        ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) x y = 0)
    (hc : ∀ i, weightedRowNorm w (cutoffDiagonal (f i) *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) ≤ c)
    (hε : ∀ i, weightedRowNorm w (⁅cutoffDiagonal (f i), A' i⁆ *
      chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ Subtype.val_injective.injOn)
      ((A' i).submatrix Subtype.val Subtype.val) * cutoffDiagonal (f i)) ≤ ε) (hq : Nₜ * ε < 1) :
    IsUnit A ∧
      HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦
        walkProd (fun i ↦ cutoffDiagonal (f i) *
            chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
                Subtype.val_injective.injOn) ((A' i).submatrix Subtype.val Subtype.val) *
              cutoffDiagonal (f i))
          (fun i ↦ ⁅cutoffDiagonal (f i), A⁆ *
            chartInverse (ofInjOn (Subtype.val : {x // p i x} → m) univ
                Subtype.val_injective.injOn) ((A' i).submatrix Subtype.val Subtype.val) *
              cutoffDiagonal (f i)) ω.2) (Ring.inverse A) ∧
      weightedRowNorm w (Ring.inverse A) ≤ Nₚ * c / (1 - Nₜ * ε) :=
  isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul hw0 hw hw0 hw A A' hA f
    hpart hf hrow hcol hNₚ hNₜ hc hε hq

end Family

end Matrix

/-- info:
'Matrix.chartInverse_ofInjOn_val_apply_of_not_left' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.chartInverse_ofInjOn_val_apply_of_not_left

/-- info:
'Matrix.cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal

/-- info:
'Matrix.chartInverse_submatrix_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.chartInverse_submatrix_congr

/-- info:
'Matrix.lie_mul_chartInverse_submatrix_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.lie_mul_chartInverse_submatrix_congr

/-- info:
'Matrix.sum_cutoffDiagonal_mul_self_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_cutoffDiagonal_mul_self_eq_one

/-- info:
'Matrix.mul_sum_chartInverse_submatrix_eq_one_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_sum_chartInverse_submatrix_eq_one_sub

/-- info:
'Matrix.walkProd_chartInverse_submatrix_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.walkProd_chartInverse_submatrix_congr

/-- info:
'Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix

/-- info:
'Matrix.cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal_of_apply_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.cutoffDiagonal_mul_mul_chartInverse_submatrix_mul_cutoffDiagonal_of_apply_eq

/-- info:
'Matrix.lie_cutoffDiagonal_eq_of_apply_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.lie_cutoffDiagonal_eq_of_apply_eq

/-- info:
'Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq

/-- info:
'Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix_of_apply_eq_of_le_mul
