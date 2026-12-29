/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.KulkarniNomizu

/-!
# Transversal quadratic symbols are curvature forms

A **quadratic symbol** is a tensor `c_{μνκλ}`, read as the coefficient of `p_κ p_λ` in the
`(μ, ν)` entry of a matrix-valued quadratic form in the momentum `p`. It is **transversal and
symmetric** (`IsTransversalSymbol`) if it is symmetric in `(μ, ν)` and in `(κ, λ)` and is
annihilated by the momentum, `∑_{μ κ λ} p_μ c_{μνκλ} p_κ p_λ = 0`, i.e. the cyclic sum
`c_{μνκλ} + c_{κνλμ} + c_{λνμκ}` vanishes. These are the conditions that the second-order part of
a vacuum polarisation tensor satisfies by Euclidean symmetry and gauge invariance (T. Bałaban,
CMP 109 (1987), (5.8)–(5.15)).

* `quadSymbol`: the symbol `(Q_{κμλν} + Q_{λμκν}) / 2` of a 4-tensor `Q`, the coefficients of the
  quadratic form `∑_{ρσ} Q_{ρμσν} p_ρ p_σ`; on `Sym² Λ²` it is transversal and symmetric
  (`isTransversalSymbol_quadSymbol`).
* `symbolCurvature`: the curvature form `(2/3)(c_{βδαγ} − c_{βγαδ})` of a symbol. For a transversal
  symmetric symbol it lies in `Sym² Λ²` (`isSymSqLambda2_symbolCurvature`) and its symbol is the
  given one (`quadSymbol_symbolCurvature`): **every transversal symmetric quadratic symbol is the
  symbol of a curvature form** (the field enters through `p ∧ A` only). The proof uses the exchange
  symmetry `c_{μνκλ} = c_{κλμν}`, a consequence of the three conditions
  (`IsTransversalSymbol.exchange`).
* The maps are equivariant under the signed permutations (`symbolCurvature_tensorAct4`,
  `quadSymbol_tensorAct4`).
* **The typed coefficient** (`exists_eq_smul_quadSymbol_kulkarniNomizu_tracelessDiagonal`,
  `exists_eq_smul_quadSymbol_kulkarniNomizu_offDiagonalSymm`): a linear map from `𝖵_r`
  (`r = 3, 6`) to transversal symmetric symbols that is equivariant under the signed
  permutations is a multiple of `h ↦ quadSymbol (h ⊙ δ)`. For an invariant symbol
  (`exists_eq_smul_quadSymbol_kulkarniNomizu_one`) the multiple of `quadSymbol (δ ⊙ δ)`, whose
  `p`-form is `2 (δ_{μν} p² − p_μ p_ν)`, is the single number of CMP 109 (5.36); the entry of
  `quadSymbol (δ ⊙ δ)` at `(μ, ν, μ, ν)`, `μ ≠ ν`, is `−1` (`quadSymbol_kulkarniNomizu_one_apply`),
  so the number is read off one entry, as in CMP 109 (5.42).
-/

@[expose] public section

open Equiv Finset Matrix SemidirectProduct

namespace SignedPerm

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]

/-! ### Symbols and curvature forms -/

/-- **The quadratic symbol** of a 4-tensor: `(Q_{κμλν} + Q_{λμκν}) / 2`, the coefficient of
`p_κ p_λ` in the `(μ, ν)` entry of `∑_{ρσ} Q_{ρμσν} p_ρ p_σ`, symmetrised in `(κ, λ)`. -/
def quadSymbol (Q : ι → ι → ι → ι → R) : ι → ι → ι → ι → R :=
  fun μ ν κ l ↦ (Q κ μ l ν + Q l μ κ ν) / 2

/-- **Transversal symmetric quadratic symbols**: symmetric in the field indices `(μ, ν)` and in
the momentum indices `(κ, λ)`, with vanishing cyclic sum `c_{μνκλ} + c_{κνλμ} + c_{λνμκ}` (the
coefficient form of `∑_{μ κ λ} p_μ c_{μνκλ} p_κ p_λ = 0`). -/
def IsTransversalSymbol (c : ι → ι → ι → ι → R) : Prop :=
  (∀ μ ν κ l, c ν μ κ l = c μ ν κ l) ∧ (∀ μ ν κ l, c μ ν l κ = c μ ν κ l) ∧
    ∀ μ ν κ l, c μ ν κ l + c κ ν l μ + c l ν μ κ = 0

/-- **The curvature form of a symbol**: `(2/3)(c_{βδαγ} − c_{βγαδ})`. -/
def symbolCurvature (c : ι → ι → ι → ι → R) : ι → ι → ι → ι → R :=
  fun α β γ δ ↦ 2 / 3 * (c β δ α γ - c β γ α δ)

omit [Fintype ι] [DecidableEq ι] in
/-- The symbol of a `Sym² Λ²` tensor is transversal and symmetric. -/
theorem isTransversalSymbol_quadSymbol [CharZero R] {Q : ι → ι → ι → ι → R}
    (hQ : IsSymSqLambda2 Q) : IsTransversalSymbol (quadSymbol Q) := by
  refine ⟨fun μ ν κ l ↦ ?_, fun μ ν κ l ↦ ?_, fun μ ν κ l ↦ ?_⟩ <;> simp only [quadSymbol]
  · rw [hQ.2.2 κ ν l μ, hQ.2.2 l ν κ μ]
    ring
  · ring
  · linear_combination (1 / 2 : R) * (hQ.1 κ μ l ν + hQ.1 l μ κ ν + hQ.1 l κ μ ν)

omit [Fintype ι] [DecidableEq ι] in
/-- **Exchange symmetry of a transversal symmetric symbol**: `c_{μνκλ} = c_{κλμν}`. -/
theorem IsTransversalSymbol.exchange [CharZero R] {c : ι → ι → ι → ι → R}
    (hc : IsTransversalSymbol c) (μ ν κ l : ι) : c μ ν κ l = c κ l μ ν := by
  obtain ⟨h1, h2, h3⟩ := hc
  linear_combination (1 / 2 : R) * h3 μ ν κ l + (1 / 2 : R) * h3 ν μ κ l -
    (1 / 2 : R) * h3 κ l μ ν - (1 / 2 : R) * h3 l κ μ ν - (1 / 2 : R) * h1 μ ν κ l +
    (1 / 2 : R) * h1 κ l μ ν + (1 / 2 : R) * h1 κ ν l μ + (1 / 2 : R) * h1 l ν μ κ -
    (1 / 2 : R) * h2 ν l κ μ + (1 / 2 : R) * h1 κ μ l ν - (1 / 2 : R) * h2 μ κ ν l +
    (1 / 2 : R) * h1 l μ ν κ

omit [Fintype ι] [DecidableEq ι] in
/-- **The curvature form of a transversal symmetric symbol lies in `Sym² Λ²`.** -/
theorem isSymSqLambda2_symbolCurvature [CharZero R] {c : ι → ι → ι → ι → R}
    (hc : IsTransversalSymbol c) : IsSymSqLambda2 (symbolCurvature c) := by
  have hx := hc.exchange
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun α β γ δ ↦ ?_, fun α β γ δ ↦ ?_, fun α β γ δ ↦ ?_⟩ <;> simp only [symbolCurvature]
  · linear_combination (1 / 3 : R) * h3 α δ β γ + (1 / 3 : R) * h3 β δ α γ -
      (1 / 3 : R) * h2 β δ α γ - (1 / 3 : R) * h2 α δ β γ - (1 / 3 : R) * h2 γ δ α β -
      (1 / 3 : R) * h3 α γ β δ - (1 / 3 : R) * h3 β γ α δ + (1 / 3 : R) * h2 β γ α δ +
      (1 / 3 : R) * h2 α γ β δ + (1 / 3 : R) * h2 δ γ α β + (2 / 3 : R) * h1 γ δ α β
  · ring
  · linear_combination (2 / 3 : R) * (h1 β δ γ α + h2 β δ α γ) -
      (2 / 3 : R) * (h1 α δ γ β + h2 α δ β γ + hx α δ β γ)

omit [Fintype ι] [DecidableEq ι] in
/-- **Every transversal symmetric symbol is the symbol of its curvature form.** -/
theorem quadSymbol_symbolCurvature [CharZero R] {c : ι → ι → ι → ι → R}
    (hc : IsTransversalSymbol c) : quadSymbol (symbolCurvature c) = c := by
  obtain ⟨h1, h2, h3⟩ := hc
  funext μ ν κ l
  simp only [quadSymbol, symbolCurvature]
  linear_combination (-1 / 3 : R) * h3 l μ κ ν + (1 / 3 : R) * h1 μ l κ ν +
    (1 / 3 : R) * h1 μ κ ν l + (1 / 3 : R) * h2 μ κ l ν + (1 / 3 : R) * h1 μ ν l κ +
    (2 / 3 : R) * h2 μ ν κ l

/-! ### Equivariance -/

omit [Fintype ι] [DecidableEq ι] in
theorem symbolCurvature_tensorAct4 (r : SignedPerm ι) (c : ι → ι → ι → ι → R) :
    symbolCurvature (tensorAct4 r c) = tensorAct4 r (symbolCurvature c) := by
  funext α β γ δ
  simp only [symbolCurvature, tensorAct4]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem quadSymbol_tensorAct4 (r : SignedPerm ι) (Q : ι → ι → ι → ι → R) :
    quadSymbol (tensorAct4 r Q) = tensorAct4 r (quadSymbol Q) := by
  funext μ ν κ l
  simp only [quadSymbol, tensorAct4]
  ring

/-- `quadSymbol` as a linear map. -/
def quadSymbolₗ : (ι → ι → ι → ι → R) →ₗ[R] ι → ι → ι → ι → R where
  toFun := quadSymbol
  map_add' Q Q' := by funext μ ν κ l; simp only [quadSymbol, Pi.add_apply]; ring
  map_smul' a Q := by
    funext μ ν κ l; simp only [quadSymbol, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `symbolCurvature` as a linear map. -/
def symbolCurvatureₗ : (ι → ι → ι → ι → R) →ₗ[R] ι → ι → ι → ι → R where
  toFun := symbolCurvature
  map_add' c c' := by funext α β γ δ; simp only [symbolCurvature, Pi.add_apply]; ring
  map_smul' a c := by
    funext α β γ δ; simp only [symbolCurvature, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-! ### The typed coefficient -/

/-- **The typed coefficient on `𝖵₃`**: an equivariant linear map from the traceless diagonal
matrices to transversal symmetric symbols is a multiple of `h ↦ quadSymbol (h ⊙ δ)`. -/
theorem exists_eq_smul_quadSymbol_kulkarniNomizu_tracelessDiagonal [CharZero R]
    (Φ : Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R)
    (hΦ : ∀ A ∈ tracelessDiagonalSubmodule R, IsTransversalSymbol (Φ A))
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ tracelessDiagonalSubmodule R,
      Φ (congrAct r A) = tensorAct4 r (Φ A)) :
    ∃ b : R, ∀ A ∈ tracelessDiagonalSubmodule R,
      Φ A = b • quadSymbol (kulkarniNomizu A) := by
  obtain ⟨b, hb⟩ := exists_eq_smul_kulkarniNomizu_tracelessDiagonal
    (symbolCurvatureₗ ∘ₗ Φ) (fun A hA ↦ isSymSqLambda2_symbolCurvature (hΦ A hA))
    fun r A hA ↦ by
      change symbolCurvature (Φ (congrAct r A)) = tensorAct4 r (symbolCurvature (Φ A))
      rw [heq r A hA, symbolCurvature_tensorAct4]
  refine ⟨b, fun A hA ↦ ?_⟩
  have h := congrArg quadSymbol (hb A hA)
  change quadSymbol (symbolCurvature (Φ A)) = quadSymbolₗ (b • kulkarniNomizu A) at h
  rwa [quadSymbol_symbolCurvature (hΦ A hA), map_smul] at h

/-- **The typed coefficient on `𝖵₆`**: an equivariant linear map from the off-diagonal symmetric
matrices to transversal symmetric symbols is a multiple of `h ↦ quadSymbol (h ⊙ δ)`. -/
theorem exists_eq_smul_quadSymbol_kulkarniNomizu_offDiagonalSymm [CharZero R]
    (Φ : Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R)
    (hΦ : ∀ A ∈ offDiagonalSymmSubmodule R, IsTransversalSymbol (Φ A))
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ offDiagonalSymmSubmodule R,
      Φ (congrAct r A) = tensorAct4 r (Φ A)) :
    ∃ b : R, ∀ A ∈ offDiagonalSymmSubmodule R,
      Φ A = b • quadSymbol (kulkarniNomizu A) := by
  obtain ⟨b, hb⟩ := exists_eq_smul_kulkarniNomizu_offDiagonalSymm
    (symbolCurvatureₗ ∘ₗ Φ) (fun A hA ↦ isSymSqLambda2_symbolCurvature (hΦ A hA))
    fun r A hA ↦ by
      change symbolCurvature (Φ (congrAct r A)) = tensorAct4 r (symbolCurvature (Φ A))
      rw [heq r A hA, symbolCurvature_tensorAct4]
  refine ⟨b, fun A hA ↦ ?_⟩
  have h := congrArg quadSymbol (hb A hA)
  change quadSymbol (symbolCurvature (Φ A)) = quadSymbolₗ (b • kulkarniNomizu A) at h
  rwa [quadSymbol_symbolCurvature (hΦ A hA), map_smul] at h

omit [Fintype ι] in
/-- **The invariant symbol is a single number** (CMP 109 (5.36)): a transversal symmetric
symbol fixed by every signed permutation is a multiple of `quadSymbol (δ ⊙ δ)`. -/
theorem exists_eq_smul_quadSymbol_kulkarniNomizu_one [CharZero R] {c : ι → ι → ι → ι → R}
    (hc : IsTransversalSymbol c) (hinv : ∀ r : SignedPerm ι, tensorAct4 r c = c) :
    ∃ b : R, c = b • quadSymbol (kulkarniNomizu (1 : Matrix ι ι R)) := by
  obtain ⟨b, hb⟩ := exists_eq_smul_kulkarniNomizu_one (isSymSqLambda2_symbolCurvature hc)
    fun r ↦ by rw [← symbolCurvature_tensorAct4, hinv]
  refine ⟨b, ?_⟩
  have h := congrArg quadSymbol hb
  change quadSymbol (symbolCurvature c) = quadSymbolₗ (b • kulkarniNomizu 1) at h
  rwa [quadSymbol_symbolCurvature hc, map_smul] at h

omit [Fintype ι] in
/-- **The Maxwell symbol at a mixed pair**: `quadSymbol (δ ⊙ δ)_{μνμν} = −1` for `μ ≠ ν`. The
symbol `quadSymbol (δ ⊙ δ)` has the `p`-form `2 (δ_{μν} p² − p_μ p_ν)`, and this entry reads off
the coefficient of `−p_μ p_ν` in the `(μ, ν)` entry, as CMP 109 (5.42) does. -/
theorem quadSymbol_kulkarniNomizu_one_apply [CharZero R] {μ ν : ι} (h : μ ≠ ν) :
    quadSymbol (kulkarniNomizu (1 : Matrix ι ι R)) μ ν μ ν = -1 := by
  simp [quadSymbol, kulkarniNomizu_apply, Matrix.one_apply, h, Ne.symm h]
  norm_num

end SignedPerm
