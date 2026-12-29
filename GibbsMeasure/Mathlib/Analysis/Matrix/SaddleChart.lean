/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlockKernel
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# Saddle matrices read through a chart of one charge sector

For an injective chart `x : I → J`, the quadratic form of the restriction `M_{x x}` is the form
of `M` at the extension by zero `G = Function.extend x g 0`
(`Matrix.star_dotProduct_submatrix_mulVec`). This file owns the consequences for a real saddle
matrix `R = [[H, Qᵀ], [-Q, 0]]` conjugated by a block diagonal `E = diag (E₀, E₁)` and read
through a chart `x : I → J₀ ⊕ J₁`: the inequalities of its projections on the points of the chart
in `J₀` and in `J₁` follow from the real inequalities of `H` and `Q`.

## Main results

* `Matrix.re_star_dotProduct_submatrix_mul_map_ofReal_mulVec`: `Re ⟨g, (E T Eᴴ)_{x x} g⟩` is the
  real form of `T` at the real and imaginary parts of `Eᴴ G`.
* `Matrix.conjTranspose_submatrix_mul_submatrix`: `(M_{x x})ᴴ M_{x x} = (Mᴴ M)_{x x}` when the
  columns of `M` at the points of the chart vanish off its range.
* `Matrix.fromBlocks_mul_map_fromBlocks_mul_conjTranspose`,
  `Matrix.fromBlocks_mul_map_saddle_mul_conjTranspose_inr_inl`: the blocks of `E R Eᴴ`; its
  off-diagonal blocks are minus adjoint to each other.
* `Matrix.re_star_dotProduct_diagonal_mul_mul_diagonal_saddle_nonneg`,
  `Matrix.mul_re_star_dotProduct_diagonal_le_saddle`,
  `Matrix.mul_re_star_dotProduct_diagonal_le_saddle_constraint`: for `X = (E R Eᴴ)_{x x}` and the
  projections `P`, `P'` on the points of the chart in `J₀`, `J₁`: `H ≥ 0` gives
  `Re ⟨g, P X P g⟩ ≥ 0`; for a chart onto the indices of one value of a charge between whose
  values `E R Eᴴ` vanishes and unitary blocks `E₀`, `E₁`,
  `γ ‖r‖² ≤ ⟨r, (H + w QᵀQ) r⟩` gives `γ ⟨g, P g⟩ ≤ Re ⟨g, (P X P + w (P' X P)ᴴ (P' X P)) g⟩` and
  `c ‖r‖² ≤ ‖Qᵀ r‖²` gives `c ⟨g, P' g⟩ ≤ Re ⟨g, (P X P')ᴴ (P X P') g⟩`.
* `Matrix.exists_reindex_eq_fromBlocks_of_ofReal_smul`: a saddle form `[[A, Mᴴ], [-M, 0]]` with
  `A` accretive, `A + Mᴴ Z M` strictly accretive and `M Mᴴ` invertible survives a positive real
  scaling of the matrix (with `α⁻¹ A`, `α⁻¹ M`, `α Z` and the constant `c / α`).

Searched (ONE-LOOP r17 `searches.txt`, entries 1-extend, 2-gram, 3-blocks, 4-map, 5-saddle, with
`command grep` over the carrier worktrees, lgt, DeSitterObservers, QuantumlibCore, physlib and
pinned Mathlib): the form at the extension by zero is `Matrix.star_dotProduct_submatrix_mulVec`
(`CombesThomasWeighted`, used here); no Gram matrix of a restriction, no block form of
`diag (E₀, E₁) R diag (E₀, E₁)ᴴ` and no projected saddle inequality through a chart.
-/

@[expose] public section

open Finset

namespace Matrix

variable {I J R : Type*} [Fintype I] [Fintype J]

/-- **The Gram matrix of a restriction along an injective chart**: if the columns of `M` at the
points of the chart vanish off its range, `(M_{x x})ᴴ M_{x x} = (Mᴴ M)_{x x}`. -/
theorem conjTranspose_submatrix_mul_submatrix [Semiring R] [StarRing R] {x : I → J}
    (hx : Function.Injective x) {M : Matrix J J R}
    (hM : ∀ j ∉ Set.range x, ∀ i, M j (x i) = 0) :
    (M.submatrix x x)ᴴ * M.submatrix x x = (Mᴴ * M).submatrix x x := by
  ext i i'
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
  exact Fintype.sum_of_injective x hx _ _ (fun j hj ↦ by simp only [hM j hj, mul_zero])
    fun _ ↦ rfl

/-- **A real form conjugated by a complex matrix and restricted along an injective chart**:
`Re ⟨g, (E T Eᴴ)_{x x} g⟩ = ⟨Re ψ, T Re ψ⟩ + ⟨Im ψ, T Im ψ⟩` with `ψ = Eᴴ G`,
`G = Function.extend x g 0` (`star_dotProduct_submatrix_mulVec`,
`re_star_dotProduct_map_ofReal_mulVec`). -/
theorem re_star_dotProduct_submatrix_mul_map_ofReal_mulVec {K : Type*} [Fintype K]
    {x : I → J} (hx : Function.Injective x) (E : Matrix J K ℂ) (T : Matrix K K ℝ)
    (g : I → ℂ) :
    RCLike.re (star g ⬝ᵥ ((E * T.map (algebraMap ℝ ℂ) * Eᴴ).submatrix x x *ᵥ g)) =
      (fun i ↦ ((Eᴴ *ᵥ Function.extend x g 0) i).re) ⬝ᵥ
          (T *ᵥ fun i ↦ ((Eᴴ *ᵥ Function.extend x g 0) i).re) +
        (fun i ↦ ((Eᴴ *ᵥ Function.extend x g 0) i).im) ⬝ᵥ
          (T *ᵥ fun i ↦ ((Eᴴ *ᵥ Function.extend x g 0) i).im) := by
  have hs : star (Function.extend x g 0) ᵥ* E = star (Eᴴ *ᵥ Function.extend x g 0) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [star_dotProduct_submatrix_mulVec hx, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, hs]
  exact re_star_dotProduct_map_ofReal_mulVec T _

end Matrix

namespace Matrix

variable {I J₀ J₁ K₀ K₁ : Type*} [Fintype I] [DecidableEq I] [Fintype J₀] [Fintype J₁]
  [Fintype K₀] [Fintype K₁]

omit [Fintype I] [DecidableEq I] [Fintype J₀] [Fintype J₁] in
/-- **A real block matrix conjugated by a complex block diagonal matrix**:
`diag (E₀, E₁) [[A, B], [C, D]] diag (E₀, E₁)ᴴ = [[E₀ A E₀ᴴ, E₀ B E₁ᴴ], [E₁ C E₀ᴴ, E₁ D E₁ᴴ]]`. -/
theorem fromBlocks_mul_map_fromBlocks_mul_conjTranspose (E₀ : Matrix J₀ K₀ ℂ)
    (E₁ : Matrix J₁ K₁ ℂ) (A : Matrix K₀ K₀ ℝ) (B : Matrix K₀ K₁ ℝ) (C : Matrix K₁ K₀ ℝ)
    (D : Matrix K₁ K₁ ℝ) :
    fromBlocks E₀ 0 0 E₁ * (fromBlocks A B C D).map (algebraMap ℝ ℂ) * (fromBlocks E₀ 0 0 E₁)ᴴ =
      fromBlocks (E₀ * A.map (algebraMap ℝ ℂ) * E₀ᴴ) (E₀ * B.map (algebraMap ℝ ℂ) * E₁ᴴ)
        (E₁ * C.map (algebraMap ℝ ℂ) * E₀ᴴ) (E₁ * D.map (algebraMap ℝ ℂ) * E₁ᴴ) := by
  simp [fromBlocks_map, fromBlocks_conjTranspose, fromBlocks_multiply]

omit [Fintype J₀] [Fintype J₁] [Fintype K₀] [Fintype K₁] in
/-- **Diagonal weights read through a chart**: `diag (a ∘ x) M_{x x} diag (b ∘ x)` is the
restriction of `(a_i M_{ij} b_j)`. -/
theorem diagonal_comp_mul_submatrix_mul_diagonal_comp {J : Type*} {x : I → J} {u v : I → ℂ}
    {a b : J → ℂ} (hu : ∀ i, u i = a (x i)) (hv : ∀ i, v i = b (x i)) (M : Matrix J J ℂ) :
    diagonal u * M.submatrix x x * diagonal v = (of fun i j ↦ a i * M i j * b j).submatrix x x := by
  ext i j
  simp only [mul_diagonal, diagonal_mul, submatrix_apply, of_apply, hu, hv]

omit [DecidableEq I] [Fintype J₀] [Fintype J₁] in
/-- The quadratic form of `[[A, 0], [0, 0]]` is the form of `A` on the first part. -/
theorem dotProduct_fromBlocks_zero_mulVec (A : Matrix K₀ K₀ ℝ) (r : K₀ ⊕ K₁ → ℝ) :
    r ⬝ᵥ (fromBlocks A 0 0 (0 : Matrix K₁ K₁ ℝ) *ᵥ r) =
      (fun a ↦ r (Sum.inl a)) ⬝ᵥ (A *ᵥ fun a ↦ r (Sum.inl a)) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr r]
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp [Function.comp_def]

omit [DecidableEq I] [Fintype J₀] [Fintype J₁] in
/-- The quadratic form of `[[0, 0], [0, D]]` is the form of `D` on the second part. -/
theorem dotProduct_zero_fromBlocks_mulVec (D : Matrix K₁ K₁ ℝ) (r : K₀ ⊕ K₁ → ℝ) :
    r ⬝ᵥ (fromBlocks (0 : Matrix K₀ K₀ ℝ) 0 0 D *ᵥ r) =
      (fun a ↦ r (Sum.inr a)) ⬝ᵥ (D *ᵥ fun a ↦ r (Sum.inr a)) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr r]
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp [Function.comp_def]


omit [Fintype I] [DecidableEq I] [Fintype J₀] [Fintype J₁] in
/-- **The off-diagonal blocks of a conjugated real saddle matrix are minus adjoint**: for
`R = [[H, Qᵀ], [-Q, D]]` real and `E = diag (E₀, E₁)`,
`(E R Eᴴ)(inr a, inl b) = -conj ((E R Eᴴ)(inl b, inr a))`. -/
theorem fromBlocks_mul_map_saddle_mul_conjTranspose_inr_inl (E₀ : Matrix J₀ K₀ ℂ)
    (E₁ : Matrix J₁ K₁ ℂ) (H : Matrix K₀ K₀ ℝ) (Q : Matrix K₁ K₀ ℝ) (D : Matrix K₁ K₁ ℝ)
    (a : J₁) (b : J₀) :
    (fromBlocks E₀ 0 0 E₁ * (fromBlocks H Qᵀ (-Q) D).map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ) (Sum.inr a) (Sum.inl b) =
      -star ((fromBlocks E₀ 0 0 E₁ * (fromBlocks H Qᵀ (-Q) D).map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ) (Sum.inl b) (Sum.inr a)) := by
  have hQ : (Qᵀ.map (algebraMap ℝ ℂ))ᴴ = Q.map (algebraMap ℝ ℂ) := by
    ext
    simp [conjTranspose_apply]
  rw [fromBlocks_mul_map_fromBlocks_mul_conjTranspose, fromBlocks_apply₂₁, fromBlocks_apply₁₂,
    ← conjTranspose_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, hQ,
    show (-Q).map (algebraMap ℝ ℂ) = -Q.map (algebraMap ℝ ℂ) by ext; simp,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]

omit [Fintype I] [DecidableEq I] [Fintype J₀] in
/-- `(E₁ C E₀ᴴ)ᴴ (E₁ C E₀ᴴ) = E₀ Cᵀ C E₀ᴴ` for a real `C` and `E₁ᴴ E₁ = 1`. -/
theorem conjTranspose_mul_self_mul_map_mul_conjTranspose [DecidableEq K₁]
    (E₀ : Matrix J₀ K₀ ℂ) {E₁ : Matrix J₁ K₁ ℂ} (hE₁ : E₁ᴴ * E₁ = 1) (C : Matrix K₁ K₀ ℝ) :
    (E₁ * C.map (algebraMap ℝ ℂ) * E₀ᴴ)ᴴ * (E₁ * C.map (algebraMap ℝ ℂ) * E₀ᴴ) =
      E₀ * (Cᵀ * C).map (algebraMap ℝ ℂ) * E₀ᴴ := by
  have hC : (C.map (algebraMap ℝ ℂ))ᴴ = Cᵀ.map (algebraMap ℝ ℂ) := by
    ext
    simp [conjTranspose_apply]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hC, Matrix.map_mul]
  calc E₀ * (Cᵀ.map (algebraMap ℝ ℂ) * E₁ᴴ) * (E₁ * C.map (algebraMap ℝ ℂ) * E₀ᴴ) =
        E₀ * Cᵀ.map (algebraMap ℝ ℂ) * (E₁ᴴ * E₁) * C.map (algebraMap ℝ ℂ) * E₀ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hE₁, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

omit [Fintype J₀] [Fintype J₁] in
/-- **The corner of a saddle matrix read through an injective chart is accretive**: for an
injective `x : I → J₀ ⊕ J₁`, `E = diag (E₀, E₁)`, a real saddle matrix `[[H, Qᵀ], [-Q, 0]]`
with `H ≥ 0`, `X = (E [[H, Qᵀ], [-Q, 0]] Eᴴ)_{x x}` and `P = diag u` the projection on the points
`i` with `x i ∈ J₀`, `Re ⟨g, P X P g⟩ ≥ 0`. -/
theorem re_star_dotProduct_diagonal_mul_mul_diagonal_saddle_nonneg [Finite J₀] [Finite J₁]
    {x : I → J₀ ⊕ J₁}
    (hx : Function.Injective x) {E₀ : Matrix J₀ K₀ ℂ} {E₁ : Matrix J₁ K₁ ℂ}
    {H : Matrix K₀ K₀ ℝ} {Q : Matrix K₁ K₀ ℝ} (hH : ∀ r, 0 ≤ r ⬝ᵥ (H *ᵥ r))
    {u : I → ℂ} (hu : ∀ i, u i = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) (x i)) {X : Matrix I I ℂ}
    (hX : X = (fromBlocks E₀ 0 0 E₁ * (fromBlocks H Qᵀ (-Q) 0).map (algebraMap ℝ ℂ) *
      (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x) (g : I → ℂ) :
    0 ≤ RCLike.re (star g ⬝ᵥ ((diagonal u * X * diagonal u) *ᵥ g)) := by
  let _ : Fintype J₀ := Fintype.ofFinite J₀
  let _ : Fintype J₁ := Fintype.ofFinite J₁
  have hT : diagonal u * X * diagonal u = (fromBlocks E₀ 0 0 E₁ *
      (fromBlocks H 0 0 (0 : Matrix K₁ K₁ ℝ)).map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x := by
    rw [hX, diagonal_comp_mul_submatrix_mul_diagonal_comp hu hu,
      fromBlocks_mul_map_fromBlocks_mul_conjTranspose,
      fromBlocks_mul_map_fromBlocks_mul_conjTranspose]
    congr 1
    ext (a | a) (b | b) <;> simp
  rw [hT, re_star_dotProduct_submatrix_mul_map_ofReal_mulVec hx, dotProduct_fromBlocks_zero_mulVec,
    dotProduct_fromBlocks_zero_mulVec]
  exact add_nonneg (hH _) (hH _)

omit [Fintype J₀] in
/-- **The augmented corner of a saddle matrix read through a chart of one charge is coercive**:
let `x : I → J₀ ⊕ J₁` map `I` bijectively onto the indices of one value `q₀` of a charge `q`,
`E = diag (E₀, E₁)` with `E₀ E₀ᴴ = 1`, `E₁ᴴ E₁ = 1`, `R = [[H, Qᵀ], [-Q, 0]]` real with
`E R Eᴴ` vanishing between different charges, and `X = (E R Eᴴ)_{x x}`. If
`γ ‖r‖² ≤ ⟨r, (H + w QᵀQ) r⟩` on the real vectors, then
`γ ⟨g, P g⟩ ≤ Re ⟨g, (P X P + w (P' X P)ᴴ (P' X P)) g⟩` for the projections `P = diag u`,
`P' = diag v` on the points with `x i ∈ J₀`, `x i ∈ J₁` (`conjTranspose_submatrix_mul_submatrix`:
the columns of `P' X P` vanish off the chart). -/
theorem mul_re_star_dotProduct_diagonal_le_saddle [Finite J₀] [DecidableEq J₀] [DecidableEq K₁]
    {x : I → J₀ ⊕ J₁} {q : J₀ ⊕ J₁ → ℝ} {q₀ : ℝ}
    (hx : Set.BijOn x Set.univ {j | q j = q₀}) {E₀ : Matrix J₀ K₀ ℂ} {E₁ : Matrix J₁ K₁ ℂ}
    (hE₀ : E₀ * E₀ᴴ = 1) (hE₁ : E₁ᴴ * E₁ = 1) {H : Matrix K₀ K₀ ℝ} {Q : Matrix K₁ K₀ ℝ}
    (hq : ∀ a b, q a ≠ q b → (fromBlocks E₀ 0 0 E₁ *
      (fromBlocks H Qᵀ (-Q) 0).map (algebraMap ℝ ℂ) * (fromBlocks E₀ 0 0 E₁)ᴴ) a b = 0)
    {γ w : ℝ} (hHQ : ∀ r, γ * (r ⬝ᵥ r) ≤ r ⬝ᵥ ((H + w • (Qᵀ * Q)) *ᵥ r))
    {u v : I → ℂ} (hu : ∀ i, u i = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) (x i))
    (hv : ∀ i, v i = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (x i)) {X : Matrix I I ℂ}
    (hX : X = (fromBlocks E₀ 0 0 E₁ * (fromBlocks H Qᵀ (-Q) 0).map (algebraMap ℝ ℂ) *
      (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x) (g : I → ℂ) :
    γ * RCLike.re (star g ⬝ᵥ (diagonal u *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ ((diagonal u * X * diagonal u + (w : ℂ) •
        ((diagonal v * X * diagonal u)ᴴ * (diagonal v * X * diagonal u))) *ᵥ g)) := by
  classical
  let _ : Fintype J₀ := Fintype.ofFinite J₀
  have hinj : Function.Injective x := fun a b h ↦ hx.injOn trivial trivial h
  have h1 : diagonal u = (fromBlocks E₀ 0 0 E₁ *
      (fromBlocks (1 : Matrix K₀ K₀ ℝ) 0 0 (0 : Matrix K₁ K₁ ℝ)).map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x := by
    rw [fromBlocks_mul_map_fromBlocks_mul_conjTranspose]
    ext i j
    simp only [submatrix_apply, diagonal_apply, hu]
    by_cases hij : i = j
    · subst hij
      rcases x i with a | a <;> simp [hE₀]
    · have hne := hinj.ne hij
      simp only [hij, ↓reduceIte]
      revert hne
      generalize x i = a
      generalize x j = b
      intro hne
      rcases a with a | a <;> rcases b with b | b <;> simp_all
  have h2 : diagonal u * X * diagonal u = (fromBlocks E₀ 0 0 E₁ *
      (fromBlocks H 0 0 (0 : Matrix K₁ K₁ ℝ)).map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x := by
    rw [hX, diagonal_comp_mul_submatrix_mul_diagonal_comp hu hu,
      fromBlocks_mul_map_fromBlocks_mul_conjTranspose,
      fromBlocks_mul_map_fromBlocks_mul_conjTranspose]
    congr 1
    ext (a | a) (b | b) <;> simp
  have h3 : (diagonal v * X * diagonal u)ᴴ * (diagonal v * X * diagonal u) =
      (fromBlocks E₀ 0 0 E₁ * (fromBlocks (Qᵀ * Q) 0 0 (0 : Matrix K₁ K₁ ℝ)).map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x := by
    rw [hX, diagonal_comp_mul_submatrix_mul_diagonal_comp hv hu,
      conjTranspose_submatrix_mul_submatrix hinj]
    · rw [fromBlocks_mul_map_fromBlocks_mul_conjTranspose,
        fromBlocks_mul_map_fromBlocks_mul_conjTranspose]
      congr 1
      have hM : (of fun i j ↦ Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1) i *
          fromBlocks (E₀ * H.map (algebraMap ℝ ℂ) * E₀ᴴ) (E₀ * Qᵀ.map (algebraMap ℝ ℂ) * E₁ᴴ)
            (E₁ * (-Q).map (algebraMap ℝ ℂ) * E₀ᴴ) (E₁ * (0 : Matrix K₁ K₁ ℝ).map
              (algebraMap ℝ ℂ) * E₁ᴴ) i j * Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) j) =
          fromBlocks 0 0 (E₁ * (-Q).map (algebraMap ℝ ℂ) * E₀ᴴ) 0 := by
        ext (a | a) (b | b) <;> simp
      rw [hM, fromBlocks_conjTranspose, fromBlocks_multiply,
        conjTranspose_mul_self_mul_map_mul_conjTranspose E₀ hE₁ (-Q)]
      simp
    · intro j hj i
      simp only [of_apply]
      rw [hq j (x i) ?_, mul_zero, zero_mul]
      rw [show q (x i) = q₀ from hx.mapsTo (Set.mem_univ i)]
      intro hj'
      obtain ⟨a, -, ha⟩ := hx.surjOn hj'
      exact hj ⟨a, ha⟩
  have hre : ∀ z₁ z₂ : ℂ, RCLike.re (z₁ + (w : ℂ) * z₂) = RCLike.re z₁ + w * RCLike.re z₂ := by
    intro z₁ z₂
    simp
  rw [h2, h3, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, hre, h1,
    re_star_dotProduct_submatrix_mul_map_ofReal_mulVec hinj,
    re_star_dotProduct_submatrix_mul_map_ofReal_mulVec hinj,
    re_star_dotProduct_submatrix_mul_map_ofReal_mulVec hinj, dotProduct_fromBlocks_zero_mulVec,
    dotProduct_fromBlocks_zero_mulVec, dotProduct_fromBlocks_zero_mulVec,
    dotProduct_fromBlocks_zero_mulVec, dotProduct_fromBlocks_zero_mulVec,
    dotProduct_fromBlocks_zero_mulVec]
  have key (r : K₀ → ℝ) : γ * (r ⬝ᵥ ((1 : Matrix K₀ K₀ ℝ) *ᵥ r)) ≤
      r ⬝ᵥ (H *ᵥ r) + w * (r ⬝ᵥ ((Qᵀ * Q) *ᵥ r)) := by
    have := hHQ r
    rw [one_mulVec]
    rwa [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at this
  have k1 := key (fun a ↦ (((fromBlocks E₀ 0 0 E₁)ᴴ *ᵥ Function.extend x g 0) (Sum.inl a)).re)
  have k2 := key (fun a ↦ (((fromBlocks E₀ 0 0 E₁)ᴴ *ᵥ Function.extend x g 0) (Sum.inl a)).im)
  nlinarith [k1, k2]

omit [Fintype J₁] in
/-- **The constraint of a saddle matrix read through a chart of one charge is bounded below**:
under the hypotheses of `mul_re_star_dotProduct_diagonal_le_saddle`, with `E₀ᴴ E₀ = 1` and
`E₁ E₁ᴴ = 1` in place of the conditions on `E`, if `c ‖r‖² ≤ ‖Qᵀ r‖²` on the real vectors, then
`c ⟨g, P' g⟩ ≤ Re ⟨g, (P X P')ᴴ (P X P') g⟩` (`conjTranspose_submatrix_mul_submatrix`: the
columns of `P X P'` vanish off the chart). -/
theorem mul_re_star_dotProduct_diagonal_le_saddle_constraint [Finite J₁] [DecidableEq J₁]
    [DecidableEq K₀] {x : I → J₀ ⊕ J₁} {q : J₀ ⊕ J₁ → ℝ} {q₀ : ℝ}
    (hx : Set.BijOn x Set.univ {j | q j = q₀}) {E₀ : Matrix J₀ K₀ ℂ} {E₁ : Matrix J₁ K₁ ℂ}
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ * E₁ᴴ = 1) {H : Matrix K₀ K₀ ℝ} {Q : Matrix K₁ K₀ ℝ}
    (hq : ∀ a b, q a ≠ q b → (fromBlocks E₀ 0 0 E₁ *
      (fromBlocks H Qᵀ (-Q) 0).map (algebraMap ℝ ℂ) * (fromBlocks E₀ 0 0 E₁)ᴴ) a b = 0)
    {c : ℝ} (hQ : ∀ r, c * (r ⬝ᵥ r) ≤ (Qᵀ *ᵥ r) ⬝ᵥ (Qᵀ *ᵥ r))
    {u v : I → ℂ} (hu : ∀ i, u i = Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) (x i))
    (hv : ∀ i, v i = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (x i)) {X : Matrix I I ℂ}
    (hX : X = (fromBlocks E₀ 0 0 E₁ * (fromBlocks H Qᵀ (-Q) 0).map (algebraMap ℝ ℂ) *
      (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x) (g : I → ℂ) :
    c * RCLike.re (star g ⬝ᵥ (diagonal v *ᵥ g)) ≤
      RCLike.re (star g ⬝ᵥ (((diagonal u * X * diagonal v)ᴴ * (diagonal u * X * diagonal v)) *ᵥ
        g)) := by
  classical
  let _ : Fintype J₁ := Fintype.ofFinite J₁
  have hinj : Function.Injective x := fun a b h ↦ hx.injOn trivial trivial h
  have h1 : diagonal v = (fromBlocks E₀ 0 0 E₁ *
      (fromBlocks (0 : Matrix K₀ K₀ ℝ) 0 0 (1 : Matrix K₁ K₁ ℝ)).map (algebraMap ℝ ℂ) *
        (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x := by
    rw [fromBlocks_mul_map_fromBlocks_mul_conjTranspose]
    ext i j
    simp only [submatrix_apply, diagonal_apply, hv]
    by_cases hij : i = j
    · subst hij
      rcases x i with a | a <;> simp [hE₁]
    · have hne := hinj.ne hij
      simp only [hij, ↓reduceIte]
      revert hne
      generalize x i = a
      generalize x j = b
      intro hne
      rcases a with a | a <;> rcases b with b | b <;> simp_all
  have h3 : (diagonal u * X * diagonal v)ᴴ * (diagonal u * X * diagonal v) =
      (fromBlocks E₀ 0 0 E₁ * (fromBlocks (0 : Matrix K₀ K₀ ℝ) 0 0 (Q * Qᵀ)).map
        (algebraMap ℝ ℂ) * (fromBlocks E₀ 0 0 E₁)ᴴ).submatrix x x := by
    rw [hX, diagonal_comp_mul_submatrix_mul_diagonal_comp hu hv,
      conjTranspose_submatrix_mul_submatrix hinj]
    · rw [fromBlocks_mul_map_fromBlocks_mul_conjTranspose,
        fromBlocks_mul_map_fromBlocks_mul_conjTranspose]
      congr 1
      have hM : (of fun i j ↦ Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) i *
          fromBlocks (E₀ * H.map (algebraMap ℝ ℂ) * E₀ᴴ) (E₀ * Qᵀ.map (algebraMap ℝ ℂ) * E₁ᴴ)
            (E₁ * (-Q).map (algebraMap ℝ ℂ) * E₀ᴴ) (E₁ * (0 : Matrix K₁ K₁ ℝ).map
              (algebraMap ℝ ℂ) * E₁ᴴ) i j * Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) j) =
          fromBlocks 0 (E₀ * Qᵀ.map (algebraMap ℝ ℂ) * E₁ᴴ) 0 0 := by
        ext (a | a) (b | b) <;> simp
      rw [hM, fromBlocks_conjTranspose, fromBlocks_multiply,
        conjTranspose_mul_self_mul_map_mul_conjTranspose E₁ hE₀ Qᵀ, transpose_transpose]
      simp
    · intro j hj i
      simp only [of_apply]
      rw [hq j (x i) ?_, mul_zero, zero_mul]
      rw [show q (x i) = q₀ from hx.mapsTo (Set.mem_univ i)]
      intro hj'
      obtain ⟨a, -, ha⟩ := hx.surjOn hj'
      exact hj ⟨a, ha⟩
  rw [h3, h1, re_star_dotProduct_submatrix_mul_map_ofReal_mulVec hinj,
    re_star_dotProduct_submatrix_mul_map_ofReal_mulVec hinj, dotProduct_zero_fromBlocks_mulVec,
    dotProduct_zero_fromBlocks_mulVec, dotProduct_zero_fromBlocks_mulVec,
    dotProduct_zero_fromBlocks_mulVec]
  have key (r : K₁ → ℝ) : c * (r ⬝ᵥ ((1 : Matrix K₁ K₁ ℝ) *ᵥ r)) ≤ r ⬝ᵥ ((Q * Qᵀ) *ᵥ r) := by
    rw [one_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact hQ r
  have k1 := key (fun a ↦ (((fromBlocks E₀ 0 0 E₁)ᴴ *ᵥ Function.extend x g 0) (Sum.inr a)).re)
  have k2 := key (fun a ↦ (((fromBlocks E₀ 0 0 E₁)ᴴ *ᵥ Function.extend x g 0) (Sum.inr a)).im)
  nlinarith [k1, k2]

/-- **A saddle form survives a positive scaling**: for `α > 0`, if the reindexed matrix `α T` is
`[[A, Mᴴ], [-M, 0]]` with `A` accretive, `A + Mᴴ Z M` strictly accretive with the constant `c`
and `M Mᴴ` invertible, then the reindexed `T` is `[[A', M'ᴴ], [-M', 0]]` with the same three
properties, for `A' = α⁻¹ A`, `M' = α⁻¹ M`, `Z' = α Z` and the constant `c / α`. -/
theorem exists_reindex_eq_fromBlocks_of_ofReal_smul {m p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (e : m ≃ p ⊕ q) (T : Matrix m m ℂ) {α : ℝ} (hα : 0 < α)
    (H : ∃ (A : Matrix p p ℂ) (M : Matrix q p ℂ) (Z : Matrix q q ℂ) (c : ℝ), 0 < c ∧
      reindex e e ((α : ℂ) • T) = fromBlocks A Mᴴ (-M) 0 ∧
      (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
      (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
      IsUnit (M * Mᴴ).det) :
    ∃ (A : Matrix p p ℂ) (M : Matrix q p ℂ) (Z : Matrix q q ℂ) (c : ℝ), 0 < c ∧
      reindex e e T = fromBlocks A Mᴴ (-M) 0 ∧
      (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
      (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
      IsUnit (M * Mᴴ).det := by
  obtain ⟨A, M, Z, c, hc, hT, hA, hAZ, hM⟩ := H
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
  have hs : star ((α : ℂ)⁻¹) = (α : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hre : ∀ z : ℂ, ((α : ℂ)⁻¹ * z).re = α⁻¹ * z.re := fun z ↦ by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  refine ⟨(α : ℂ)⁻¹ • A, (α : ℂ)⁻¹ • M, (α : ℂ) • Z, c / α, div_pos hc hα, ?_, fun v ↦ ?_,
    fun v ↦ ?_, ?_⟩
  · have h1 : reindex e e T = (α : ℂ)⁻¹ • reindex e e ((α : ℂ) • T) := by
      ext i j
      simp [hα']
    rw [h1, hT, fromBlocks_smul, conjTranspose_smul, hs, smul_neg, smul_zero]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hre]
    exact mul_nonneg (inv_nonneg.2 hα.le) (hA v)
  · have h3 : ((α : ℂ)⁻¹ • M)ᴴ * ((α : ℂ) • Z) * ((α : ℂ)⁻¹ • M) =
        (α : ℂ)⁻¹ • (Mᴴ * Z * M) := by
      rw [conjTranspose_smul, hs]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      field_simp
    rw [h3, ← smul_add, smul_mulVec, dotProduct_smul, smul_eq_mul, hre, div_eq_mul_inv,
      mul_comm c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hAZ v) (inv_nonneg.2 hα.le)
  · have h4 : ((α : ℂ)⁻¹ • M) * ((α : ℂ)⁻¹ • M)ᴴ = ((α : ℂ)⁻¹ * (α : ℂ)⁻¹) • (M * Mᴴ) := by
      rw [conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h4, det_smul]
    exact ((isUnit_iff_ne_zero.2 (mul_ne_zero (inv_ne_zero hα') (inv_ne_zero hα'))).pow _).mul hM

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.conjTranspose_submatrix_mul_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.conjTranspose_submatrix_mul_submatrix

/-- info:
'Matrix.re_star_dotProduct_submatrix_mul_map_ofReal_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_submatrix_mul_map_ofReal_mulVec

/-- info:
'Matrix.fromBlocks_mul_map_fromBlocks_mul_conjTranspose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.fromBlocks_mul_map_fromBlocks_mul_conjTranspose

/-- info:
'Matrix.diagonal_comp_mul_submatrix_mul_diagonal_comp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.diagonal_comp_mul_submatrix_mul_diagonal_comp

/-- info:
'Matrix.dotProduct_fromBlocks_zero_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_fromBlocks_zero_mulVec

/-- info:
'Matrix.dotProduct_zero_fromBlocks_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.dotProduct_zero_fromBlocks_mulVec

/-- info:
'Matrix.fromBlocks_mul_map_saddle_mul_conjTranspose_inr_inl' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.fromBlocks_mul_map_saddle_mul_conjTranspose_inr_inl

/-- info:
'Matrix.conjTranspose_mul_self_mul_map_mul_conjTranspose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.conjTranspose_mul_self_mul_map_mul_conjTranspose

/-- info:
'Matrix.re_star_dotProduct_diagonal_mul_mul_diagonal_saddle_nonneg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_diagonal_mul_mul_diagonal_saddle_nonneg

/-- info:
'Matrix.mul_re_star_dotProduct_diagonal_le_saddle' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_re_star_dotProduct_diagonal_le_saddle

/-- info:
'Matrix.mul_re_star_dotProduct_diagonal_le_saddle_constraint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_re_star_dotProduct_diagonal_le_saddle_constraint

/-- info:
'Matrix.exists_reindex_eq_fromBlocks_of_ofReal_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_reindex_eq_fromBlocks_of_ofReal_smul
