/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker products with the identity

The matrix `X ⊗ₖ 1_κ` acts on each colour `i : κ` as `X`. For matrices whose rows and columns
are relabelled by equivalences `eα : α ≃ a × κ`, `eβ : β ≃ b × κ`:

* `Matrix.l2_opNorm_kronecker_one`: `‖X ⊗ₖ 1_κ‖ = ‖X‖` in the `L²` operator norm, `κ` nonempty;
* `Matrix.blockNorm_eq_of_submatrix_eq_kronecker_one`: if `A` relabelled is `X ⊗ₖ 1_κ`, the
  colour blocks of `A` have the norms of the blocks of `X`, and so the same block Schur norm
  (`Matrix.blockSchurNorm_eq_of_submatrix_eq_kronecker_one`);
* the pairs `A`, `A'` at two colour types `κ`, `κ'` whose relabellings are `X ⊗ₖ 1_κ` and
  `X ⊗ₖ 1_κ'` for ONE `X` are closed under products, sums, scalar multiples, adjoints, inverses,
  the identity, diagonals of colour-blind weights and submatrices
  (`Matrix.exists_kronecker_one_submatrix_mul`, …): an expression built from such pairs is again
  one, so its colour blocks have the same norms at `κ` and at `κ'`;
* `Matrix.sum_norm_sq_le_re_star_dotProduct_mulVec_of_kronecker`,
  `Matrix.norm_star_dotProduct_mulVec_le_of_kronecker`: a coercivity bound and a pairing bound
  (supports and weights reading the first factor) of one member of a pair, at a nonempty colour
  type, hold for the other member (colour by colour, Cauchy–Schwarz over the colours).

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/Matrix/Kronecker.lean` (algebra of `⊗ₖ`,
`inv_kronecker` in `NonsingularInverse`), `Mathlib/Analysis/CStarAlgebra/Matrix.lean`: no norm of
a Kronecker product.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Kronecker

namespace Matrix

section Norm

variable {𝕜 : Type*} [RCLike 𝕜] {a b κ : Type*} [DecidableEq κ]

/-- `X ⊗ₖ 1` acts on each colour as `X`. -/
theorem kronecker_one_mulVec_apply [Fintype b] [Fintype κ] {R : Type*} [CommSemiring R]
    (X : Matrix a b R)
    (v : b × κ → R) (x : a) (i : κ) :
    (X ⊗ₖ (1 : Matrix κ κ R) *ᵥ v) (x, i) = (X *ᵥ fun y ↦ v (y, i)) x := by
  simp only [mulVec, dotProduct, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The `L²` operator norm of `X ⊗ₖ 1_κ` is that of `X`**, `κ` nonempty. -/
theorem l2_opNorm_kronecker_one [Fintype a] [Fintype b] [DecidableEq b] [Fintype κ] [Nonempty κ]
    (X : Matrix a b 𝕜) :
    ‖X ⊗ₖ (1 : Matrix κ κ 𝕜)‖ = ‖X‖ := by
  refine le_antisymm (l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg _) fun v ↦ ?_) ?_
  · simp only [Fintype.sum_prod_type, kronecker_one_mulVec_apply]
    calc ∑ x, ∑ i, ‖(X *ᵥ fun y ↦ v (y, i)) x‖ ^ 2
        = ∑ i, ∑ x, ‖(X *ᵥ fun y ↦ v (y, i)) x‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ i, ‖X‖ ^ 2 * ∑ y, ‖v (y, i)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ sum_norm_mulVec_sq_le X fun y ↦ v (y, i)
      _ = ‖X‖ ^ 2 * ∑ y, ∑ i, ‖v (y, i)‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
  · obtain ⟨i⟩ := ‹Nonempty κ›
    have h : (X ⊗ₖ (1 : Matrix κ κ 𝕜)).submatrix (fun x ↦ (x, i)) (fun y ↦ (y, i)) = X := by
      ext x y
      simp
    calc ‖X‖ = ‖(X ⊗ₖ (1 : Matrix κ κ 𝕜)).submatrix (fun x ↦ (x, i)) (fun y ↦ (y, i))‖ := by
          rw [h]
      _ ≤ ‖X ⊗ₖ (1 : Matrix κ κ 𝕜)‖ :=
          l2_opNorm_submatrix_le _ (fun _ _ h ↦ (Prod.ext_iff.1 h).1)
            (fun _ _ h ↦ (Prod.ext_iff.1 h).1)

/-- **The colour blocks of a relabelled `X ⊗ₖ 1_κ`** have the norms of the blocks of `X`: if
`A` relabelled by `eα`, `eβ` is `X ⊗ₖ 1_κ` and the groupings read the first factor, then
`blockNorm P Q A y y' = blockNorm p q X y y'`. -/
theorem blockNorm_eq_of_submatrix_eq_kronecker_one [Fintype a] [Fintype b] [DecidableEq b]
    [Finite κ] [Nonempty κ]
    {α β Y : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq Y] {A : Matrix α β 𝕜}
    {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {X : Matrix a b 𝕜} (hX : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1)
    {P : α → Y} {Q : β → Y} {p : a → Y} {q : b → Y} (hP : ∀ x i, P (eα.symm (x, i)) = p x)
    (hQ : ∀ y j, Q (eβ.symm (y, j)) = q y) (y y' : Y) :
    blockNorm P Q A y y' = blockNorm p q X y y' := by
  cases nonempty_fintype κ
  have key : (blockIndicator P Q A y y').submatrix eα.symm eβ.symm =
      blockIndicator p q X y y' ⊗ₖ (1 : Matrix κ κ 𝕜) := by
    ext ⟨x, i⟩ ⟨z, j⟩
    have h := congrFun (congrFun hX (x, i)) (z, j)
    simp only [submatrix_apply] at h
    simp only [submatrix_apply, blockIndicator_apply, hP, hQ, h, kronecker_apply]
    split_ifs <;> simp
  rw [blockNorm, blockNorm, ← l2_opNorm_submatrix_equiv _ eα.symm eβ.symm, key,
    l2_opNorm_kronecker_one]

/-- **The block Schur norm of a relabelled `X ⊗ₖ 1_κ`** is that of `X` when the groupings read
the first factor (`Matrix.blockNorm_eq_of_submatrix_eq_kronecker_one`). -/
theorem blockSchurNorm_eq_of_submatrix_eq_kronecker_one [Fintype a] [Fintype b] [DecidableEq b]
    [Finite κ] [Nonempty κ] {α β Y : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq Y] [Fintype Y] {A : Matrix α β 𝕜} {eα : α ≃ a × κ} {eβ : β ≃ b × κ}
    {X : Matrix a b 𝕜} (hX : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1) {P : α → Y} {Q : β → Y}
    {p : a → Y} {q : b → Y} (hP : ∀ x i, P (eα.symm (x, i)) = p x)
    (hQ : ∀ y j, Q (eβ.symm (y, j)) = q y) (w : Y → Y → NNReal) :
    blockSchurNorm w P Q A = blockSchurNorm w p q X := by
  have h : blockNorm P Q A = blockNorm p q X :=
    funext fun y ↦ funext fun y' ↦ blockNorm_eq_of_submatrix_eq_kronecker_one hX hP hQ y y'
  rw [blockSchurNorm, blockSchurNorm, h]

/-- **Phases.** A combination `∑ w y • u y` of vectors has norm at most `‖∑ w y f₀ y‖` for scalars
`f₀ y` of the norms of `u y` (`f₀ y = conj (w y) / ‖w y‖ ‖u y‖` when `w y ≠ 0`): a bound on the
scalar sums `∑ w y f₀ y` over the sources `f₀` with `‖f₀ y‖ = ‖u y‖` bounds the vector sums. -/
theorem exists_norm_eq_and_norm_sum_smul_le {E X : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (s : Finset X) (w : X → 𝕜) (u : X → E) :
    ∃ f₀ : X → 𝕜, (∀ y, ‖f₀ y‖ = ‖u y‖) ∧ ‖∑ y ∈ s, w y • u y‖ ≤ ‖∑ y ∈ s, w y * f₀ y‖ := by
  have key : ∀ y, ∃ z : 𝕜, ‖z‖ = ‖u y‖ ∧ w y * z = ((‖w y‖ * ‖u y‖ : ℝ) : 𝕜) := fun y ↦ by
    by_cases hw : w y = 0
    · exact ⟨‖u y‖, by simp, by simp [hw]⟩
    · have hn : (‖w y‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
      refine ⟨(starRingEnd 𝕜) (w y) / ‖w y‖ * ‖u y‖, by simp [norm_ne_zero_iff.2 hw], ?_⟩
      rw [← mul_assoc, mul_div_assoc', RCLike.mul_conj, RCLike.ofReal_mul]
      field_simp
  choose f₀ hf₀ hw using key
  refine ⟨f₀, hf₀, ?_⟩
  rw [Finset.sum_congr rfl fun y _ ↦ hw y, ← RCLike.ofReal_sum, RCLike.norm_ofReal,
    abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ by positivity)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ (norm_smul _ _).le)

end Norm

/-! ### Pairs `X ⊗ₖ 1_κ`, `X ⊗ₖ 1_κ'` -/

section Pair

variable {R : Type*} [CommRing R] {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
  {a b c : Type*} {α β γ α' β' γ' : Type*}

/-- A matrix whose relabelled entries are `[i = j] X x y` is `X ⊗ₖ 1`. -/
theorem submatrix_eq_kronecker_one_of_apply {A : Matrix α β R} {eα : α ≃ a × κ}
    {eβ : β ≃ b × κ} {X : Matrix a b R}
    (h : ∀ x i y j, A (eα.symm (x, i)) (eβ.symm (y, j)) = if i = j then X x y else 0) :
    A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [submatrix_apply, h, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- The entries of a relabelled `X ⊗ₖ 1`. -/
theorem apply_eq_of_submatrix_eq_kronecker_one {A : Matrix α β R} {eα : α ≃ a × κ}
    {eβ : β ≃ b × κ} {X : Matrix a b R} (hX : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1)
    (x : a) (i : κ) (y : b) (j : κ) :
    A (eα.symm (x, i)) (eβ.symm (y, j)) = if i = j then X x y else 0 := by
  have h := congrFun (congrFun hX (x, i)) (y, j)
  simp only [submatrix_apply, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero] at h
  exact h

/-- A matrix acting on each colour of the relabelled vectors as `X` is `X ⊗ₖ 1`. -/
theorem submatrix_eq_kronecker_one_of_mulVec [Fintype b] [Fintype β] {A : Matrix α β R}
    {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {X : Matrix a b R}
    (h : ∀ (v : β → R) x i,
      (A *ᵥ v) (eα.symm (x, i)) = (X *ᵥ fun y ↦ v (eβ.symm (y, i))) x) :
    A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 := by
  classical
  refine submatrix_eq_kronecker_one_of_apply fun x i y j ↦ ?_
  have hx := h (Pi.single (eβ.symm (y, j)) 1) x i
  rw [mulVec_single_one, col_apply] at hx
  rw [hx]
  simp only [mulVec, dotProduct, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff,
    mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Two relabellings equal to `X ⊗ₖ 1` at `κ` and `κ'` for the same `X` form a pair. -/
theorem exists_kronecker_one_of_eq {A : Matrix α β R} {A' : Matrix α' β' R} {eα : α ≃ a × κ}
    {eβ : β ≃ b × κ} {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'} {X : Matrix a b R}
    (h : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1) (h' : A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1) :
    ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1 :=
  ⟨X, h, h'⟩

/-- Products of pairs are pairs. -/
theorem exists_kronecker_one_submatrix_mul [Finite κ] [Finite κ'] [Finite b] [Fintype β]
    [Fintype β'] {A : Matrix α β R} {B : Matrix β γ R}
    {A' : Matrix α' β' R} {B' : Matrix β' γ' R} {eα : α ≃ a × κ} {eβ : β ≃ b × κ}
    {eγ : γ ≃ c × κ} {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'} {eγ' : γ' ≃ c × κ'}
    (hA : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    (hB : ∃ Y : Matrix b c R, B.submatrix eβ.symm eγ.symm = Y ⊗ₖ 1 ∧
      B'.submatrix eβ'.symm eγ'.symm = Y ⊗ₖ 1) :
    ∃ Z : Matrix a c R, (A * B).submatrix eα.symm eγ.symm = Z ⊗ₖ 1 ∧
      (A' * B').submatrix eα'.symm eγ'.symm = Z ⊗ₖ 1 := by
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  cases nonempty_fintype b
  obtain ⟨X, hX, hX'⟩ := hA
  obtain ⟨Y, hY, hY'⟩ := hB
  refine ⟨X * Y, ?_, ?_⟩
  · rw [← submatrix_mul_equiv A B eα.symm eβ.symm eγ.symm, hX, hY, ← mul_kronecker_mul, mul_one]
  · rw [← submatrix_mul_equiv A' B' eα'.symm eβ'.symm eγ'.symm, hX', hY', ← mul_kronecker_mul,
      mul_one]

/-- Sums of pairs are pairs. -/
theorem exists_kronecker_one_submatrix_add {A B : Matrix α β R} {A' B' : Matrix α' β' R}
    {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'}
    (hA : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    (hB : ∃ Y : Matrix a b R, B.submatrix eα.symm eβ.symm = Y ⊗ₖ 1 ∧
      B'.submatrix eα'.symm eβ'.symm = Y ⊗ₖ 1) :
    ∃ Z : Matrix a b R, (A + B).submatrix eα.symm eβ.symm = Z ⊗ₖ 1 ∧
      (A' + B').submatrix eα'.symm eβ'.symm = Z ⊗ₖ 1 := by
  obtain ⟨X, hX, hX'⟩ := hA
  obtain ⟨Y, hY, hY'⟩ := hB
  refine ⟨X + Y, ?_, ?_⟩
  · change A.submatrix _ _ + B.submatrix _ _ = _
    rw [hX, hY, add_kronecker]
  · change A'.submatrix _ _ + B'.submatrix _ _ = _
    rw [hX', hY', add_kronecker]

/-- Differences of pairs are pairs. -/
theorem exists_kronecker_one_submatrix_sub {A B : Matrix α β R} {A' B' : Matrix α' β' R}
    {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'}
    (hA : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    (hB : ∃ Y : Matrix a b R, B.submatrix eα.symm eβ.symm = Y ⊗ₖ 1 ∧
      B'.submatrix eα'.symm eβ'.symm = Y ⊗ₖ 1) :
    ∃ Z : Matrix a b R, (A - B).submatrix eα.symm eβ.symm = Z ⊗ₖ 1 ∧
      (A' - B').submatrix eα'.symm eβ'.symm = Z ⊗ₖ 1 := by
  obtain ⟨X, hX, hX'⟩ := hA
  obtain ⟨Y, hY, hY'⟩ := hB
  refine ⟨X - Y, ?_, ?_⟩
  · change A.submatrix _ _ - B.submatrix _ _ = _
    rw [hX, hY]
    ext
    simp [sub_mul]
  · change A'.submatrix _ _ - B'.submatrix _ _ = _
    rw [hX', hY']
    ext
    simp [sub_mul]

/-- Scalar multiples of pairs are pairs. -/
theorem exists_kronecker_one_submatrix_smul (r : R) {A : Matrix α β R} {A' : Matrix α' β' R}
    {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'}
    (hA : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1) :
    ∃ Z : Matrix a b R, (r • A).submatrix eα.symm eβ.symm = Z ⊗ₖ 1 ∧
      (r • A').submatrix eα'.symm eβ'.symm = Z ⊗ₖ 1 := by
  obtain ⟨X, hX, hX'⟩ := hA
  refine ⟨r • X, ?_, ?_⟩
  · change r • A.submatrix _ _ = _
    rw [hX, smul_kronecker]
  · change r • A'.submatrix _ _ = _
    rw [hX', smul_kronecker]

/-- Adjoints of pairs are pairs. -/
theorem exists_kronecker_one_submatrix_conjTranspose [StarRing R] {A : Matrix α β R}
    {A' : Matrix α' β' R} {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {eα' : α' ≃ a × κ'}
    {eβ' : β' ≃ b × κ'}
    (hA : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1) :
    ∃ Z : Matrix b a R, Aᴴ.submatrix eβ.symm eα.symm = Z ⊗ₖ 1 ∧
      A'ᴴ.submatrix eβ'.symm eα'.symm = Z ⊗ₖ 1 := by
  obtain ⟨X, hX, hX'⟩ := hA
  exact ⟨Xᴴ, by rw [← conjTranspose_submatrix, hX, conjTranspose_kronecker, conjTranspose_one],
    by rw [← conjTranspose_submatrix, hX', conjTranspose_kronecker, conjTranspose_one]⟩

/-- Inverses of pairs are pairs. -/
theorem exists_kronecker_one_submatrix_inv [Finite κ] [Finite κ'] [Finite a] [Fintype β]
    [Fintype β'] {A : Matrix β β R}
    {A' : Matrix β' β' R} [DecidableEq β] [DecidableEq β'] {eβ : β ≃ a × κ}
    {eβ' : β' ≃ a × κ'}
    (hA : ∃ X : Matrix a a R, A.submatrix eβ.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eβ'.symm eβ'.symm = X ⊗ₖ 1) :
    ∃ Z : Matrix a a R, A⁻¹.submatrix eβ.symm eβ.symm = Z ⊗ₖ 1 ∧
      A'⁻¹.submatrix eβ'.symm eβ'.symm = Z ⊗ₖ 1 := by
  classical
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  cases nonempty_fintype a
  obtain ⟨X, hX, hX'⟩ := hA
  exact ⟨X⁻¹, by rw [← inv_submatrix_equiv, hX, inv_kronecker, inv_one],
    by rw [← inv_submatrix_equiv, hX', inv_kronecker, inv_one]⟩

/-- The identity is a pair. -/
theorem exists_kronecker_one_submatrix_one [DecidableEq β] [DecidableEq β']
    (eβ : β ≃ a × κ) (eβ' : β' ≃ a × κ') :
    ∃ Z : Matrix a a R, (1 : Matrix β β R).submatrix eβ.symm eβ.symm = Z ⊗ₖ 1 ∧
      (1 : Matrix β' β' R).submatrix eβ'.symm eβ'.symm = Z ⊗ₖ 1 := by
  classical
  exact ⟨1, by rw [submatrix_one_equiv, one_kronecker_one],
    by rw [submatrix_one_equiv, one_kronecker_one]⟩

/-- A diagonal of colour-blind weights is a pair. -/
theorem exists_kronecker_one_submatrix_diagonal [DecidableEq β]
    [DecidableEq β'] {eβ : β ≃ a × κ} {eβ' : β' ≃ a × κ'} {d : β → R} {d' : β' → R}
    {w : a → R} (hd : ∀ x i, d (eβ.symm (x, i)) = w x) (hd' : ∀ x i, d' (eβ'.symm (x, i)) = w x) :
    ∃ Z : Matrix a a R, (diagonal d).submatrix eβ.symm eβ.symm = Z ⊗ₖ 1 ∧
      (diagonal d').submatrix eβ'.symm eβ'.symm = Z ⊗ₖ 1 := by
  classical
  refine ⟨diagonal w, submatrix_eq_kronecker_one_of_apply fun x i y j ↦ ?_,
    submatrix_eq_kronecker_one_of_apply fun x i y j ↦ ?_⟩
  · simp only [diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, hd]
    by_cases hxy : x = y <;> by_cases hij : i = j <;> simp [hxy, hij]
  · simp only [diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, hd']
    by_cases hxy : x = y <;> by_cases hij : i = j <;> simp [hxy, hij]

/-- Submatrices of pairs along maps acting on the first factor are pairs. -/
theorem exists_kronecker_one_submatrix_submatrix {α₂ β₂ α₂' β₂' a₂ b₂ : Type*}
    {A : Matrix α β R} {A' : Matrix α' β' R} {eα : α ≃ a × κ} {eβ : β ≃ b × κ}
    {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'} {eα₂ : α₂ ≃ a₂ × κ} {eβ₂ : β₂ ≃ b₂ × κ}
    {eα₂' : α₂' ≃ a₂ × κ'} {eβ₂' : β₂' ≃ b₂ × κ'}
    (hA : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    {f : α₂ → α} {g : β₂ → β} {f' : α₂' → α'} {g' : β₂' → β'} {f₀ : a₂ → a} {g₀ : b₂ → b}
    (hf : ∀ x i, f (eα₂.symm (x, i)) = eα.symm (f₀ x, i))
    (hg : ∀ y j, g (eβ₂.symm (y, j)) = eβ.symm (g₀ y, j))
    (hf' : ∀ x i, f' (eα₂'.symm (x, i)) = eα'.symm (f₀ x, i))
    (hg' : ∀ y j, g' (eβ₂'.symm (y, j)) = eβ'.symm (g₀ y, j)) :
    ∃ Z : Matrix a₂ b₂ R, (A.submatrix f g).submatrix eα₂.symm eβ₂.symm = Z ⊗ₖ 1 ∧
      (A'.submatrix f' g').submatrix eα₂'.symm eβ₂'.symm = Z ⊗ₖ 1 := by
  obtain ⟨X, hX, hX'⟩ := hA
  refine ⟨X.submatrix f₀ g₀, submatrix_eq_kronecker_one_of_apply fun x i y j ↦ ?_,
    submatrix_eq_kronecker_one_of_apply fun x i y j ↦ ?_⟩
  · have h := congrFun (congrFun hX (f₀ x, i)) (g₀ y, j)
    simp only [submatrix_apply, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero] at h
    simp only [submatrix_apply, hf, hg, h]
  · have h := congrFun (congrFun hX' (f₀ x, i)) (g₀ y, j)
    simp only [submatrix_apply, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero] at h
    simp only [submatrix_apply, hf', hg', h]

/-- A relabelled `X ⊗ₖ 1` acts on each colour of the relabelled vectors as `X`. -/
theorem mulVec_apply_eq_mulVec_of_submatrix_eq_kronecker_one [Fintype b] [Fintype β]
    [Finite κ] {A : Matrix α β R} {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {X : Matrix a b R}
    (hA : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1) (v : β → R) (x : a) (i : κ) :
    (A *ᵥ v) (eα.symm (x, i)) = (X *ᵥ fun y ↦ v (eβ.symm (y, i))) x := by
  cases nonempty_fintype κ
  have h : A = (X ⊗ₖ 1).submatrix eα eβ := by
    rw [← hA, submatrix_submatrix]
    simp
  rw [h, submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact kronecker_one_mulVec_apply X _ x i

/-- A matrix applied to the values of `B v` along `r` is `A (B relabelled along r)` applied to
`v`. -/
theorem mulVec_mulVec_comp [Fintype β] (A : Matrix α β R) (B : Matrix γ γ' R)
    [Fintype γ'] (r : β → γ) (v : γ' → R) :
    (A *ᵥ fun b ↦ (B *ᵥ v) (r b)) = (A * B.submatrix r id) *ᵥ v := by
  rw [← mulVec_mulVec]
  rfl

/-- On a vector living on the columns `(c, ·)`, a relabelled `X ⊗ₖ 1` acts on each colour as
multiplication by the entry `X x c`. -/
theorem mulVec_apply_eq_mul_of_submatrix_eq_kronecker_one [Fintype b] [Fintype κ]
    {A : Matrix α (b × κ) R} {eα : α ≃ a × κ} {X : Matrix a b R}
    (hA : A.submatrix eα.symm (Equiv.refl (b × κ)).symm = X ⊗ₖ 1) {c : b} {v : b × κ → R}
    (hv : ∀ r, v r ≠ 0 → r.1 = c) (x : a) (i : κ) :
    (A *ᵥ v) (eα.symm (x, i)) = X x c * v (c, i) := by
  have h : ∀ y j, A (eα.symm (x, i)) (y, j) = if i = j then X x y else 0 :=
    fun y j ↦ apply_eq_of_submatrix_eq_kronecker_one hA x i y j
  rw [mulVec, dotProduct, Finset.sum_eq_single (c, i) (fun r _ hr ↦ ?_) (by simp)]
  · simp [h]
  obtain ⟨y, j⟩ := r
  by_cases hv0 : v (y, j) = 0
  · rw [hv0, mul_zero]
  · obtain rfl : y = c := hv _ hv0
    have hij : i ≠ j := fun hij ↦ hr (by rw [hij])
    simp [h, hij]

end Pair

/-! ### Transfer of pairings and coercivity from one colour -/

section Transfer

variable {𝕜 : Type*} [RCLike 𝕜] {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
  {a b α β α' β' : Type*}

/-- A relabelled `X ⊗ₖ 1` pairs colour by colour: `⟨J, A f⟩ = ∑_i ⟨J_i, X f_i⟩`. -/
theorem star_dotProduct_mulVec_eq_sum_of_submatrix_eq_kronecker_one [Fintype α] [Fintype β]
    [Fintype a] [Fintype b] [Fintype κ] {A : Matrix α β 𝕜} {eα : α ≃ a × κ} {eβ : β ≃ b × κ}
    {X : Matrix a b 𝕜} (hA : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1) (J : α → 𝕜) (f : β → 𝕜) :
    star J ⬝ᵥ (A *ᵥ f) =
      ∑ i, star (fun x ↦ J (eα.symm (x, i))) ⬝ᵥ (X *ᵥ fun y ↦ f (eβ.symm (y, i))) := by
  rw [dotProduct, ← eα.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, Pi.star_apply, mulVec_apply_eq_mulVec_of_submatrix_eq_kronecker_one hA]

/-- On the vectors carried by one colour `j₀`, a relabelled `X ⊗ₖ 1` pairs as `X`. -/
theorem star_dotProduct_mulVec_single_colour [Fintype α] [Fintype β] [Fintype a] [Fintype b]
    [Finite κ] {A : Matrix α β 𝕜} {eα : α ≃ a × κ} {eβ : β ≃ b × κ} {X : Matrix a b 𝕜}
    (hA : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1) (j₀ : κ) (u : a → 𝕜) (g : b → 𝕜) :
    star (fun r ↦ if (eα r).2 = j₀ then u (eα r).1 else 0) ⬝ᵥ
        (A *ᵥ fun s ↦ if (eβ s).2 = j₀ then g (eβ s).1 else 0) = star u ⬝ᵥ (X *ᵥ g) := by
  cases nonempty_fintype κ
  rw [star_dotProduct_mulVec_eq_sum_of_submatrix_eq_kronecker_one hA,
    Fintype.sum_eq_single j₀ fun j hj ↦ by simp [hj, dotProduct]]
  simp

/-- A sum over the vector carried by one colour `j₀` is the sum over that colour. -/
theorem sum_single_colour {M : Type*} [AddCommMonoid M] [Fintype α] [Fintype a] [Finite κ]
    (eα : α ≃ a × κ) (j₀ : κ) (φ : α → 𝕜 → M) (hφ : ∀ r, φ r 0 = 0) (u : a → 𝕜) :
    ∑ r, φ r (if (eα r).2 = j₀ then u (eα r).1 else 0) = ∑ x, φ (eα.symm (x, j₀)) (u x) := by
  cases nonempty_fintype κ
  rw [← eα.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_eq_single j₀ fun j hj ↦ by simp [hj, hφ]]
  simp

/-- **Coercivity transfers from one colour**: if `A'` relabelled is `X ⊗ₖ 1_κ'` (`κ'` nonempty)
and `‖v‖² ≤ C re ⟨v, A' v⟩` for all `v`, then the same holds for `A` relabelled `X ⊗ₖ 1_κ`. -/
theorem sum_norm_sq_le_re_star_dotProduct_mulVec_of_kronecker [Fintype α] [Fintype α']
    [Finite a] [Finite κ] [Finite κ'] [Nonempty κ'] {A : Matrix α α 𝕜} {A' : Matrix α' α' 𝕜}
    {eα : α ≃ a × κ} {eα' : α' ≃ a × κ'} {X : Matrix a a 𝕜}
    (hA : A.submatrix eα.symm eα.symm = X ⊗ₖ 1) (hA' : A'.submatrix eα'.symm eα'.symm = X ⊗ₖ 1)
    {C : ℝ} (H : ∀ v : α' → 𝕜, ∑ r, ‖v r‖ ^ 2 ≤ C * RCLike.re (star v ⬝ᵥ (A' *ᵥ v)))
    (v : α → 𝕜) : ∑ r, ‖v r‖ ^ 2 ≤ C * RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
  cases nonempty_fintype a
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  obtain ⟨j₀⟩ := ‹Nonempty κ'›
  have hX : ∀ i, ∑ x, ‖v (eα.symm (x, i))‖ ^ 2 ≤ C * RCLike.re
      (star (fun x ↦ v (eα.symm (x, i))) ⬝ᵥ (X *ᵥ fun y ↦ v (eα.symm (y, i)))) := fun i ↦ by
    have h := H fun r ↦ if (eα' r).2 = j₀ then v (eα.symm ((eα' r).1, i)) else 0
    rwa [star_dotProduct_mulVec_single_colour hA' j₀ (fun x ↦ v (eα.symm (x, i)))
      (fun x ↦ v (eα.symm (x, i))), sum_single_colour eα' j₀ (fun _ z ↦ ‖z‖ ^ 2)
      (fun _ ↦ by simp) (fun x ↦ v (eα.symm (x, i)))] at h
  rw [star_dotProduct_mulVec_eq_sum_of_submatrix_eq_kronecker_one hA, map_sum, Finset.mul_sum,
    ← eα.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ ↦ hX i

/-- **Pairing bounds transfer from one colour**: if `A'` relabelled is `X ⊗ₖ 1_κ'` (`κ'`
nonempty) and `|⟨J, A' f⟩| ≤ K ‖J‖_V ‖f‖_W` for all `J`, `f` supported in `P_α'`, `P_β'`, then
the same holds for `A` relabelled `X ⊗ₖ 1_κ`, the supports and the weights reading the first
factor (Cauchy–Schwarz over the colours). -/
theorem norm_star_dotProduct_mulVec_le_of_kronecker [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] [Finite a] [Finite b] [Finite κ] [Finite κ'] [Nonempty κ']
    {A : Matrix α β 𝕜} {A' : Matrix α' β' 𝕜} {eα : α ≃ a × κ} {eβ : β ≃ b × κ}
    {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'} {X : Matrix a b 𝕜}
    (hA : A.submatrix eα.symm eβ.symm = X ⊗ₖ 1) (hA' : A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    {Pα : α → Prop} {Pα' : α' → Prop} {Pβ : β → Prop} {Pβ' : β' → Prop}
    (hPα : ∀ x i j, Pα (eα.symm (x, i)) → Pα' (eα'.symm (x, j)))
    (hPβ : ∀ y i j, Pβ (eβ.symm (y, i)) → Pβ' (eβ'.symm (y, j)))
    {V : α → ℝ} {V' : α' → ℝ} (hV : ∀ x i j, V (eα.symm (x, i)) = V' (eα'.symm (x, j)))
    (hV0 : ∀ r, 0 ≤ V r)
    {W : β → ℝ} {W' : β' → ℝ} (hW : ∀ y i j, W (eβ.symm (y, i)) = W' (eβ'.symm (y, j)))
    (hW0 : ∀ s, 0 ≤ W s) {K : ℝ} (hK : 0 ≤ K)
    (H : ∀ (J : α' → 𝕜) (f : β' → 𝕜), (∀ r, J r ≠ 0 → Pα' r) → (∀ s, f s ≠ 0 → Pβ' s) →
      ‖star J ⬝ᵥ (A' *ᵥ f)‖ ≤ K * (√(∑ r, V' r * ‖J r‖ ^ 2) * √(∑ s, W' s * ‖f s‖ ^ 2)))
    (J : α → 𝕜) (f : β → 𝕜) (hJ : ∀ r, J r ≠ 0 → Pα r) (hf : ∀ s, f s ≠ 0 → Pβ s) :
    ‖star J ⬝ᵥ (A *ᵥ f)‖ ≤ K * (√(∑ r, V r * ‖J r‖ ^ 2) * √(∑ s, W s * ‖f s‖ ^ 2)) := by
  cases nonempty_fintype a
  cases nonempty_fintype b
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  obtain ⟨j₀⟩ := ‹Nonempty κ'›
  have hX : ∀ i, ‖star (fun x ↦ J (eα.symm (x, i))) ⬝ᵥ (X *ᵥ fun y ↦ f (eβ.symm (y, i)))‖ ≤
      K * (√(∑ x, V (eα.symm (x, i)) * ‖J (eα.symm (x, i))‖ ^ 2) *
        √(∑ y, W (eβ.symm (y, i)) * ‖f (eβ.symm (y, i))‖ ^ 2)) := fun i ↦ by
    have h := H (fun r ↦ if (eα' r).2 = j₀ then J (eα.symm ((eα' r).1, i)) else 0)
      (fun s ↦ if (eβ' s).2 = j₀ then f (eβ.symm ((eβ' s).1, i)) else 0)
      (fun r hr ↦ by
        rw [← eα'.symm_apply_apply r]
        split_ifs at hr with hj
        · exact hPα _ i _ (hJ _ hr)
        · exact absurd rfl hr)
      (fun s hs ↦ by
        rw [← eβ'.symm_apply_apply s]
        split_ifs at hs with hj
        · exact hPβ _ i _ (hf _ hs)
        · exact absurd rfl hs)
    rw [star_dotProduct_mulVec_single_colour hA' j₀ (fun x ↦ J (eα.symm (x, i)))
      (fun y ↦ f (eβ.symm (y, i))), sum_single_colour eα' j₀ (fun r z ↦ V' r * ‖z‖ ^ 2)
      (fun _ ↦ by simp) (fun x ↦ J (eα.symm (x, i))), sum_single_colour eβ' j₀
      (fun s z ↦ W' s * ‖z‖ ^ 2) (fun _ ↦ by simp) (fun y ↦ f (eβ.symm (y, i)))] at h
    have hV' : ∀ x, V' (eα'.symm (x, j₀)) = V (eα.symm (x, i)) := fun x ↦ (hV x i j₀).symm
    have hW' : ∀ y, W' (eβ'.symm (y, j₀)) = W (eβ.symm (y, i)) := fun y ↦ (hW y i j₀).symm
    simpa only [hV', hW'] using h
  have hsJ : ∑ r, V r * ‖J r‖ ^ 2 =
      ∑ i, ∑ x, V (eα.symm (x, i)) * ‖J (eα.symm (x, i))‖ ^ 2 := by
    rw [← eα.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hsf : ∑ s, W s * ‖f s‖ ^ 2 =
      ∑ i, ∑ y, W (eβ.symm (y, i)) * ‖f (eβ.symm (y, i))‖ ^ 2 := by
    rw [← eβ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [star_dotProduct_mulVec_eq_sum_of_submatrix_eq_kronecker_one hA, hsJ, hsf]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hX i).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_) hK
  congr 2 <;> refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt ?_
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hV0 _) (by positivity)
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hW0 _) (by positivity)

end Transfer

end Matrix
