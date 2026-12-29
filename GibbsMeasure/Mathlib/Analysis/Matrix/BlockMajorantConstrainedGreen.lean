/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# Sup block bounds of constrained Green operators with moving constraints

For a matrix `A : Matrix ι ι 𝕜` and a constraint `C : Matrix κ ι 𝕜`, the constrained Green operator
`K_C(A) = (1 - H C) A = A - A Cᴴ (C A Cᴴ)⁻¹ C A` (`H = Matrix.constrainedMinimizer A C`,
`Matrix.one_sub_constrainedMinimizer_mul_mul`) is bounded here in the block majorant norm
`‖·‖_w` (`Matrix.blockMajorantNorm`, the block Schur norm of the `ℓ^∞ → ℓ^∞` operator norms of the
blocks), with an arbitrary output map `D` (a value read-out, a difference, a scaling):

* `Matrix.blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le`:
  `‖D K_C(A)‖ ≤ ‖D A‖ (1 + ‖Cᴴ‖ ‖(C A Cᴴ)⁻¹‖ ‖C‖ ‖A‖)`. The two orientations `‖C‖`, `‖Cᴴ‖` are
  separate: the `ℓ^∞` block norm is not invariant under the adjoint.
* `Matrix.blockMajorantNorm_mul_mul_sub_le`: `‖B A Z - B₀ A₀ Z₀‖` is at most the three products of
  the telescoping identity `(B - B₀) A Z + B₀ (A - A₀) Z + B₀ A₀ (Z - Z₀)`, with independent
  factors.
* `Matrix.blockMajorantNorm_inv_add_sub_inv_le`: `‖(F + V)⁻¹ - F⁻¹‖ ≤ 2 ‖F⁻¹‖² ‖V‖` for
  `‖V‖ ‖F⁻¹‖ ≤ 1/2`, from the Neumann bound
  `Matrix.isUnit_det_add_and_blockMajorantNorm_inv_add_le`.
* `Matrix.isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le`: the
  **moving constraint**. Against a reference `(A₀, C₀)` whose Gram matrix `C₀ A₀ C₀ᴴ` is invertible,
  with `‖A₀‖ ≤ a₀`, `‖C₀‖ ≤ y₀`, `‖C₀ᴴ‖ ≤ z₀`, `‖(C₀ A₀ C₀ᴴ)⁻¹‖ ≤ c₀`, and differences
  `‖A - A₀‖ ≤ d_a`, `‖C - C₀‖ ≤ d_y`, `‖Cᴴ - C₀ᴴ‖ ≤ d_z` with
  `(d_y (a₀ + d_a) (z₀ + d_z) + y₀ d_a (z₀ + d_z) + y₀ a₀ d_z) c₀ ≤ 1/2`, the Gram matrix
  `C A Cᴴ` is invertible, `‖(C A Cᴴ)⁻¹‖ ≤ 2 c₀`, and for every `D` with `‖D A‖ ≤ b`
  `‖D K_C(A)‖ ≤ b (1 + (z₀ + d_z) 2 c₀ (y₀ + d_y) (a₀ + d_a))`. Both rows of the constraint move;
  none is replaced by its reference value.
* `Matrix.isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le_witness`:
  every hypothesis at once, with a moving row (`C ≠ C₀`), a moving form (`A ≠ A₀`) and a rank-one
  constraint on a two-dimensional space.

The scaled operator is of the same form: for invertible `S`, `S⁻¹ K_C(G) S⁻ᴴ = K_{C S}(S⁻¹ G S⁻ᴴ)`
(`Matrix.inv_mul_one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_inv`), so weighted
(graded) sup norms are the block majorant norms of the scaled data.

Searched (carrier and pinned Mathlib): the `ℓ²` block Schur instances
(`Matrix.l2_blockSchurNorm_inv_add_sub_inv_le`,
`Matrix.l2_blockSchurNorm_mul_mul_conjTranspose_sub_le` in
`GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurPerturbation`) use the adjoint invariance of the
`ℓ²` norm; no `ℓ^∞` block bound of a constrained Green operator, of a product difference or of
an inverse difference exists. `Matrix.constrainedMinimizer_mul_left` rescales the constraint
values; the rescaling of the sites is
`Matrix.inv_mul_one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_inv`.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {w : Y → Y → ℝ≥0}

/-- **The three differences of a product in the block majorant norm**, with independent factors:
`‖B A Z - B₀ A₀ Z₀‖ ≤ ‖B - B₀‖ ‖A‖ ‖Z‖ + ‖B₀‖ ‖A - A₀‖ ‖Z‖ + ‖B₀‖ ‖A₀‖ ‖Z - Z₀‖`. -/
theorem blockMajorantNorm_mul_mul_sub_le {l m n o R : Type*} [Fintype l] [Fintype m] [Fintype n]
    [Fintype o] [NormedRing R] (hw : ∀ i j k, w i k ≤ w i j * w j k) (pl : l → Y) (pm : m → Y)
    (pn : n → Y) (po : o → Y) (B B₀ : Matrix l m R) (A A₀ : Matrix m n R) (Z Z₀ : Matrix n o R) :
    blockMajorantNorm w pl po (B * A * Z - B₀ * A₀ * Z₀) ≤
      blockMajorantNorm w pl pm (B - B₀) * blockMajorantNorm w pm pn A *
          blockMajorantNorm w pn po Z +
        blockMajorantNorm w pl pm B₀ * blockMajorantNorm w pm pn (A - A₀) *
          blockMajorantNorm w pn po Z +
        blockMajorantNorm w pl pm B₀ * blockMajorantNorm w pm pn A₀ *
          blockMajorantNorm w pn po (Z - Z₀) := by
  have hprod (X : Matrix l m R) (X' : Matrix m n R) (X'' : Matrix n o R) :
      blockMajorantNorm w pl po (X * X' * X'') ≤
        blockMajorantNorm w pl pm X * blockMajorantNorm w pm pn X' *
          blockMajorantNorm w pn po X'' :=
    (blockMajorantNorm_mul_le hw pl pn po _ _).trans
      (mul_le_mul' (blockMajorantNorm_mul_le hw pl pm pn _ _) le_rfl)
  have heq : B * A * Z - B₀ * A₀ * Z₀ =
      (B - B₀) * A * Z + B₀ * (A - A₀) * Z + B₀ * A₀ * (Z - Z₀) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [heq]
  exact (blockMajorantNorm_add_le _ _).trans (add_le_add ((blockMajorantNorm_add_le _ _).trans
    (add_le_add (hprod _ _ _) (hprod _ _ _))) (hprod _ _ _))

/-- `‖X‖ ≤ x + d` from a reference bound `‖X₀‖ ≤ x` and a difference bound `‖X - X₀‖ ≤ d`. -/
theorem blockMajorantNorm_le_add_of_sub_le {m n R : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R] {p : m → Y} {q : n → Y} {X X₀ : Matrix m n R} {x d : ℝ≥0}
    (h₀ : blockMajorantNorm w p q X₀ ≤ x) (hd : blockMajorantNorm w p q (X - X₀) ≤ d) :
    blockMajorantNorm w p q X ≤ x + d := by
  have h := blockMajorantNorm_add_le (w := w) (p := p) (q := q) X₀ (X - X₀)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add h₀ hd)

/-- **One block**: for a subsingleton block type, the block majorant norm is at most any bound on
the row sums `∑_b ‖A a b‖` (diagonal weights at most one). -/
theorem blockMajorantNorm_le_of_subsingleton [Subsingleton Y] {m n R : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup R] {p : m → Y} {q : n → Y} (hwd : ∀ y, w y y ≤ 1)
    {A : Matrix m n R} {c : ℝ≥0} (h : ∀ a, ∑ b, ‖A a b‖ ≤ c) :
    blockMajorantNorm w p q A ≤ c :=
  NNReal.coe_le_coe.1 (blockMajorantNorm_le_of_diag hwd c.2 fun y y' ↦ by
    rw [ite_eq_left (Subsingleton.elim y y'), mul_one]
    refine blockMajorant_le c.2 fun a _ ↦ ?_
    rw [Finset.filter_true_of_mem fun b _ ↦ Subsingleton.elim (q b) y']
    exact h a)

section Field

variable {ι κ δ 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq ι] [DecidableEq κ]
  [NormedField 𝕜] [StarRing 𝕜]

/-- **The constrained Green operator in the block majorant norm**, for every output map `D`:
`‖D K_C(A)‖ ≤ ‖D A‖ (1 + ‖Cᴴ‖ ‖(C A Cᴴ)⁻¹‖ ‖C‖ ‖A‖)`, `K_C(A) = (1 - H C) A`,
`H = constrainedMinimizer A C`, from `D K_C(A) = D A - (D A) Cᴴ (C A Cᴴ)⁻¹ C A`
(`Matrix.one_sub_constrainedMinimizer_mul_mul`) and the product rule. No invertibility is
assumed. -/
theorem blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (pD : δ → Y) (pI : ι → Y) (pK : κ → Y)
    (D : Matrix δ ι 𝕜) (A : Matrix ι ι 𝕜) (C : Matrix κ ι 𝕜) :
    blockMajorantNorm w pD pI (D * ((1 - constrainedMinimizer A C * C) * A)) ≤
      blockMajorantNorm w pD pI (D * A) *
        (1 + blockMajorantNorm w pI pK Cᴴ * blockMajorantNorm w pK pK (C * A * Cᴴ)⁻¹ *
          blockMajorantNorm w pK pI C * blockMajorantNorm w pI pI A) := by
  have heq : D * ((1 - constrainedMinimizer A C * C) * A) =
      D * A - D * A * Cᴴ * (C * A * Cᴴ)⁻¹ * C * A := by
    rw [one_sub_constrainedMinimizer_mul_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  have h5 : blockMajorantNorm w pD pI (D * A * Cᴴ * (C * A * Cᴴ)⁻¹ * C * A) ≤
      blockMajorantNorm w pD pI (D * A) * blockMajorantNorm w pI pK Cᴴ *
        blockMajorantNorm w pK pK (C * A * Cᴴ)⁻¹ * blockMajorantNorm w pK pI C *
          blockMajorantNorm w pI pI A :=
    (blockMajorantNorm_mul_le hw pD pI pI _ _).trans (mul_le_mul'
      ((blockMajorantNorm_mul_le hw pD pK pI _ _).trans (mul_le_mul'
        ((blockMajorantNorm_mul_le hw pD pK pK _ _).trans (mul_le_mul'
          (blockMajorantNorm_mul_le hw pD pI pK _ _) le_rfl)) le_rfl)) le_rfl)
  rw [heq]
  refine (blockMajorantNorm_sub_le _ _).trans ((add_le_add le_rfl h5).trans_eq ?_)
  ring

omit [StarRing 𝕜] in
/-- **The inverse difference in the block majorant norm**: `‖(F + V)⁻¹ - F⁻¹‖ ≤ 2 ‖F⁻¹‖² ‖V‖`
for `‖V‖ ‖F⁻¹‖ ≤ 1/2` (weights at least one, at most one on the diagonal, submultiplicative),
from `(F + V)⁻¹ - F⁻¹ = -(F + V)⁻¹ V F⁻¹` and the Neumann bound
`Matrix.isUnit_det_add_and_blockMajorantNorm_inv_add_le`. -/
theorem blockMajorantNorm_inv_add_sub_inv_le (hw1 : ∀ y y', 1 ≤ w y y') (hwd : ∀ y, w y y ≤ 1)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) {p : ι → Y} {F V : Matrix ι ι 𝕜}
    (hF : IsUnit F.det) (hV : blockMajorantNorm w p p V * blockMajorantNorm w p p F⁻¹ ≤ 1 / 2) :
    blockMajorantNorm w p p ((F + V)⁻¹ - F⁻¹) ≤
      2 * blockMajorantNorm w p p F⁻¹ ^ 2 * blockMajorantNorm w p p V := by
  obtain ⟨hFV, hN⟩ := isUnit_det_add_and_blockMajorantNorm_inv_add_le hw1 hwd hw hF hV
  have heq : (F + V)⁻¹ - F⁻¹ = -((F + V)⁻¹ * V * F⁻¹) := by
    have h := inv_sub_inv (A := F + V) (B := F)
      (iff_of_true ((isUnit_iff_isUnit_det _).2 hFV) ((isUnit_iff_isUnit_det _).2 hF))
    rw [show F - (F + V) = -V by abel, mul_neg, neg_mul] at h
    exact h
  rw [heq, blockMajorantNorm_neg]
  calc
    _ ≤ blockMajorantNorm w p p ((F + V)⁻¹ * V) * blockMajorantNorm w p p F⁻¹ :=
      blockMajorantNorm_mul_le hw p p p _ _
    _ ≤ (2 * blockMajorantNorm w p p F⁻¹ * blockMajorantNorm w p p V) *
        blockMajorantNorm w p p F⁻¹ :=
      mul_le_mul_of_nonneg_right
        ((blockMajorantNorm_mul_le hw p p p _ _).trans
          (mul_le_mul_of_nonneg_right hN zero_le)) zero_le
    _ = _ := by ring

/-- **Rescaling the sites**: for an invertible `S`, `S⁻¹ K_C(G) S⁻ᴴ = K_{C S}(S⁻¹ G S⁻ᴴ)`, where
`K_C(G) = (1 - H C) G`, `H = constrainedMinimizer G C`. Weighted norms of `K_C(G)` are therefore
the norms of the constrained Green operator of the scaled data. -/
theorem inv_mul_one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_inv
    {G S : Matrix ι ι 𝕜} (C : Matrix κ ι 𝕜) (hS : IsUnit S.det) :
    S⁻¹ * ((1 - constrainedMinimizer G C * C) * G) * (S⁻¹)ᴴ =
      (1 - constrainedMinimizer (S⁻¹ * G * (S⁻¹)ᴴ) (C * S) * (C * S)) *
        (S⁻¹ * G * (S⁻¹)ᴴ) := by
  have h1 : (S⁻¹)ᴴ * Sᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ hS, conjTranspose_one]
  have h2 : S * S⁻¹ = 1 := mul_nonsing_inv _ hS
  have hΓ : C * S * (S⁻¹ * G * (S⁻¹)ᴴ) * (Sᴴ * Cᴴ) = C * G * Cᴴ := by
    calc C * S * (S⁻¹ * G * (S⁻¹)ᴴ) * (Sᴴ * Cᴴ) = C * (S * S⁻¹) * G * ((S⁻¹)ᴴ * Sᴴ) * Cᴴ := by
          simp only [Matrix.mul_assoc]
      _ = C * G * Cᴴ := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]
  rw [one_sub_constrainedMinimizer_mul_mul, one_sub_constrainedMinimizer_mul_mul,
    conjTranspose_mul, hΓ, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  calc S⁻¹ * (G * Cᴴ * (C * G * Cᴴ)⁻¹ * C * G) * (S⁻¹)ᴴ =
        S⁻¹ * G * ((S⁻¹)ᴴ * Sᴴ) * Cᴴ * (C * G * Cᴴ)⁻¹ * C * (S * S⁻¹) * G * (S⁻¹)ᴴ := by
        rw [h1, h2]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The moving constraint in the block majorant norm.** Reference data `A₀`, `C₀` with an
invertible Gram matrix `C₀ A₀ C₀ᴴ`, `‖A₀‖ ≤ a₀`, `‖C₀‖ ≤ y₀`, `‖C₀ᴴ‖ ≤ z₀`,
`‖(C₀ A₀ C₀ᴴ)⁻¹‖ ≤ c₀`; differences `‖A - A₀‖ ≤ d_a`, `‖C - C₀‖ ≤ d_y`, `‖Cᴴ - C₀ᴴ‖ ≤ d_z` (both
orientations of the moving rows); the smallness
`(d_y (a₀ + d_a) (z₀ + d_z) + y₀ d_a (z₀ + d_z) + y₀ a₀ d_z) c₀ ≤ 1/2`. Then the Gram matrix
`C A Cᴴ` is invertible, `‖(C A Cᴴ)⁻¹‖ ≤ 2 c₀`, and for every output map `D` with `‖D A‖ ≤ b`,
`‖D K_C(A)‖ ≤ b (1 + (z₀ + d_z) 2 c₀ (y₀ + d_y) (a₀ + d_a))`. The Gram difference is bounded by
`Matrix.blockMajorantNorm_mul_mul_sub_le`, the inverse by the Neumann bound
`Matrix.isUnit_det_add_and_blockMajorantNorm_inv_add_le`, the operator by
`Matrix.blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le`. -/
theorem isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le
    (hw1 : ∀ y y', 1 ≤ w y y') (hwd : ∀ y, w y y ≤ 1) (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {pD : δ → Y} {pI : ι → Y} {pK : κ → Y} {D : Matrix δ ι 𝕜} {A A₀ : Matrix ι ι 𝕜}
    {C C₀ : Matrix κ ι 𝕜} {a₀ y₀ z₀ c₀ da dy dz b : ℝ≥0}
    (hΓ₀ : IsUnit (C₀ * A₀ * C₀ᴴ).det) (ha₀ : blockMajorantNorm w pI pI A₀ ≤ a₀)
    (hy₀ : blockMajorantNorm w pK pI C₀ ≤ y₀) (hz₀ : blockMajorantNorm w pI pK C₀ᴴ ≤ z₀)
    (hc₀ : blockMajorantNorm w pK pK (C₀ * A₀ * C₀ᴴ)⁻¹ ≤ c₀)
    (hda : blockMajorantNorm w pI pI (A - A₀) ≤ da)
    (hdy : blockMajorantNorm w pK pI (C - C₀) ≤ dy)
    (hdz : blockMajorantNorm w pI pK (Cᴴ - C₀ᴴ) ≤ dz)
    (hsmall : (dy * (a₀ + da) * (z₀ + dz) + y₀ * da * (z₀ + dz) + y₀ * a₀ * dz) * c₀ ≤ 1 / 2)
    (hb : blockMajorantNorm w pD pI (D * A) ≤ b) :
    IsUnit (C * A * Cᴴ).det ∧ blockMajorantNorm w pK pK (C * A * Cᴴ)⁻¹ ≤ 2 * c₀ ∧
      blockMajorantNorm w pD pI (D * ((1 - constrainedMinimizer A C * C) * A)) ≤
        b * (1 + (z₀ + dz) * (2 * c₀) * (y₀ + dy) * (a₀ + da)) := by
  have hA := blockMajorantNorm_le_add_of_sub_le ha₀ hda
  have hC := blockMajorantNorm_le_add_of_sub_le hy₀ hdy
  have hCh := blockMajorantNorm_le_add_of_sub_le hz₀ hdz
  have hdiff : blockMajorantNorm w pK pK (C * A * Cᴴ - C₀ * A₀ * C₀ᴴ) ≤
      dy * (a₀ + da) * (z₀ + dz) + y₀ * da * (z₀ + dz) + y₀ * a₀ * dz :=
    (blockMajorantNorm_mul_mul_sub_le hw pK pI pI pK C C₀ A A₀ Cᴴ C₀ᴴ).trans
      (add_le_add (add_le_add (mul_le_mul' (mul_le_mul' hdy hA) hCh)
        (mul_le_mul' (mul_le_mul' hy₀ hda) hCh)) (mul_le_mul' (mul_le_mul' hy₀ ha₀) hdz))
  have hV : blockMajorantNorm w pK pK (C * A * Cᴴ - C₀ * A₀ * C₀ᴴ) *
      blockMajorantNorm w pK pK (C₀ * A₀ * C₀ᴴ)⁻¹ ≤ 1 / 2 :=
    (mul_le_mul' hdiff hc₀).trans hsmall
  have hN := isUnit_det_add_and_blockMajorantNorm_inv_add_le hw1 hwd hw hΓ₀ hV
  rw [add_sub_cancel] at hN
  have hinv : blockMajorantNorm w pK pK (C * A * Cᴴ)⁻¹ ≤ 2 * c₀ :=
    hN.2.trans (mul_le_mul' le_rfl hc₀)
  refine ⟨hN.1, hinv, (blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le hw pD pI pK
    D A C).trans (mul_le_mul' hb (add_le_add le_rfl ?_))⟩
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' hCh hinv) hC) hA

end Field

/-- **Joint witness of the hypotheses of
`Matrix.isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le`** with a
moving row and a moving form: on `Fin 2 → ℝ` with one block and unit weights, the reference
`A₀ = 1`, `C₀ = (1 0)`, the moved data `A = 1 + 10⁻¹ • 1`, `C = (1 0) + 10⁻¹ • (0 1)` (a constraint
of rank one), `D = 1`, `a₀ = y₀ = z₀ = c₀ = 1`, `d_a = d_y = d_z = 10⁻¹`, `b = 1 + 10⁻¹` satisfy
every hypothesis together (the smallness is `0.331 ≤ 1/2`), and the conclusion follows. -/
theorem isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le_witness :
    IsUnit (((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) + (10⁻¹ : ℝ) • !![0, 1]) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (10⁻¹ : ℝ) • 1) *
        ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) + (10⁻¹ : ℝ) • !![0, 1])ᴴ).det ∧
      blockMajorantNorm (fun _ _ : Unit ↦ (1 : ℝ≥0)) (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ ())
        ((((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) + (10⁻¹ : ℝ) • !![0, 1]) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (10⁻¹ : ℝ) • 1) *
          ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) + (10⁻¹ : ℝ) • !![0, 1])ᴴ)⁻¹) ≤ 2 * 1 ∧
      blockMajorantNorm (fun _ _ : Unit ↦ (1 : ℝ≥0)) (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ())
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *
          ((1 - constrainedMinimizer ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (10⁻¹ : ℝ) • 1)
              ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) + (10⁻¹ : ℝ) • !![0, 1]) *
            ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) + (10⁻¹ : ℝ) • !![0, 1])) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (10⁻¹ : ℝ) • 1))) ≤
        (1 + 10⁻¹) * (1 + (1 + 10⁻¹) * (2 * 1) * (1 + 10⁻¹) * (1 + 10⁻¹)) := by
  have hw1 : ∀ y y' : Unit, (1 : ℝ≥0) ≤ (fun _ _ : Unit ↦ (1 : ℝ≥0)) y y' := fun _ _ ↦ le_rfl
  have hwd : ∀ y : Unit, (fun _ _ : Unit ↦ (1 : ℝ≥0)) y y ≤ 1 := fun _ ↦ le_rfl
  have hw : ∀ i j k : Unit, (fun _ _ : Unit ↦ (1 : ℝ≥0)) i k ≤
      (fun _ _ : Unit ↦ (1 : ℝ≥0)) i j * (fun _ _ : Unit ↦ (1 : ℝ≥0)) j k :=
    fun _ _ _ ↦ (mul_one (1 : ℝ≥0)).ge
  have hΓ : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hΓ₀ : IsUnit ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ).det := by
    rw [hΓ, det_one]
    exact isUnit_one
  have hc₀ : blockMajorantNorm (fun _ _ : Unit ↦ (1 : ℝ≥0)) (fun _ : Fin 1 ↦ ())
      (fun _ : Fin 1 ↦ ()) ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ)⁻¹ ≤ 1 := by
    rw [hΓ, inv_one]
    exact blockMajorantNorm_one_le hwd _
  refine isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le
    (a₀ := 1) (y₀ := 1) (z₀ := 1) (c₀ := 1) (da := 10⁻¹) (dy := 10⁻¹) (dz := 10⁻¹)
    (b := 1 + 10⁻¹) hw1 hwd hw hΓ₀ (blockMajorantNorm_one_le hwd _) ?_ ?_ hc₀ ?_ ?_ ?_ ?_ ?_
  · refine blockMajorantNorm_le_of_subsingleton hwd fun a ↦ ?_
    fin_cases a
    simp [Fin.sum_univ_two]
  · refine blockMajorantNorm_le_of_subsingleton hwd fun a ↦ ?_
    fin_cases a <;> simp
  · refine blockMajorantNorm_le_of_subsingleton hwd fun a ↦ ?_
    fin_cases a <;> simp [Fin.sum_univ_two]
  · refine blockMajorantNorm_le_of_subsingleton hwd fun a ↦ ?_
    fin_cases a
    simp [Fin.sum_univ_two]
  · refine blockMajorantNorm_le_of_subsingleton hwd fun a ↦ ?_
    fin_cases a <;> simp
  · rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  · refine blockMajorantNorm_le_of_subsingleton hwd fun a ↦ ?_
    fin_cases a <;> simp [Fin.sum_univ_two] <;> norm_num

/-- info:
'Matrix.blockMajorantNorm_mul_mul_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockMajorantNorm_mul_mul_sub_le

/-- info:
'Matrix.blockMajorantNorm_le_add_of_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockMajorantNorm_le_add_of_sub_le

/-- info:
'Matrix.blockMajorantNorm_le_of_subsingleton'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockMajorantNorm_le_of_subsingleton

/-- info:
'Matrix.blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le

/-- info:
'Matrix.blockMajorantNorm_inv_add_sub_inv_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockMajorantNorm_inv_add_sub_inv_le

/-- info:
'Matrix.inv_mul_one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_mul_one_sub_constrainedMinimizer_mul_mul_mul_conjTranspose_inv

/-- info:
'Matrix.isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le

/-- info:
'Matrix.isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isUnit_det_and_blockMajorantNorm_mul_one_sub_constrainedMinimizer_mul_mul_le_witness

end Matrix
