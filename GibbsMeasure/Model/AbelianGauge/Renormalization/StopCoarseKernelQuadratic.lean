/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelRows
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorantMeanValue
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormQuadratic

/-!
# The coarse quadratic term at the marked connections of the stop

QED3.tex 31a47c5, the coarse quadratic term `-⟨Ψ̄, K(t) Ψ⟩` of eq:interacting-tree-interaction
(l.18499–18506), `K(t) = D_*(A_χ + 𝒞(t)) - D_*(A_χ)`, `𝒞(t) = ∑_c t_c ĉ_c` (l.17155–17158), and its
contribution to the first line of eq:interacting-differentiated-norms (l.18626–18628): the premise
`hQ` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at the stop's chamber data,
on the whole polydisc `𝔻(t_x^+)` (l.17919–17935), which contains the closed polydisc of radius
`t_x` on which the print states the line (l.18536; ruling of the round on the radii). The kernel is
bounded in the norm `‖·‖_{γ^F/2}` along the segment `u ↦ A_χ + 𝒞(u t)`, `u ∈ [0, 1]`, by the
enlarged derivative eq:interacting-enlarged-derivative (l.17703–17716, `C_K' = 1328 𝒮²`).

* `Matrix.sum_mul_norm_le_blockMajorantNorm_of_le`,
  `Matrix.sum_mul_norm_le_mul_blockMajorantNorm_of_le`: weighted rows and columns of a matrix
  from its block majorant norm (the columns with the size of the blocks).
* `ExteriorAlgebra.treeRootNorm_sum_smul_ι_mul_ι_diamWeight_le`: the rooted tree norm of a
  quadratic element in the diameter weight from its weighted rows and columns.
* `AbelianGauge.sum_norm_barredRows_mul_add_le_mul_blockMajorantNorm`: the weighted row and column
  of the kernel on the barred rows through a generator.
* `AffineSignedPerm.blockMajorantNorm_coarseOperatorC_sub_le_of_segment`: the physical coarse
  operator along a segment, `‖D(T) - D(0)‖_w ≤ 1328 𝒮² ε`.
* `AbelianGauge.blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight`: the same at a complex
  insertion at a real base (a reduction on the base).
* `AbelianGauge.blockMajorantNorm_coarseOperatorC_chamberInsertion_sub_le_of_weight`,
  `AbelianGauge.exists_expWeight_coarseOperatorC_chamberInsertion_sub_le`: the same at a complex
  insertion on the seam (a reduction on the base; the base discharged at `γ^F/2`).
* `AbelianGauge.treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base`: the premise `hQ`
  at the stop on `𝔻(t_x^+)` at a real base (a reduction on the base bound).
* `AbelianGauge.exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le`: the premise `hQ`
  at the stop on `𝔻(t_x^+)` at the seam.
* `AbelianGauge.exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_witness`: the
  hypotheses together at a nonzero probe field.

## References

* QED3.tex 31a47c5: l.17155–17158, l.17442, l.17476, l.17678, l.17703–17716, l.17919–17935,
  l.18440–18455, l.18499–18506, l.18526–18527, l.18536, l.18626–18628.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

universe u

namespace Matrix

variable {m n Y R : Type*} [Fintype m] [Fintype n] [Fintype Y] [DecidableEq Y]
  [SeminormedAddCommGroup R] {w : Y → Y → ℝ≥0}

/-- **Weighted rows from the block majorant norm**: for a function `f ≤ w` on pairs of blocks,
`∑_b f(p a, q b) ‖A(a, b)‖ ≤ ‖A‖_w` (`sum_norm_le_blockMajorantNorm` at `f = 1 ≤ w`). -/
theorem sum_mul_norm_le_blockMajorantNorm_of_le (p : m → Y) (q : n → Y) (f : Y → Y → ℝ)
    (hf : ∀ y y', f y y' ≤ w y y') (A : Matrix m n R) (a : m) :
    ∑ b, f (p a) (q b) * ‖A a b‖ ≤ blockMajorantNorm w p q A := by
  calc ∑ b, f (p a) (q b) * ‖A a b‖
      = ∑ y', ∑ b ∈ univ.filter (fun b ↦ q b = y'), f (p a) (q b) * ‖A a b‖ :=
        (sum_fiberwise_of_maps_to (fun b _ ↦ mem_univ (q b)) _).symm
    _ ≤ ∑ y', (w (p a) y' : ℝ) * ‖(of (blockMajorant p q A)) (p a) y'‖₊ :=
        sum_le_sum fun y' _ ↦ by
          rw [coe_nnnorm, of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
          calc ∑ b ∈ univ.filter (fun b ↦ q b = y'), f (p a) (q b) * ‖A a b‖
              = ∑ b ∈ univ.filter (fun b ↦ q b = y'), f (p a) y' * ‖A a b‖ :=
                sum_congr rfl fun b hb ↦ by rw [(mem_filter.1 hb).2]
            _ = f (p a) y' * ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ := (mul_sum _ _ _).symm
            _ ≤ (w (p a) y' : ℝ) * blockMajorant p q A (p a) y' :=
                mul_le_mul (hf _ _) (sum_norm_le_blockMajorant p q A rfl y')
                  (sum_nonneg fun _ _ ↦ norm_nonneg _) (NNReal.coe_nonneg _)
    _ = ((∑ y', w (p a) y' * ‖(of (blockMajorant p q A)) (p a) y'‖₊ : ℝ≥0) : ℝ) := by
        push_cast; rfl
    _ ≤ blockMajorantNorm w p q A := by
        exact_mod_cast (sum_le_weightedRowNorm (p a)).trans (le_max_left _ _)

/-- **Weighted columns from the block majorant norm**: for `0 ≤ f ≤ w` on pairs of blocks and
row blocks of at most `c` elements, `∑_a f(p a, q b) ‖A(a, b)‖ ≤ c ‖A‖_w`. -/
theorem sum_mul_norm_le_mul_blockMajorantNorm_of_le (p : m → Y) (q : n → Y) (f : Y → Y → ℝ)
    (hf : ∀ y y', f y y' ≤ w y y') {c : ℝ} (hc : 0 ≤ c) (hfib : ∀ y, (#{a | p a = y} : ℝ) ≤ c)
    (A : Matrix m n R) (b : n) :
    ∑ a, f (p a) (q b) * ‖A a b‖ ≤ c * blockMajorantNorm w p q A := by
  have hcol : ∑ y, (w y (q b) : ℝ) * blockMajorant p q A y (q b) ≤ blockMajorantNorm w p q A := by
    calc ∑ y, (w y (q b) : ℝ) * blockMajorant p q A y (q b)
        = ((∑ y, w y (q b) * ‖(of (blockMajorant p q A)) y (q b)‖₊ : ℝ≥0) : ℝ) := by
          push_cast
          exact sum_congr rfl fun y _ ↦ by
            rw [of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
      _ ≤ blockMajorantNorm w p q A := by
          exact_mod_cast (sum_le_weightedColNorm (q b)).trans (le_max_right _ _)
  calc ∑ a, f (p a) (q b) * ‖A a b‖
      = ∑ y, ∑ a ∈ univ.filter (fun a ↦ p a = y), f (p a) (q b) * ‖A a b‖ :=
        (sum_fiberwise_of_maps_to (fun a _ ↦ mem_univ (p a)) _).symm
    _ ≤ ∑ y, c * ((w y (q b) : ℝ) * blockMajorant p q A y (q b)) := sum_le_sum fun y _ ↦ by
        calc ∑ a ∈ univ.filter (fun a ↦ p a = y), f (p a) (q b) * ‖A a b‖
            ≤ ∑ a ∈ univ.filter (fun a ↦ p a = y),
                (w y (q b) : ℝ) * blockMajorant p q A y (q b) :=
              sum_le_sum fun a ha ↦ by
                rw [(mem_filter.1 ha).2]
                refine mul_le_mul (hf _ _) ?_ (norm_nonneg _) (NNReal.coe_nonneg _)
                exact (single_le_sum (f := fun b' ↦ ‖A a b'‖)
                  (s := univ.filter fun b' ↦ q b' = q b) (fun _ _ ↦ norm_nonneg _)
                  (mem_filter.2 ⟨mem_univ b, rfl⟩)).trans
                  (sum_norm_le_blockMajorant p q A (mem_filter.1 ha).2 (q b))
          _ = (#{a | p a = y} : ℝ) * ((w y (q b) : ℝ) * blockMajorant p q A y (q b)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ c * ((w y (q b) : ℝ) * blockMajorant p q A y (q b)) :=
              mul_le_mul_of_nonneg_right (hfib y)
                (mul_nonneg (NNReal.coe_nonneg _) (blockMajorant_nonneg _ _ _ _ _))
    _ = c * ∑ y, (w y (q b) : ℝ) * blockMajorant p q A y (q b) := (mul_sum _ _ _).symm
    _ ≤ c * blockMajorantNorm w p q A := mul_le_mul_of_nonneg_left hcol hc

end Matrix

namespace ExteriorAlgebra

/-- **The rooted tree norm of a quadratic element in the diameter weight** (QED3.tex 31a47c5
l.18453, `w_δ(s) = e^{ϑ diam s}`; the quadratic term of l.18626–18628): for a distance `d` on the
generators with `d(j, j) = 0`, symmetric, `ϑ ≥ 0`, `h ≥ 0`, if every generator `u` has
`∑_{j'} ‖A(u, j')‖ e^{ϑ d(u, j')} + ∑_j ‖A(j, u)‖ e^{ϑ d(j, u)} ≤ ρ`, then
`ρ_G(∑_{j, j'} A(j, j') ι(b j) ι(b j'); w_δ) ≤ h² ρ` (`treeRootNorm_sum_smul_ι_mul_ι_le`). -/
theorem treeRootNorm_sum_smul_ι_mul_ι_diamWeight_le {R N J : Type*} [SeminormedCommRing R]
    [AddCommGroup N] [Module R N] [Fintype J] [LinearOrder J] (b : Module.Basis J R N) {h : ℝ}
    (hh : 0 ≤ h) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (d : J → J → ℕ) (hd0 : ∀ j, d j j = 0)
    (hds : ∀ j j', d j j' = d j' j) (A : J → J → R) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ u, ∑ j', ‖A u j'‖ * Real.exp (ϑ * d u j') + ∑ j, ‖A j u‖ * Real.exp (ϑ * d j u) ≤ ρ) :
    treeRootNorm b h (diamWeight ϑ d) (∑ j, ∑ j', A j j' • (ι R (b j) * ι R (b j'))) ≤
      h ^ 2 * ρ := by
  have hW : 0 ≤ diamWeight ϑ d := fun s ↦ zero_le_one.trans (one_le_diamWeight hϑ d s)
  have hpair : ∀ j j' : J, diamWeight ϑ d {j, j'} = Real.exp (ϑ * d j j') := fun j j' ↦ by
    have hsup : (({j, j'} : Finset J).sup fun i ↦ ({j, j'} : Finset J).sup fun k ↦ d i k) =
        d j j' := by
      simp [Finset.sup_insert, hd0, hds j' j]
    rw [diamWeight, hsup]
  refine treeRootNorm_sum_smul_ι_mul_ι_le b hh hW A hρ0 fun u ↦ ?_
  have e1 : ∑ j, ∑ j', (if u = j then ‖A j j'‖ * Real.exp (ϑ * d j j') else 0) =
      ∑ j', ‖A u j'‖ * Real.exp (ϑ * d u j') := by
    rw [Finset.sum_eq_single u (fun j _ hj ↦ sum_eq_zero fun j' _ ↦ ite_eq_right (Ne.symm hj))
      (fun hu ↦ absurd (mem_univ u) hu)]
    exact sum_congr rfl fun j' _ ↦ ite_eq_left rfl
  have e2 : ∑ j, ∑ j', (if u = j' then ‖A j j'‖ * Real.exp (ϑ * d j j') else 0) =
      ∑ j, ‖A j u‖ * Real.exp (ϑ * d j u) := sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_eq_single u (fun j' _ hj' ↦ ite_eq_right (Ne.symm hj'))
      (fun hu ↦ absurd (mem_univ u) hu), ite_eq_left rfl]
  calc ∑ j, ∑ j', (if u = j ∨ u = j' then ‖A j j'‖ * diamWeight ϑ d {j, j'} else 0)
      ≤ ∑ j, ∑ j', ((if u = j then ‖A j j'‖ * Real.exp (ϑ * d j j') else 0) +
          (if u = j' then ‖A j j'‖ * Real.exp (ϑ * d j j') else 0)) :=
        sum_le_sum fun j _ ↦ sum_le_sum fun j' _ ↦ by
          rw [hpair]
          have h0 : 0 ≤ ‖A j j'‖ * Real.exp (ϑ * d j j') := by positivity
          by_cases h1 : u = j
          · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
            split_ifs <;> linarith
          · by_cases h2 : u = j'
            · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]
              linarith
            · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2]
              linarith
    _ = ∑ j', ‖A u j'‖ * Real.exp (ϑ * d u j') + ∑ j, ‖A j u‖ * Real.exp (ϑ * d j u) := by
        simp only [sum_add_distrib]
        rw [e1, e2]
    _ ≤ ρ := hρ u

end ExteriorAlgebra

namespace AbelianGauge

/-- **The weighted row and column of the kernel on the barred rows through a generator** (the
coarse quadratic term `-⟨Ψ̄, K Ψ⟩`, QED3.tex 31a47c5 l.18499–18504, at a block weight; four
components per unit site, l.17303–17304): for `K̂ j j' = M(k, k')` at `j = (k, 1)`, `j' = (k', 0)`
(zero elsewhere), a function `0 ≤ f ≤ w` on pairs of blocks and blocks of at most `c ≥ 1`
elements, the row of `K̂` through `u` plus its column through `u`, weighted by `f`, is at most
`c ‖M‖_w` (only one of them is nonzero). -/
theorem sum_norm_barredRows_mul_add_le_mul_blockMajorantNorm {κ Y : Type*} [Fintype κ]
    [Fintype Y] [DecidableEq Y] (π : κ → Y) {w : Y → Y → ℝ≥0} (f : Y → Y → ℝ)
    (hf : ∀ y y', f y y' ≤ w y y') {c : ℝ} (hc : 1 ≤ c) (hfib : ∀ y, (#{k | π k = y} : ℝ) ≤ c)
    (M : Matrix κ κ ℂ) (u : κ ×ₗ Fin 2) :
    ∑ j' : κ ×ₗ Fin 2,
        ‖if (ofLex u).2 = 1 ∧ (ofLex j').2 = 0 then M (ofLex u).1 (ofLex j').1 else 0‖ *
          f (π (ofLex u).1) (π (ofLex j').1) +
      ∑ j : κ ×ₗ Fin 2,
        ‖if (ofLex j).2 = 1 ∧ (ofLex u).2 = 0 then M (ofLex j).1 (ofLex u).1 else 0‖ *
          f (π (ofLex j).1) (π (ofLex u).1) ≤ c * blockMajorantNorm w π π M := by
  have hsplit : ∀ g : κ ×ₗ Fin 2 → ℝ, ∑ j, g j = ∑ k, (g (toLex (k, 0)) + g (toLex (k, 1))) :=
    fun g ↦ by
      rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
      exact sum_congr rfl fun k _ ↦ Fin.sum_univ_two _
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have hM0 : 0 ≤ (blockMajorantNorm w π π M : ℝ) := NNReal.coe_nonneg _
  obtain ⟨⟨k, a⟩, rfl⟩ := toLex.surjective u
  by_cases ha : a = 1
  · subst ha
    have e2 : ∀ j : κ ×ₗ Fin 2, (if (ofLex j).2 = 1 ∧ (ofLex (toLex (k, (1 : Fin 2)))).2 = 0
        then M (ofLex j).1 (ofLex (toLex (k, (1 : Fin 2)))).1 else 0) = 0 :=
      fun j ↦ ite_eq_right fun hj ↦ h10 hj.2
    simp only [e2, norm_zero, zero_mul, sum_const_zero, add_zero]
    rw [hsplit]
    refine le_trans (le_of_eq (sum_congr rfl fun k' _ ↦ ?_))
      ((Matrix.sum_mul_norm_le_blockMajorantNorm_of_le π π f hf M k).trans
        (le_mul_of_one_le_left hM0 hc))
    have e3 : (if (ofLex (toLex (k, (1 : Fin 2)))).2 = 1 ∧ (ofLex (toLex (k', (0 : Fin 2)))).2 = 0
        then M (ofLex (toLex (k, (1 : Fin 2)))).1 (ofLex (toLex (k', (0 : Fin 2)))).1 else 0) =
        M k k' := ite_eq_left ⟨rfl, rfl⟩
    have e4 : (if (ofLex (toLex (k, (1 : Fin 2)))).2 = 1 ∧ (ofLex (toLex (k', (1 : Fin 2)))).2 = 0
        then M (ofLex (toLex (k, (1 : Fin 2)))).1 (ofLex (toLex (k', (1 : Fin 2)))).1 else 0) =
        0 := ite_eq_right fun hj ↦ h10 hj.2
    rw [e3, e4, norm_zero, zero_mul, add_zero]
    exact mul_comm _ _
  · have ha0 : a = 0 := by
      revert ha
      fin_cases a <;> simp
    subst ha0
    have e1 : ∀ j' : κ ×ₗ Fin 2, (if (ofLex (toLex (k, (0 : Fin 2)))).2 = 1 ∧ (ofLex j').2 = 0
        then M (ofLex (toLex (k, (0 : Fin 2)))).1 (ofLex j').1 else 0) = 0 :=
      fun j' ↦ ite_eq_right fun hj ↦ h01 hj.1
    simp only [e1, norm_zero, zero_mul, sum_const_zero, zero_add]
    rw [hsplit]
    refine le_trans (le_of_eq (sum_congr rfl fun k' _ ↦ ?_))
      (Matrix.sum_mul_norm_le_mul_blockMajorantNorm_of_le π π f hf (zero_le_one.trans hc) hfib
        M k)
    have e3 : (if (ofLex (toLex (k', (0 : Fin 2)))).2 = 1 ∧ (ofLex (toLex (k, (0 : Fin 2)))).2 = 0
        then M (ofLex (toLex (k', (0 : Fin 2)))).1 (ofLex (toLex (k, (0 : Fin 2)))).1 else 0) =
        0 := ite_eq_right fun hj ↦ h01 hj.1
    have e4 : (if (ofLex (toLex (k', (1 : Fin 2)))).2 = 1 ∧ (ofLex (toLex (k, (0 : Fin 2)))).2 = 0
        then M (ofLex (toLex (k', (1 : Fin 2)))).1 (ofLex (toLex (k, (0 : Fin 2)))).1 else 0) =
        M k' k := ite_eq_left ⟨rfl, rfl⟩
    rw [e3, e4, norm_zero, zero_mul, zero_add]
    exact mul_comm _ _

end AbelianGauge

namespace AffineSignedPerm

section Curve

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) (η b μ : ℝ)

/-- **[TP1] (interacting-enlarged-derivative) along a segment for the physical coarse operator**
(QED3.tex 31a47c5 l.17703–17716, the weighted clause integrated along the segment of
l.17689–17693): under the hypotheses of
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment` with `𝒮 ≥ 1`, along the
curve `u ↦ (z e^{u c}, ψ e^{u d})` the physical coarse operator `D_k = coarseOperatorC` has
`‖D_k(T) - D_k(0)‖_w ≤ 1328 𝒮² ε_c / η = C_K' ε_c / η` for `T ∈ [0, 1]`: the enlarged inverse
`‖F⁻¹‖_w ≤ 2𝒮` on the segment, the derivative bound of
`exists_hasDerivAt_coarseOperatorC_and_blockMajorantNorm_le` at every point, and the mean value
bound `Matrix.blockMajorantNorm_sub_le_of_hasDerivAt_ofReal`. -/
theorem blockMajorantNorm_coarseOperatorC_sub_le_of_segment
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {εc θ h 𝔦 : ℝ}
    (hεc : 0 ≤ εc) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ εc)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ} (d : X → ℂ) (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, η * ‖d x‖ ≤ 3 / 2 * εc)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * εc * 𝒮 ≤ η / 2) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    (blockMajorantNorm ω Prod.fst Prod.fst
      (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) -
        coarseOperatorC p γ w ρ β η b μ z ψ) : ℝ) ≤ 1328 * 𝒮 ^ 2 * (εc / η) := by
  have hη0 : η ≠ 0 := hη.ne'
  have hstep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ D' : Matrix (B × s) (B × s) ℂ,
      HasDerivAt (fun r : ℂ ↦ coarseOperatorC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (r * c l)) (ψ * U r)) D' (u : ℂ) ∧
      (blockMajorantNorm ω Prod.fst Prod.fst D' : ℝ) ≤ 1328 * 𝒮 ^ 2 * (εc / η) := by
    intro u hu
    obtain ⟨hFu, hSu⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment p γ w
      ρ β η b μ hw hη hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hεc hθ hh hθh h𝔦 hcε hhop ψ d hU
      hd hz hψ hψ' (zero_le_one.trans h𝒮) hF hS hsmall hu
    exact exists_hasDerivAt_coarseOperatorC_and_blockMajorantNorm_le p γ w ρ β η b μ hw hη hb0
      hb1 hnbr hnbr6 hnbr6' hwd hwm hwn (div_nonneg hεc hη.le) hθ hh hθh h𝔦 hcε
      (le_of_eq (by rw [mul_div_assoc']; exact (mul_div_cancel_left₀ εc hη0).symm)) hhop ψ d hU
      (fun x ↦ by
        rw [show 3 / 2 * (εc / η) = 3 / 2 * εc / η by ring, le_div_iff₀ hη, mul_comm]
        exact hd x) (u : ℂ) (hz u hu) (hψ u hu) (hψ' u hu) h𝒮 hFu hSu
  choose! D' hD' using hstep
  have hmv := blockMajorantNorm_sub_le_of_hasDerivAt_ofReal (w := ω) (Prod.fst : B × s → B)
    (Prod.fst : B × s → B) (G := fun r : ℂ ↦ coarseOperatorC p γ w ρ β η b μ
      (fun l ↦ z l * Complex.exp (r * c l)) (ψ * U r)) (G' := D') (fun u hu ↦ (hD' u hu).1)
    (mul_nonneg (by positivity) (div_nonneg hεc hη.le))
    (fun u hu ↦ (hD' u (Set.Ico_subset_Icc_self hu)).2) hT
  have hz0 : (fun l ↦ z l * Complex.exp (0 * c l)) = z :=
    funext fun l ↦ by rw [zero_mul, Complex.exp_zero, mul_one]
  have hψ0 : ψ * U 0 = ψ := funext fun x ↦ Units.ext (by
    rw [Pi.mul_apply, Units.val_mul, hU 0 x, zero_mul, Complex.exp_zero, mul_one])
  simp only [hz0, hψ0] at hmv
  exact hmv

end Curve

end AffineSignedPerm

namespace AbelianGauge

/-- **The coarse quadratic kernel at a complex insertion at a real base in every unit-block
weight: a REDUCTION on the base in that weight** (QED3.tex 31a47c5
eq:interacting-enlarged-derivative l.17703–17716 integrated along `u ↦ u 𝒞 + A₀`,
`u ∈ [0, 1]`, at a real base `A₀` of `𝒲`, l.17416–17422; the kernel
`K = D_*(A₀ + 𝒞) - D_*(A₀)` of eq:interacting-tree-interaction, l.18504). PREMISE, named first:
`‖F_k(A₀)⁻¹‖_ω ≤ 𝒮` with `𝒮 ≥ 1` (eq:interacting-terminal-input l.17409–17413 at the base in the
weight `ω`). CONCLUSION: `‖D_k(𝒞 + A₀) - D_k(A₀)‖_ω ≤ 1328 𝒮² L^k |q| M` (`C_K' = 1328 𝒮²`,
l.17678). The seam statement `blockMajorantNorm_coarseOperatorC_chamberInsertion_sub_le_of_weight`
is the case `A₀ = A_χ`. -/
theorem blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (hA₀ : ∀ l, (A₀ l).im = 0)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4)
    {ω : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ x y z, ω x z ≤ ω x y * ω y z)
    (hwn : ∀ z z', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (ω z z' : ℝ) ≤ Real.exp 1) {𝒮 : ℝ}
    (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (A₀))
      (chamberSitePhase L k q (A₀)))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮 ≤ 1 / 2) :
    (blockMajorantNorm ω Prod.fst Prod.fst
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (C + A₀))
        (chamberSitePhase L k q (C + A₀)) -
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (A₀))
        (chamberSitePhase L k q (A₀))) : ℝ) ≤
      1328 * 𝒮 ^ 2 * ((L : ℝ) ^ k * |q| * M) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, 0⟩)
  have hε : 0 ≤ ((L : ℝ) ^ k * |q| * M) := by positivity
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M) = |q| * M := by
    push_cast
    field_simp
  have hqtM : |q| * M ≤ 1 / 4 :=
    calc |q| * M ≤ (L : ℝ) ^ k * (|q| * M) :=
          le_mul_of_one_le_left (by positivity) hLk1
      _ = ((L : ℝ) ^ k * |q| * M) := by ring
      _ ≤ 1 / 4 := h𝔦
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hbm
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk
    (N' := N') rfl hμ q _ hA₀).1
  have him : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ l,
      |q * (((u : ℂ) • C + A₀) l).im| ≤ |q| * M := by
    intro u hu l
    have hA0 := hA₀ l
    have e : (((u : ℂ) • C + A₀) l).im = u * (C l).im := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, hA0, add_zero,
        Complex.im_ofReal_mul]
    rw [e, abs_mul, abs_mul, abs_of_nonneg hu.1]
    calc |q| * (u * |(C l).im|) ≤ |q| * (1 * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu.2 ((Complex.abs_im_le_norm _).trans (hM l))
            (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = |q| * M := by ring
  have hcb : ∀ b, ‖Complex.I * q * C (LatticeLink.equivCubicalCell.symm b)‖ ≤ |q| * M :=
    fun b ↦ by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have hcε : ∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * C (LatticeLink.equivCubicalCell.symm b)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M) := fun x ↦ by
    rw [hηε]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb _
    · rw [norm_neg]
      exact hcb _
    · exact absurd rfl h1
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    nlinarith [mul_nonneg (sub_nonneg.2 h43) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))]
  have hψb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(chamberSitePhase L k q ((u : ℂ) • C + A₀) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ∧
      ‖(((chamberSitePhase L k q ((u : ℂ) • C + A₀) x)⁻¹ : ℂˣ) :
          ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := by
    intro u hu x
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        hLo hε
      (fun b ↦ ((u : ℂ) • C + A₀)
          (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him u hu _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hd : ∀ x : Fin 3 → ZMod (L ^ k * N'), ((L ^ k : ℕ) : ℝ)⁻¹ * ‖Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) := by
    intro x
    have key : ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * ((L : ℝ) ^ k * M) := by
      rw [nestedPhaseMap_apply]
      refine (norm_complexExtend_nestedContourSumₗ_le_of_block (ZMod.torusCast (L ^ k * N'))
        hLo k (ZMod.torusLift x)
        (A := latticeLinkField fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) hM0
        fun z ν _ ↦ hM _).trans ?_
      rw [Fintype.card_fin]
      push_cast
      nlinarith
    have h1 : ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * ((L : ℝ) ^ k * |q| * M) := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact (mul_le_mul_of_nonneg_left key (abs_nonneg _)).trans_eq (by ring)
    calc _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 / 2 * ((L : ℝ) ^ k * |q| * M)) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = 3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) := by ring
  have hsm' : 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) * 𝒮 ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsmall hη.le
    calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) * 𝒮 =
          ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * ((L : ℝ) ^ k * |q| * M) * 𝒮) := by ring
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (1 / 2) := h1
      _ = ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by ring
  have key := blockMajorantNorm_coarseOperatorC_sub_le_of_segment
    (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ sum_smul_bondDirection_standard hη hb.le hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := ω) hw1 hwd hwm hwn
    (z := linkPhaseC q (A₀))
    (c := fun b ↦ Complex.I * q * C (LatticeLink.equivCubicalCell.symm b))
    (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * M)) (mul_nonneg hη.le hε)
    (Real.exp_pos _).le (by positivity) hθh h𝔦 hcε hhop
    (chamberSitePhase L k q (A₀))
    (U := fun r x ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1)))) (Complex.exp_ne_zero _))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1))
    (fun _ _ ↦ rfl) hd
    (fun u hu x _ ↦ by
      rw [← linkPhaseC_smul_add q C (A₀) (u : ℂ)]
      unfold bondPhaseC
      split_ifs
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).1
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).2
      · rw [norm_one]
        exact Real.one_le_exp (by norm_num))
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q C (A₀) (u : ℂ)]
      exact (hψb u hu x).1)
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q C (A₀) (u : ℂ)]
      exact (hψb u hu x).2)
    h𝒮 hF hS hsm' (T := 1) ⟨zero_le_one, le_rfl⟩
  have e1 :
      (fun l ↦ linkPhaseC q (A₀) l * Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * C (LatticeLink.equivCubicalCell.symm l)))) =
        linkPhaseC q (C + A₀) := by
    rw [Complex.ofReal_one, ← linkPhaseC_smul_add q C (A₀) 1,
      one_smul]
  have e2 :
      (chamberSitePhase L k q (A₀) * fun x ↦ Units.mk0
      (Complex.exp
      (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ C (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)) = chamberSitePhase L k q
            (C + A₀) := by
    rw [Complex.ofReal_one, ← chamberSitePhase_smul_add L k q C
        (A₀) 1, one_smul]
  rw [e1, e2, mul_div_cancel_left₀ _ hη.ne'] at key
  exact key

/-- **The coarse quadratic kernel at a complex insertion in every unit-block weight: a REDUCTION
on the base at the seam in that weight** (QED3.tex 31a47c5 eq:interacting-enlarged-derivative
l.17703–17716 integrated along `u ↦ u 𝒞 + A_χ`, `u ∈ [0, 1]`; the kernel
`K = D_*(A_χ + 𝒞) - D_*(A_χ)` of eq:interacting-tree-interaction, l.18504). PREMISE, named first:
`‖F_k(A_χ)⁻¹‖_ω ≤ 𝒮` with `𝒮 ≥ 1` (eq:interacting-terminal-input l.17409–17413 in the weight
`ω`), as in `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_chamberInsertion_le_of_weight`,
whose hypotheses these are. CONCLUSION: `‖D_k(𝒞 + A_χ) - D_k(A_χ)‖_ω ≤ 1328 𝒮² L^k |q| M`
(`C_K' = 1328 𝒮²`, l.17678). The case `A₀ = A_χ` of
`blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight`. -/
theorem blockMajorantNorm_coarseOperatorC_chamberInsertion_sub_le_of_weight
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M) (h𝔦 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4)
    {ω : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ x y z, ω x z ≤ ω x y * ω y z)
    (hwn : ∀ z z', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (ω z z' : ℝ) ≤ Real.exp 1) {𝒮 : ℝ}
    (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm ω
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮 ≤ 1 / 2) :
    (blockMajorantNorm ω Prod.fst Prod.fst
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (C + chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (C + chamberSeamField (L ^ k * N') αχ)) -
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))) : ℝ) ≤
      1328 * 𝒮 ^ 2 * ((L : ℝ) ^ k * |q| * M) := by
  exact blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight hρ hρ1 L hLo hL k hk N' hμ q
    (chamberSeamField (L ^ k * N') αχ) (fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im])
    C hM h𝔦 hw1 hwd hwm hwn h𝒮 hS hsmall

/-- **The coarse quadratic kernel at a complex insertion at the print's weight, the base at the
seam discharged** (QED3.tex 31a47c5 eq:interacting-enlarged-derivative l.17703–17716 integrated
along the segment, at `A = A_χ`, `A_1 = 𝒞`, the norm `‖·‖_{γ^F/2}`). WEAKER THAN THE PRINT, said
first: as `exists_isUnit_det_and_expWeight_inv_blockedOperatorC_chamberInsertion_le` (existential
`C^F`, `γ^F`; the base is the seam), and the constant is the enlarged derivative constant
`C_K' = 1328 𝒮²` (l.17678), where the print bounds the quadratic term with
`C_K = 226 𝒮²` of eq:interacting-coarse-first (l.17476) on `𝒲`. For `0 < ρ ≤ 1` there are such
`C^F`, `γ^F` with `1 ≤ 𝒮 = C^F (24/γ^F)³` such that for every odd `L > 1`, `k ≥ 1`, coarse side
`N'`, mass `0 < μ ≤ 1`, charge `q ≠ 0` and COMPLEX bond field `𝒞` with `‖𝒞‖ ≤ M`,
`L^k |q| M ≤ 1/4` and `146 L^k |q| M 𝒮 ≤ 1/2`:
`‖D_k(𝒞 + A_χ) - D_k(A_χ)‖_{γ^F/2} ≤ 1328 𝒮² L^k |q| M`. -/
theorem exists_expWeight_coarseOperatorC_chamberInsertion_sub_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (C : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖C l‖ ≤ M) →
        (L : ℝ) ^ k * |q| * M ≤ 1 / 4 →
        146 * ((L : ℝ) ^ k * |q| * M) * responseScaleConst CF γF ≤ 1 / 2 →
      (blockMajorantNorm (expWeight (γF / 2) fun y y' : Fin 3 → ZMod N' ↦
          (ZMod.torusSupDist y y' : ℝ)) Prod.fst Prod.fst
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (C + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (C + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))) : ℝ) ≤
        1328 * responseScaleConst CF γF ^ 2 * ((L : ℝ) ^ k * |q| * M) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hLo hL k hk N' _ _ μ hμ hμ1 q hq C M hM h𝔦
    hsmall ↦ ?_⟩
  have hS := (hT L hL k hk N' μ hμ.le hμ1 q hq).2
  have hw1 : ∀ y y' : Fin 3 → ZMod N',
      1 ≤ expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight (by positivity) (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod N',
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ x y z : Fin 3 → ZMod N',
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x z ≤
        expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x y *
          expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y z :=
    expWeight_le_mul (by positivity) fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod N', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' h ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour h
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  exact blockMajorantNorm_coarseOperatorC_chamberInsertion_sub_le_of_weight
    hρ.le hρ1 L hLo hL k hk N' hμ q (fun _ ↦ Real.pi / q) C hM h𝔦 hw1 hwd hwm hwn h𝒮
    (by simpa only [siteCast_rfl] using hS) hsmall

/-- **The coarse quadratic term of the stop at a real base on the polydisc: the premise `hQ`, a
REDUCTION on the base** (QED3.tex 31a47c5, the first line of eq:interacting-differentiated-norms,
the quadratic term of l.18626–18628 in `ρ_G` with the diameter weight `w_δ` of l.18453, at
`K(t) = D_*(A₀ + 𝒞(t)) - D_*(A₀)` with a real base `A₀` of `𝒲`, l.17416–17422,
eq:interacting-tree-interaction l.18499–18506, `𝒞(t) = ∑_c t_c ĉ_c`, on the polydisc `𝔻(t_x^+)`
of l.17919–17935). PREMISE, named first: `‖F_k(A₀)⁻¹‖_a ≤ 𝒮` in the weight `e^{a d}`, `0 ≤ a ≤ 1`,
`𝒮 ≥ 1`, as in `exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`. WEAKER
THAN THE PRINT, said first: the constant is `C_K' = 1328 𝒮²` of the enlarged derivative (l.17678),
where the print writes `4 h_G² C_K e_*^{2ε}` with `C_K = 226 𝒮²` (l.17442); the exponent is the
print's `e_*^{3ε}` (l.17930). Under the stop clause and `2 g_1 · 1328 𝒮² e_*^{2ε} ≤ 1/2`, at every
`t` of the polydisc, for every linear order and basis `b'` of the coarse generators, `h_G ≥ 0`
and `0 ≤ ϑ ≤ a`: `ρ_G(∑_{j, j'} K̂(t)(j, j') ι(b' j) ι(b' j'); w_δ) ≤ 4 h_G² · 1328 𝒮² · e_*^{3ε}`,
`K̂` the kernel of `K(t)` on the barred rows. Proof:
`blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight` in the weight `e^{a d}`. -/
theorem treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hA₀ : ∀ l, (A₀ l).im = 0) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q A₀)
        (chamberSitePhase L k q A₀))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)))
    (Ng : Type*) [AddCommGroup Ng] [Module ℂ Ng]
    [LinearOrder (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)]
    (b' : Module.Basis (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ℂ Ng) {hG ϑ : ℝ}
    (hhG : 0 ≤ hG) (hϑ : 0 ≤ ϑ) (hϑγ : ϑ ≤ a) :
      ExteriorAlgebra.treeRootNorm b' hG (ExteriorAlgebra.diamWeight ϑ
          fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A₀))
            (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A₀)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q A₀)
            (chamberSitePhase L k q A₀))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ (b' j) * ExteriorAlgebra.ι ℂ (b' j'))) ≤
      4 * hG ^ 2 * (1328 * 𝒮 ^ 2) * es ^ (3 * ε) := by
  obtain ⟨hMt, h𝔦t, hsmt⟩ :=
    insertion_bounds_of_mem_polydisc L k hL ĉ hμm0 hes0 hes1 hh hCβ hesh hε hqe hĉ h𝒮 hcond ht
  have hw1 : ∀ y y' : Fin 3 → ZMod N',
      1 ≤ expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight ha (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod N',
      expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ x y z : Fin 3 → ZMod N',
      expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x z ≤
        expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) x y *
          expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y z :=
    expWeight_le_mul ha fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod N', (∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1) →
      (expWeight a (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' h ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour h
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  have hK := blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight hρ hρ1 L hLo hL k hk N'
    (hμm0.trans_le hμm) q A₀ hA₀ (∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) hMt h𝔦t hw1 hwd hwm hwn h𝒮 hS
    hsmt
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (by exact_mod_cast NeZero.pos L) k
  have hX : (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ≤ es ^ (3 * ε) := by
    have hr : 0 < es ^ (3 * ε) / (√h * Cβ) :=
      div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos hs hCβ)
    have htn : ‖t‖ < es ^ (3 * ε) / (√h * Cβ) :=
      (pi_norm_lt_iff hr).2 fun c ↦ mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht c)
    have ht' : ((‖t‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)]
      exact htn
    have hy := abs_mul_norm_mul_div_le_rpow_of_mem_ball hes0 hh hCβ hesh hqe ht'
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)] at hy
    calc (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) =
          |q| * ‖t‖ * (Cβ / e) * ((L : ℝ) ^ k / (L : ℝ) ^ k) := by ring
      _ = |q| * ‖t‖ * (Cβ / e) := by rw [div_self hLk.ne', mul_one]
      _ ≤ es ^ (3 * ε) := hy
  have hX0 : 0 ≤ (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by positivity
  have hf : ∀ y y' : Fin 3 → ZMod N', Real.exp (ϑ * (ZMod.torusSupDist y y' : ℝ)) ≤
      (expWeight a (fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :
        ℝ) := fun y y' ↦ by
    rw [coe_expWeight]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hϑγ (Nat.cast_nonneg _))
  have hfib : ∀ y : Fin 3 → ZMod N',
      ((univ.filter fun k : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) ↦ k.1 = y).card : ℝ) ≤ 4 := by
    intro y
    have e : (univ.filter fun k : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) ↦ k.1 = y) =
        ({y} : Finset (Fin 3 → ZMod N')) ×ˢ (univ : Finset (Fin 2 ⊕ Fin 2)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    rw [e, card_product, card_singleton, card_univ, Fintype.card_sum, Fintype.card_fin]
    norm_num
  refine (ExteriorAlgebra.treeRootNorm_sum_smul_ι_mul_ι_diamWeight_le b' hhG hϑ
    (fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
      ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1) (fun j ↦ ZMod.torusSupDist_self _)
    (fun j j' ↦ ZMod.torusSupDist_comm _ _) _
    (ρ := 4 * (1328 * 𝒮 ^ 2 *
      ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k))))
    (by positivity) fun u ↦ ?_).trans ?_
  · exact (sum_norm_barredRows_mul_add_le_mul_blockMajorantNorm
      (Prod.fst : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → Fin 3 → ZMod N')
      (w := expWeight a fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ))
      (fun y y' ↦ Real.exp (ϑ * (ZMod.torusSupDist y y' : ℝ))) hf (by norm_num) hfib _ u).trans
      (mul_le_mul_of_nonneg_left hK (by norm_num))
  · calc hG ^ 2 * (4 * (1328 * 𝒮 ^ 2 *
          ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)))) =
          4 * hG ^ 2 * (1328 * 𝒮 ^ 2) *
            ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) := by ring
      _ ≤ 4 * hG ^ 2 * (1328 * 𝒮 ^ 2) * es ^ (3 * ε) :=
          mul_le_mul_of_nonneg_left hX (by positivity)

/-- **The coarse quadratic term of the stop on the polydisc: the premise `hQ`** (QED3.tex 31a47c5,
the first line of eq:interacting-differentiated-norms, the quadratic term of l.18626–18628 in
`ρ_G` with the diameter weight `w_δ` of l.18453, at `K(t) = D_*(A_χ + 𝒞(t)) - D_*(A_χ)`,
eq:interacting-tree-interaction l.18499–18506, `𝒞(t) = ∑_c t_c ĉ_c`, on the polydisc `𝔻(t_x^+)`
of l.17919–17935, which contains the closed polydisc `|t|_∞ ≤ t_x` of l.18536). WEAKER THAN THE
PRINT, said first: as `exists_expWeight_coarseOperatorC_chamberInsertion_sub_le` (existential
`C^F`, `γ^F`; the base is the seam) and the constant is `C_K' = 1328 𝒮²` of the enlarged
derivative (l.17678), where the print writes `4 h_G² C_K e_*^{2ε}` with `C_K = 226 𝒮²` (l.17442,
l.18526–18527, from eq:interacting-coarse-first on `𝒲`, l.17476, since `𝒞(t) ∈ 𝔛_*` on the
polydisc, l.17929–17933); the exponent is the print's `e_*^{3ε}` of `e_* |𝒞(t)|_∞` (l.17930),
stronger than `e_*^{2ε}`. At the composition constants of the frame (`C^F = 3𝒮`, `γ = γ^F/2`) the
frame's `C_K ≥ C₁ s_F² = 226 (3𝒮)² (48/γ^F)⁶ ≥ 1328 𝒮²`. For `0 < ρ ≤ 1` there are `C^F ≥ 1`,
`0 < γ^F ≤ 1` with `1 ≤ 𝒮 = C^F (24/γ^F)³` such that, under the hypotheses of
`exists_terminalInput_expWeight_sum_mark_of_mem_polydisc`, at every `t` of the polydisc, for every
linear order and basis `b'` of the coarse generators `(k, a)` (`a = 1` barred), `h_G ≥ 0` and
`0 ≤ ϑ ≤ γ^F/2`, with `d` the periodic sup distance of the unit blocks of the generators,
`ρ_G(∑_{j, j'} K̂(t)(j, j') ι(b' j) ι(b' j'); w_δ) ≤ 4 h_G² · 1328 𝒮² · e_*^{3ε}`, `K̂` the kernel
of `K(t)` on the barred rows; the factor four is the number of spinor components of a unit site
(l.17303–17304). The instance at the seam of
`treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base`. -/
theorem exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ (Ng : Type u) [AddCommGroup Ng] [Module ℂ Ng]
        [LinearOrder (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)]
        (b' : Module.Basis (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ℂ Ng) (hG ϑ : ℝ),
        0 ≤ hG → 0 ≤ ϑ → ϑ ≤ γF / 2 →
      ExteriorAlgebra.treeRootNorm b' hG (ExteriorAlgebra.diamWeight ϑ
          fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ (b' j) * ExteriorAlgebra.ι ℂ (b' j'))) ≤
      4 * hG ^ 2 * (1328 * responseScaleConst CF γF ^ 2) * es ^ (3 * ε) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ ĉ
    e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond t ht Ng _ _ _ b' hG ϑ hhG hϑ hϑγ ↦ ?_⟩
  have hS := (hT L hL k hk N' μ (hμm0.trans_le hμm).le hμ1 q hq).2
  exact treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base hρ.le hρ1 L hLo hL k hk N'
    hμm0 hμm q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)
    (fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]) ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ
    (by linarith) (by linarith) h𝒮 (by simpa only [siteCast_rfl] using hS) hcond t ht Ng b' hhG hϑ
    hϑγ

/-- **Witness at a nonzero probe field** for
`exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le`: at the data of
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_witness` (`ρ = 1`, `L = 3`, `k = 1`, every
side `N'`, one mark with the copy `ĉ = 1`, `ε = 1/2`, `q = e_*`), `h_G = 1`, `ϑ = 0` and the
standard basis of the coarse generators, the generators carry a linear order, and for every such
order and every `t` of a polydisc of positive radius the rooted tree norm of the quadratic term is
at most `4 · 1328 𝒮² e_*^{3/2}`. -/
theorem exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_witness (N' : ℕ) [NeZero N']
    [NeZero (3 ^ 1 * N')] :
    ∃ 𝒮 ≥ (1 : ℝ), ∃ γF > (0 : ℝ), ∃ q : ℝ, q ≠ 0 ∧ ∃ r > (0 : ℝ),
      Nonempty (LinearOrder (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) ∧
      ∀ [LinearOrder (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)] (t : Fin 1 → ℂ), ‖t‖ < r →
      ExteriorAlgebra.treeRootNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1
        (ExteriorAlgebra.diamWeight 0
          fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (∑ c, t c •
                (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase 3 1 q (∑ c, t c •
                (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
              chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
            (chamberSitePhase 3 1 q (chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q)))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ
              (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
            ExteriorAlgebra.ι ℂ
              (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
      4 * 1 ^ 2 * (1328 * 𝒮 ^ 2) * q ^ (3 * (1 / 2 : ℝ)) := by
  obtain ⟨CF, -, γF, hγF, -, h𝒮, H⟩ :=
    exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le.{0} (ρ := 1) one_pos le_rfl
  obtain ⟨es, hes0, hes1, hesh, hqe, hcond, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 N' (by norm_num) (μm := 1) one_pos h𝒮
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  refine ⟨responseScaleConst CF γF, h𝒮, γF, hγF, es, hes0.ne',
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), by positivity,
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩, fun t ht ↦ ?_⟩
  have htm : t ∈ Set.univ.pi fun _ : Fin 1 ↦
      Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ))) :=
    Set.mem_univ_pi.2 fun c ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm t c).trans_lt ht)
  exact H 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N' 1 1 one_pos le_rfl le_rfl es hes0.ne'
    (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
    (by norm_num) hqe hĉ hcond t htm _ (Pi.basisFun ℂ _) 1 0 zero_le_one le_rfl (half_pos hγF).le

end AbelianGauge

/-- info:
'Matrix.sum_mul_norm_le_blockMajorantNorm_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_norm_le_blockMajorantNorm_of_le

/-- info:
'Matrix.sum_mul_norm_le_mul_blockMajorantNorm_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_norm_le_mul_blockMajorantNorm_of_le

/-- info:
'ExteriorAlgebra.treeRootNorm_sum_smul_ι_mul_ι_diamWeight_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.treeRootNorm_sum_smul_ι_mul_ι_diamWeight_le

/-- info:
'AbelianGauge.sum_norm_barredRows_mul_add_le_mul_blockMajorantNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_barredRows_mul_add_le_mul_blockMajorantNorm

/-- info:
'AffineSignedPerm.blockMajorantNorm_coarseOperatorC_sub_le_of_segment'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.blockMajorantNorm_coarseOperatorC_sub_le_of_segment

/-- info:
'AbelianGauge.blockMajorantNorm_coarseOperatorC_chamberInsertion_sub_le_of_weight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockMajorantNorm_coarseOperatorC_chamberInsertion_sub_le_of_weight

/-- info:
'AbelianGauge.exists_expWeight_coarseOperatorC_chamberInsertion_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_expWeight_coarseOperatorC_chamberInsertion_sub_le

/-- info:
'AbelianGauge.exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le

/-- info:
'AbelianGauge.exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_witness

/-- info:
'AbelianGauge.blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockMajorantNorm_coarseOperatorC_add_sub_le_of_weight

/-- info:
'AbelianGauge.treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base
