/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistStrip
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSum

/-!
# The operators of Definition qcm:rg-operators and the resolvent bound of Step 8

QED3_supplement.tex, Definition qcm:rg-operators (l.8628–8713) and the proof of
Proposition 6.2, Step 8 (l.5312–5325). The definition writes, for the cluster injection
`(J v)(c, g) = v(c)`, its average `J^* u (c) = 48⁻¹ ∑_g u(c, g)`, the block average `Q_j(A)` of the
cells with the phases `φ_A(z, c)` and its reverse `Q_jᵀ(-A)`, `P_j(A) = Q_jᵀ(-A) Q_j(A)`:

  `S_j(A) = (D_A + μ_j + b_j J P_j(A) J^*)⁻¹`,  `D_j(A) = b_j - b_j² Q_j(A) J^* S_j(A) J Q_jᵀ(-A)`.

The carrier's coarse operator `AffineSignedPerm.coarseOperatorC` is the chamber block step of the
fine operator `η⁻¹ ∑ᵢ Δᵢ(z) + μ` with the block average of the chamber sites; no new object is
introduced here.

* `AffineSignedPerm.blockAverageUnits_mul_clusterAverage`,
  `AffineSignedPerm.clusterLift_mul_blockLiftUnits`,
  `AffineSignedPerm.clusterLift_mul_blockMeanUnits_mul_clusterAverage`: the chamber block maps are
  `Q_j(A) J^*`, `J Q_jᵀ(-A)` and the chamber block mean is `J P_j(A) J^*`, with `J` and `J^*` the
  block maps of the projection of the chamber sites onto the cells, at the phase `1`;
* `AffineSignedPerm.coarseOperatorC_eq_cluster`: `coarseOperatorC` IS `D_j(A)` of the
  definition, `b - b² Q_j(A) J^* (D + μ + b J P_j(A) J^*)⁻¹ J Q_jᵀ(-A)`;
* `ChamberDirac.l2_opNorm_terminalCoarseMaps_sub_le`: the classical resolvent identity of Step 8,
  `S_1 - S_2 = S_1 (F_2 - F_1) S_2`, between block maps that factor through common unimodular
  maps;
* `AffineSignedPerm.mul_sum_norm_sq_le_re_dotProduct_blockedOperatorC`: at a `U(1)` connection and
  unimodular block phases, `D_A + μ + b J P(A) J^*` is accretive with constant `μ`, hence
  `‖S(A)‖ ≤ μ⁻¹` (`l2_opNorm_inv_blockedOperatorC_le`, l.5319);
* `AffineSignedPerm.l2_opNorm_coarseOperatorC_sub_le`: Step 8's bound before the constants,
  `‖D(u₁, φ₁) - D(u₂, φ₂)‖ ≤ b² (2 μ⁻¹ δ + μ⁻² (‖R(u₁) - R(u₂)‖ + 2 b δ))` for block phases within
  `δ` of each other;
* `AffineSignedPerm.l2_opNorm_coarseOperatorC_sub_le_twelve`: Step 8's display
  `‖D_k(𝒜₁) - D_k(𝒜₂)‖ ≤ 12 μ_k⁻² e_k |𝒜₁ - 𝒜₂|_∞` (l.5314–5323) from the two perturbation
  bounds that follow Definition qcm:rg-operators (l.8722–8735), `|φ₁ - φ₂| ≤ (3/2) e a` and
  `‖D_{𝒜₁} - D_{𝒜₂}‖ ≤ 6 e a`, with `b ≤ 1` and `μ ≤ 1`;
* `AffineSignedPerm.l2_opNorm_fineOperator_sub_le`, `l2_opNorm_fineOperator_exp_sub_le`: the
  four-hop bound `‖D_{𝒜₁} - D_{𝒜₂}‖ ≤ 6 e |𝒜₁ - 𝒜₂|_∞` at the link phases `e^{i e η 𝒜}`;
* `AffineSignedPerm.norm_exp_sub_exp_le_of_pathLength`: the block-phase bound from the angles;
* `AffineSignedPerm.l2_opNorm_coarseOperatorC_nestedPhase_sub_le_twelve`: Step 8's display at
  the link phases `e^{i e η 𝒜}` and the block phases `e^{i e η τ_k 𝒜}` of the definition (the
  nested contour sums `LatticeGauge.Abelian.nestedContourSumₗ`), with no premise beyond the data;
* `AbelianGauge.pos_of_stepTen_display`: the conclusion of Step 10 of Proposition 6.2,
  `L^{k_⋆} β_N 𝖤^{A'}[‖ψ‖²; 𝒢] ≥ c_⋆/4` and `β_N > 0`, as a reduction to the display of Steps 2,
  5, 8 and 9 and the terminal-smallness bounds.

The two clauses of (K23) (QED3_supplement.tex l.4855–4860) are `Matrix.l2_opNorm_le_sqrt_mul_of_
row_col_sum_le` (the Schur test, in `GibbsMeasure/Mathlib/Analysis/Matrix/SchurTest.lean`) and
`Matrix.one_sub_card_mul_norm_le_norm_det_one_add` (in `TraceLog.lean`); their guards are here.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The resolvent identity between coarse operators** (QED3_supplement.tex l.5316–5318): if the
forward and reverse block maps factor as `A Φᵢ` and `Φᵢ' L` through maps with
`‖A Y L‖ ≤ ‖Y‖`, the penalized fine operators `Fᵢ` are invertible with `‖Fᵢ⁻¹‖ ≤ c`, `‖Φ₂‖ ≤ 1`,
`‖Φ₁'‖ ≤ 1`, `‖Φ₁ - Φ₂‖ ≤ δ`, `‖Φ₁' - Φ₂'‖ ≤ δ` and `‖F₁ - F₂‖ ≤ r`, then the coarse operators
`b - b² Qᵢ Fᵢ⁻¹ Qᵢ'` differ by at most `b² (2 c δ + c² r)`. -/
theorem l2_opNorm_terminalCoarseMaps_sub_le {A : Matrix κ ι ℂ} {L : Matrix ι κ ℂ}
    (hAL : ∀ Y : Matrix ι ι ℂ, ‖A * Y * L‖ ≤ ‖Y‖) {R₁ R₂ Φ₁ Φ₂ Φ₁' Φ₂' : Matrix ι ι ℂ}
    {b c δ r : ℝ} (hF₁ : IsUnit (terminalFineMaps R₁ (A * Φ₁) (Φ₁' * L) b))
    (hF₂ : IsUnit (terminalFineMaps R₂ (A * Φ₂) (Φ₂' * L) b))
    (hS₁ : ‖(terminalFineMaps R₁ (A * Φ₁) (Φ₁' * L) b)⁻¹‖ ≤ c)
    (hS₂ : ‖(terminalFineMaps R₂ (A * Φ₂) (Φ₂' * L) b)⁻¹‖ ≤ c)
    (hΦ₂ : ‖Φ₂‖ ≤ 1) (hΦ₁' : ‖Φ₁'‖ ≤ 1) (hΦ : ‖Φ₁ - Φ₂‖ ≤ δ) (hΦ' : ‖Φ₁' - Φ₂'‖ ≤ δ)
    (hr : ‖terminalFineMaps R₁ (A * Φ₁) (Φ₁' * L) b -
      terminalFineMaps R₂ (A * Φ₂) (Φ₂' * L) b‖ ≤ r) :
    ‖terminalCoarseMaps R₁ (A * Φ₁) (Φ₁' * L) b - terminalCoarseMaps R₂ (A * Φ₂) (Φ₂' * L) b‖ ≤
      b ^ 2 * (2 * c * δ + c ^ 2 * r) := by
  set F₁ := terminalFineMaps R₁ (A * Φ₁) (Φ₁' * L) b with hF₁def
  set F₂ := terminalFineMaps R₂ (A * Φ₂) (Φ₂' * L) b with hF₂def
  have hc : 0 ≤ c := (norm_nonneg _).trans hS₁
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hΦ
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have hr' : ‖F₂ - F₁‖ ≤ r := by rw [norm_sub_rev]; exact hr
  have hinv : F₁⁻¹ - F₂⁻¹ = F₁⁻¹ * (F₂ - F₁) * F₂⁻¹ := Matrix.inv_sub_inv (iff_of_true hF₁ hF₂)
  have hsplit : Φ₁ * F₁⁻¹ * Φ₁' - Φ₂ * F₂⁻¹ * Φ₂' = (Φ₁ - Φ₂) * F₁⁻¹ * Φ₁' +
      Φ₂ * (F₁⁻¹ - F₂⁻¹) * Φ₁' + Φ₂ * F₂⁻¹ * (Φ₁' - Φ₂') := by noncomm_ring
  have h1 : ‖(Φ₁ - Φ₂) * F₁⁻¹ * Φ₁'‖ ≤ c * δ := by
    calc _ ≤ ‖Φ₁ - Φ₂‖ * ‖F₁⁻¹‖ * ‖Φ₁'‖ := norm_mul₃_le
      _ ≤ δ * c * 1 :=
        mul_le_mul (mul_le_mul hΦ hS₁ (norm_nonneg _) hδ) hΦ₁' (norm_nonneg _) (mul_nonneg hδ hc)
      _ = c * δ := by ring
  have h2 : ‖Φ₂ * (F₁⁻¹ * (F₂ - F₁) * F₂⁻¹) * Φ₁'‖ ≤ c ^ 2 * r := by
    have hin : ‖F₁⁻¹ * (F₂ - F₁) * F₂⁻¹‖ ≤ c * r * c :=
      norm_mul₃_le.trans (mul_le_mul (mul_le_mul hS₁ hr' (norm_nonneg _) hc) hS₂ (norm_nonneg _)
        (mul_nonneg hc hr0))
    calc _ ≤ ‖Φ₂‖ * ‖F₁⁻¹ * (F₂ - F₁) * F₂⁻¹‖ * ‖Φ₁'‖ := norm_mul₃_le
      _ ≤ 1 * (c * r * c) * 1 :=
        mul_le_mul (mul_le_mul hΦ₂ hin (norm_nonneg _) zero_le_one) hΦ₁' (norm_nonneg _)
          (mul_nonneg zero_le_one (mul_nonneg (mul_nonneg hc hr0) hc))
      _ = c ^ 2 * r := by ring
  have h3 : ‖Φ₂ * F₂⁻¹ * (Φ₁' - Φ₂')‖ ≤ c * δ := by
    calc _ ≤ ‖Φ₂‖ * ‖F₂⁻¹‖ * ‖Φ₁' - Φ₂'‖ := norm_mul₃_le
      _ ≤ 1 * c * δ :=
        mul_le_mul (mul_le_mul hΦ₂ hS₂ (norm_nonneg _) zero_le_one) hΦ' (norm_nonneg _)
          (mul_nonneg zero_le_one hc)
      _ = c * δ := by ring
  have hY : ‖Φ₁ * F₁⁻¹ * Φ₁' - Φ₂ * F₂⁻¹ * Φ₂'‖ ≤ 2 * c * δ + c ^ 2 * r := by
    rw [hsplit, hinv]
    linarith [norm_add₃_le (a := (Φ₁ - Φ₂) * F₁⁻¹ * Φ₁')
      (b := Φ₂ * (F₁⁻¹ * (F₂ - F₁) * F₂⁻¹) * Φ₁') (c := Φ₂ * F₂⁻¹ * (Φ₁' - Φ₂'))]
  have hD : terminalCoarseMaps R₁ (A * Φ₁) (Φ₁' * L) b -
      terminalCoarseMaps R₂ (A * Φ₂) (Φ₂' * L) b =
        ((b : ℂ) ^ 2) • (A * (Φ₂ * F₂⁻¹ * Φ₂' - Φ₁ * F₁⁻¹ * Φ₁') * L) := by
    rw [terminalCoarseMaps_eq, terminalCoarseMaps_eq, ← hF₁def, ← hF₂def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_sub]
    abel
  rw [hD, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left ((hAL _).trans ?_) (sq_nonneg b)
  rw [norm_sub_rev]
  exact hY

end ChamberDirac

namespace AffineSignedPerm

/-! ### The cluster injection and Definition qcm:rg-operators -/

section Cluster

variable {X P B s : Type*}

/-- Every cell carries `card P` chamber sites. -/
theorem card_filter_fst_eq [Fintype X] [DecidableEq X] [Fintype P] (e : X) :
    #{v : X × P | v.1 = e} = Fintype.card P := by
  have h : ({v : X × P | v.1 = e} : Finset (X × P)) = {e} ×ˢ univ := by
    ext ⟨x, g⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
  rw [h, card_product, card_singleton, one_mul, card_univ]

/-- **`Q_j(A) J^*`** (Definition qcm:rg-operators, l.8653–8666): the cell average with the phases
`ψ` after the cluster average `J^* = Q_{fst}(1)` is the chamber average with the phases `ψ ∘ fst`
over the blocks `β ∘ fst`. -/
theorem blockAverageUnits_mul_clusterAverage [Fintype X] [DecidableEq X] [Fintype P]
    [DecidableEq B] [DecidableEq s] [Fintype s] (β : X → B) (ψ : X → ℂˣ) :
    blockAverageUnits (s := s) β ψ * blockAverageUnits (s := s) (Prod.fst : X × P → X) 1 =
      blockAverageUnits (fun v : X × P ↦ β v.1) (fun v ↦ ψ v.1) := by
  rw [blockAverageUnits_mul_blockAverageUnits (Prod.fst : X × P → X) 1 card_filter_fst_eq β ψ]
  simp only [Pi.one_apply, mul_one]
  rfl

/-- **`J Q_jᵀ(-A)`** (Definition qcm:rg-operators, l.8653–8666): the cluster injection
`J = Q♯_{fst}(1)` after the reverse cell map with the phases `ψ` is the reverse chamber map. -/
theorem clusterLift_mul_blockLiftUnits {P : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq B] [DecidableEq s] [Fintype s] (β : X → B) (ψ : X → ℂˣ) :
    blockLiftUnits (s := s) (Prod.fst : X × P → X) 1 * blockLiftUnits (s := s) β ψ =
      blockLiftUnits (fun v : X × P ↦ β v.1) (fun v ↦ ψ v.1) := by
  rw [blockLiftUnits_mul_blockLiftUnits (Prod.fst : X × P → X) 1 β ψ]
  simp only [Pi.one_apply, mul_one]
  rfl

/-- **`J P_j(A) J^*`** (Definition qcm:rg-operators, l.8667–8668): with
`P_j(A) = Q_jᵀ(-A) Q_j(A)` the cell block mean, `J P_j(A) J^*` is the chamber block mean. -/
theorem clusterLift_mul_blockMeanUnits_mul_clusterAverage [Fintype X] [DecidableEq X]
    [Fintype P] [Finite B] [DecidableEq B] [DecidableEq s] [Fintype s] (β : X → B)
    (ψ : X → ℂˣ) :
    blockLiftUnits (s := s) (Prod.fst : X × P → X) 1 * blockMeanUnits (s := s) β ψ *
        blockAverageUnits (s := s) (Prod.fst : X × P → X) 1 =
      blockMeanUnits (fun v : X × P ↦ β v.1) (fun v ↦ ψ v.1) := by
  have := Fintype.ofFinite B
  rw [← blockLiftUnits_mul_blockAverageUnits β ψ, ← Matrix.mul_assoc,
    clusterLift_mul_blockLiftUnits, Matrix.mul_assoc, blockAverageUnits_mul_clusterAverage,
    blockLiftUnits_mul_blockAverageUnits]

end Cluster

section Operators

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ)

/-- **`coarseOperatorC` is `D_j(A)` of Definition qcm:rg-operators** (l.8674–8682):
`D = b - b² Q(A) J^* (R + b J P(A) J^*)⁻¹ J Q^T(-A)` with `R = η⁻¹ ∑ᵢ Δᵢ(z) + μ` the fine operator
of the link phases `z`, `Q(A)` the cell average with the block phases `ψ`, `P(A) = Q^T(-A) Q(A)`
and `J`, `J^*` the cluster injection and average. -/
theorem coarseOperatorC_eq_cluster (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) :
    coarseOperatorC p γ w ρ β η b μ z ψ = (b : ℂ) • 1 - (b : ℂ) ^ 2 •
      (blockAverageUnits (s := s) β ψ *
          blockAverageUnits (s := s) (Prod.fst : X × SignedPerm (Fin (n + 1)) → X) 1 *
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1 + (b : ℂ) •
          (blockLiftUnits (s := s) (Prod.fst : X × SignedPerm (Fin (n + 1)) → X) 1 *
            blockMeanUnits (s := s) β ψ *
              blockAverageUnits (s := s) (Prod.fst : X × SignedPerm (Fin (n + 1)) → X) 1))⁻¹ *
        (blockLiftUnits (s := s) (Prod.fst : X × SignedPerm (Fin (n + 1)) → X) 1 *
          blockLiftUnits (s := s) β ψ)) := by
  rw [clusterLift_mul_blockMeanUnits_mul_clusterAverage, blockAverageUnits_mul_clusterAverage,
    clusterLift_mul_blockLiftUnits, coarseOperatorC, ChamberDirac.terminalCoarseMaps_eq,
    ChamberDirac.terminalFineMaps, blockLiftUnits_mul_blockAverageUnits]

variable {β η b μ}

/-- **Accretivity of `D_A + μ + b J P(A) J^*`** (QED3_supplement.tex l.5319): at a `U(1)`
connection `u` and unimodular block phases `φ`, for Hermitian spin matrices, `ρ ≥ 0`, nonnegative
balanced weights, `η > 0` and `b ≥ 0`, the blocked operator has real part at least `μ`. -/
theorem mul_sum_norm_sq_le_re_dotProduct_blockedOperatorC (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 ≤ b) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (φ : X → Circle)
    (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    μ * ∑ a, ‖v a‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ (blockedOperatorC p γ w ρ β η b μ
      (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (φ x)) *ᵥ v)) := by
  have h1 := mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec p γ w ρ η μ hγ hρ hw0 hwb hη u v
  have h2 : 0 ≤ (star v ⬝ᵥ (blockMeanUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ Circle.toUnits (φ v.1)) *ᵥ v)).re :=
    (Complex.nonneg_iff.1 ((posSemidef_blockMean (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ φ v.1)).dotProduct_mulVec_nonneg
        v)).1
  rw [blockedOperatorC, ChamberDirac.terminalFineMaps, blockLiftUnits_mul_blockAverageUnits]
  simp only [RCLike.re_to_complex, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul] at h1 ⊢
  nlinarith [mul_nonneg hb h2]

/-- **`‖S(A)‖ ≤ μ⁻¹` for real `A`** (QED3_supplement.tex l.5319, "accretivity of
`D_𝒜 + μ_k + b_k J P_k(𝒜) J^*` gives `‖S_k(𝒜)‖ ≤ μ_k⁻¹`"): the blocked operator at a `U(1)`
connection and unimodular block phases is invertible with inverse of norm at most `μ⁻¹`. -/
theorem isUnit_and_l2_opNorm_inv_blockedOperatorC_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 ≤ b) (hμ : 0 < μ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (φ : X → Circle) :
    IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ))
        (fun x ↦ Circle.toUnits (φ x))) ∧
      ‖(blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ))
        (fun x ↦ Circle.toUnits (φ x)))⁻¹‖ ≤ μ⁻¹ := by
  have h := mul_sum_norm_sq_le_re_dotProduct_blockedOperatorC p γ w ρ (β := β) (μ := μ) hγ hρ
    hw0 hwb hη hb u φ
  refine ⟨Matrix.isUnit_of_mul_re_dotProduct_le hμ
    fun v : (X × SignedPerm (Fin (n + 1))) × s → ℂ ↦ ?_,
    Matrix.l2_opNorm_inv_le_of_mul_re_dotProduct_le hμ h⟩
  simpa only [RCLike.re_to_complex, re_star_dotProduct_self] using h v

/-- **Step 8 of Proposition 6.2 before the constants** (QED3_supplement.tex l.5314–5323): at two
`U(1)` connections `u₁, u₂` and unimodular block phases `φ₁, φ₂` with `|φ₁ - φ₂| ≤ δ`, equal blocks,
Hermitian spin matrices, `ρ ≥ 0`, nonnegative balanced weights, `η > 0`, `b ≥ 0` and `μ > 0`,
`‖D(u₁, φ₁) - D(u₂, φ₂)‖ ≤ b² (2 μ⁻¹ δ + μ⁻² (‖R(u₁) - R(u₂)‖ + 2 b δ))`, with
`R(u) = η⁻¹ ∑ᵢ Δᵢ(u) + μ`: the resolvent identity, `‖S‖ ≤ μ⁻¹`, `‖(Q₁ - Q₂) J^*‖ ≤ δ` and
`‖P₁ - P₂‖ ≤ 2 δ`. -/
theorem l2_opNorm_coarseOperatorC_sub_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 ≤ b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u₁ u₂ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (φ₁ φ₂ : X → Circle) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ x, ‖(φ₁ x : ℂ) - φ₂ x‖ ≤ δ) :
    ‖coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u₁ l : ℂ)) (fun x ↦ Circle.toUnits (φ₁ x)) -
        coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u₂ l : ℂ)) (fun x ↦ Circle.toUnits (φ₂ x))‖ ≤
      b ^ 2 * (2 * μ⁻¹ * δ + μ⁻¹ ^ 2 *
        (‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i + (μ : ℂ) • 1) -
          ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i + (μ : ℂ) • 1)‖ +
          2 * b * δ)) := by
  set β' : X × SignedPerm (Fin (n + 1)) → B := fun v ↦ β v.1 with hβ'
  have hN' : ∀ e, #{v | β' v = e} = N * Fintype.card (SignedPerm (Fin (n + 1))) :=
    card_filter_chamber_eq β hN
  have hAL : ∀ Y : Matrix ((X × SignedPerm (Fin (n + 1))) × s) _ ℂ,
      ‖blockAverage (s := s) β' 1 * Y * blockLift β' 1‖ ≤ ‖Y‖ :=
    l2_opNorm_blockAverage_mul_mul_blockLift_le β' 1 (Nat.mul_ne_zero hN0 Fintype.card_ne_zero) hN'
  have hQ (φ : X → Circle) : blockAverageUnits (s := s) β' (fun v ↦ Circle.toUnits (φ v.1)) =
      blockAverage β' 1 * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
        ((Circle.toUnits (φ a.1.1) : ℂˣ) : ℂ) :=
    blockAverageUnits_eq_mul_diagonal β' _
  have hQ' (φ : X → Circle) : blockLiftUnits (s := s) β' (fun v ↦ Circle.toUnits (φ v.1)) =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
        (((Circle.toUnits (φ a.1.1))⁻¹ : ℂˣ) : ℂ)) * blockLift β' 1 :=
    blockLiftUnits_eq_diagonal_mul β' _
  have hD (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (φ : X → Circle) :
      coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (φ x)) =
        ChamberDirac.terminalCoarseMaps
          ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1)
          (blockAverage β' 1 * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
            ((Circle.toUnits (φ a.1.1) : ℂˣ) : ℂ))
          ((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
            (((Circle.toUnits (φ a.1.1))⁻¹ : ℂˣ) : ℂ)) * blockLift β' 1) b := by
    rw [← hQ, ← hQ']
    rfl
  have hF (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (φ : X → Circle) :
      ChamberDirac.terminalFineMaps
          ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1)
          (blockAverage β' 1 * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
            ((Circle.toUnits (φ a.1.1) : ℂˣ) : ℂ))
          ((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
            (((Circle.toUnits (φ a.1.1))⁻¹ : ℂˣ) : ℂ)) * blockLift β' 1) b =
        blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) (fun x ↦ Circle.toUnits (φ x)) := by
    rw [← hQ, ← hQ']
    rfl
  have hdiag (φ : X → Circle) : ‖(diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      ((Circle.toUnits (φ a.1.1) : ℂˣ) : ℂ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ by
      rw [coe_toUnits, Circle.norm_coe]
  have hdiag' (φ : X → Circle) : ‖(diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      (((Circle.toUnits (φ a.1.1))⁻¹ : ℂˣ) : ℂ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ by
      rw [coe_toUnits_inv, Complex.norm_conj, Circle.norm_coe]
  have hdδ : ‖(diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      ((Circle.toUnits (φ₁ a.1.1) : ℂˣ) : ℂ)) - diagonal fun a ↦
        ((Circle.toUnits (φ₂ a.1.1) : ℂˣ) : ℂ)‖ ≤ δ := by
    rw [diagonal_sub, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hδ0).2 fun a ↦ by
      rw [coe_toUnits, coe_toUnits]
      exact hδ a.1.1
  have hdδ' : ‖(diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      (((Circle.toUnits (φ₁ a.1.1))⁻¹ : ℂˣ) : ℂ)) - diagonal fun a ↦
        (((Circle.toUnits (φ₂ a.1.1))⁻¹ : ℂˣ) : ℂ)‖ ≤ δ := by
    rw [diagonal_sub, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hδ0).2 fun a ↦ by
      rw [coe_toUnits_inv, coe_toUnits_inv, ← map_sub, Complex.norm_conj]
      exact hδ a.1.1
  have hM : ‖blockMeanUnits (s := s) β' (fun v ↦ Circle.toUnits (φ₁ v.1)) -
      blockMeanUnits (s := s) β' (fun v ↦ Circle.toUnits (φ₂ v.1))‖ ≤ 2 * δ := by
    refine l2_opNorm_blockMeanUnits_sub_le β' _ _ (by linarith) fun v v' _ ↦ ?_
    rw [coe_toUnits_inv, coe_toUnits_inv, coe_toUnits, coe_toUnits]
    have he : starRingEnd ℂ (φ₁ v.1 : ℂ) * φ₁ v'.1 - starRingEnd ℂ (φ₂ v.1 : ℂ) * φ₂ v'.1 =
        starRingEnd ℂ ((φ₁ v.1 : ℂ) - φ₂ v.1) * φ₁ v'.1 +
          starRingEnd ℂ (φ₂ v.1 : ℂ) * ((φ₁ v'.1 : ℂ) - φ₂ v'.1) := by
      rw [map_sub]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Circle.norm_coe,
      Circle.norm_coe]
    linarith [hδ v.1, hδ v'.1]
  obtain ⟨hU₁, hS₁⟩ := isUnit_and_l2_opNorm_inv_blockedOperatorC_le p γ w ρ hγ hρ hw0 hwb hη hb
    hμ u₁ φ₁ (β := β)
  obtain ⟨hU₂, hS₂⟩ := isUnit_and_l2_opNorm_inv_blockedOperatorC_le p γ w ρ hγ hρ hw0 hwb hη hb
    hμ u₂ φ₂ (β := β)
  have hr : ‖blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u₁ l : ℂ))
        (fun x ↦ Circle.toUnits (φ₁ x)) -
      blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u₂ l : ℂ)) (fun x ↦ Circle.toUnits (φ₂ x))‖ ≤
      ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i + (μ : ℂ) • 1) -
          ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i + (μ : ℂ) • 1)‖ +
        2 * b * δ := by
    rw [blockedOperatorC, blockedOperatorC, ChamberDirac.terminalFineMaps,
      ChamberDirac.terminalFineMaps, blockLiftUnits_mul_blockAverageUnits,
      blockLiftUnits_mul_blockAverageUnits, add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    calc b * ‖_‖ ≤ b * (2 * δ) := mul_le_mul_of_nonneg_left hM hb
      _ = 2 * b * δ := by ring
  rw [hD, hD]
  rw [← hF, ← hF] at hr
  rw [← hF] at hU₁ hS₁
  rw [← hF] at hU₂ hS₂
  refine (ChamberDirac.l2_opNorm_terminalCoarseMaps_sub_le hAL hU₁ hU₂ hS₁ hS₂ (hdiag φ₂)
    (hdiag' φ₁) hdδ hdδ' hr).trans_eq ?_
  ring

/-- **Step 8 of Proposition 6.2, the display** (QED3_supplement.tex l.5314–5323):
`‖D_k(𝒜₁) - D_k(𝒜₂)‖ ≤ 12 μ_k⁻² e_k |𝒜₁ - 𝒜₂|_∞`. The two perturbation bounds that follow
Definition qcm:rg-operators (l.8722–8735, "the nested paths satisfy `η_k |τ_k 𝒜| ≤ (3/2) |𝒜|_∞`"
and the four-hop formula) enter at `t = e_k |𝒜₁ - 𝒜₂|_∞` as the premises `|φ₁ - φ₂| ≤ (3/2) t` on
the block phases and `‖D_{𝒜₁} - D_{𝒜₂}‖ ≤ 6 t` on the fine operators; `b_k ≤ 1` and `μ_k ≤ 1`
(l.5319). The terms add up to `b² (3 μ⁻¹ + (6 + 3 b) μ⁻²) t ≤ 12 μ⁻² t`. -/
theorem l2_opNorm_coarseOperatorC_sub_le_twelve (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u₁ u₂ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (φ₁ φ₂ : X → Circle) {t : ℝ} (ht : 0 ≤ t) (hφ : ∀ x, ‖(φ₁ x : ℂ) - φ₂ x‖ ≤ 3 / 2 * t)
    (hR : ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i + (μ : ℂ) • 1) -
          ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
        6 * t) :
    ‖coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u₁ l : ℂ)) (fun x ↦ Circle.toUnits (φ₁ x)) -
        coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u₂ l : ℂ)) (fun x ↦ Circle.toUnits (φ₂ x))‖ ≤
      12 * μ⁻¹ ^ 2 * t := by
  refine (l2_opNorm_coarseOperatorC_sub_le p γ w ρ hγ hρ hw0 hwb hη hb hμ hN0 hN u₁ u₂ φ₁ φ₂
    (by linarith) hφ).trans ?_
  set r := ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i + (μ : ℂ) • 1) -
          ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i + (μ : ℂ) • 1)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc1 : 1 ≤ μ⁻¹ := by simpa using inv_anti₀ hμ hμ1
  have hcc : μ⁻¹ ≤ μ⁻¹ ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb hb1
  have hA : 2 * μ⁻¹ * (3 / 2 * t) ≤ 3 * μ⁻¹ ^ 2 * t := by
    nlinarith [mul_le_mul_of_nonneg_right hcc ht]
  have hB : μ⁻¹ ^ 2 * (r + 2 * b * (3 / 2 * t)) ≤ μ⁻¹ ^ 2 * (9 * t) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hb1 ht]) (sq_nonneg _)
  have hX0 : 0 ≤ 2 * μ⁻¹ * (3 / 2 * t) + μ⁻¹ ^ 2 * (r + 2 * b * (3 / 2 * t)) := by
    have : 0 ≤ b * t := mul_nonneg hb ht
    have : 0 ≤ μ⁻¹ * t := mul_nonneg (by linarith) ht
    have : 0 ≤ r + 2 * b * (3 / 2 * t) := by nlinarith
    nlinarith [sq_nonneg μ⁻¹, mul_nonneg (sq_nonneg μ⁻¹) this]
  calc b ^ 2 * (2 * μ⁻¹ * (3 / 2 * t) + μ⁻¹ ^ 2 * (r + 2 * b * (3 / 2 * t)))
      ≤ 1 * (2 * μ⁻¹ * (3 / 2 * t) + μ⁻¹ ^ 2 * (r + 2 * b * (3 / 2 * t))) :=
        mul_le_mul_of_nonneg_right hb2 hX0
    _ ≤ 12 * μ⁻¹ ^ 2 * t := by linarith

/-- **The four-hop bound** (QED3_supplement.tex l.8722–8726, "the four-hop formula gives
`‖D_A - D_{A'}‖ ≤ 6 e_j ‖A - A'‖_∞`"): only the bonds of type `n + 1` carry the link field, and
each bond type hops along a bijection, so at two `U(1)` link fields within `δ` of each other, for
a Hermitian Clifford family `γ` and `η > 0`, the fine operators `R(u) = η⁻¹ ∑ᵢ Δᵢ(u) + μ` differ
by at most `η⁻¹ (|w_{n+1}|/2)(|ρ| + 1) δ`. -/
theorem l2_opNorm_fineOperator_sub_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ a c, γ a * γ c + γ c * γ a = if a = c then 2 else 0) (hη : 0 < η)
    (u₁ u₂ : CubicalCell X (Fin (n + 1)) 1 → Circle) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ l, ‖(u₁ l : ℂ) - u₂ l‖ ≤ δ) :
    ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i + (μ : ℂ) • 1) -
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
      η⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) * δ := by
  have hph : ∀ x i, ‖bondPhaseC p (fun l ↦ (u₂ l : ℂ)) x i -
      bondPhaseC p (fun l ↦ (u₁ l : ℂ)) x i‖ ≤ if i = Fin.last (n + 1) then δ else 0 := by
    intro x i
    unfold bondPhaseC
    try beta_reduce
    split_ifs
    · rw [norm_sub_rev]
      exact hδ _
    · rw [inv_sub_inv (Circle.coe_ne_zero _) (Circle.coe_ne_zero _), norm_div, norm_mul,
        Circle.norm_coe, Circle.norm_coe, mul_one, div_one]
      exact hδ _
    · simp
  have hD : ∀ i, bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i -
      bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i =
      hoppingMatrix (chamberNeighbor p · i) fun x ↦
        (bondPhaseC p (fun l ↦ (u₂ l : ℂ)) x i - bondPhaseC p (fun l ↦ (u₁ l : ℂ)) x i) •
          bondHopping γ w ρ x.2 i := by
    intro i
    rw [bondDifferenceC, bondDifferenceC, sub_sub_sub_cancel_left, eq_comm, eq_sub_iff_add_eq,
      hoppingMatrix_add]
    congr 1
    funext x
    rw [sub_smul, sub_add_cancel]
  have hnorm : ∀ i, ‖bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i -
      bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i‖ ≤
      if i = Fin.last (n + 1) then |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * δ else 0 := by
    intro i
    rw [hD i]
    refine l2_opNorm_hoppingMatrix_le (chamberNeighbor_involutive p i).bijective _
      (by split_ifs <;> first | exact le_rfl | exact mul_nonneg (by positivity) hδ0) fun x ↦ ?_
    have h1 := hph x i
    have h2 := l2_opNorm_bondHopping_le hγ hγγ w ρ x.2 i
    rw [norm_smul]
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      rw [ite_eq_left rfl] at h1 ⊢
      calc _ ≤ δ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) :=
            mul_le_mul h1 h2 (norm_nonneg _) hδ0
        _ = _ := by ring
    · rw [ite_eq_right hi] at h1 ⊢
      rw [le_antisymm h1 (norm_nonneg _), zero_mul]
  have hsum : ‖∑ i, (bondDifferenceC p γ w ρ (fun l ↦ (u₁ l : ℂ)) i -
      bondDifferenceC p γ w ρ (fun l ↦ (u₂ l : ℂ)) i)‖ ≤
      |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * δ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hnorm i).trans_eq (by simp))
  rw [add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hη.le)

/-- **The four-hop bound at the link phases `e^{i e η A}`** (QED3_supplement.tex l.8722–8726 and
the phases of Definition qcm:rg-operators, `U_A(x, x^{(3)}) = e^{i e_j η_j A(c, c_3)}`): for two
real link fields with `|A₁ - A₂| ≤ a` on every link, `e ≥ 0`, `η > 0`, `|w_{n+1}| ≤ 6` and
`|ρ| ≤ 1` (the standard weights have `w_3 = 6`, and `0 < ρ < 1`),
`‖R(A₁) - R(A₂)‖ ≤ 6 e a`, `R(A) = η⁻¹ ∑ᵢ Δᵢ(e^{i e η A}) + μ`: the bound
`‖D_{𝒜₁} - D_{𝒜₂}‖ ≤ 6 e_k |𝒜₁ - 𝒜₂|_∞` of Step 8. -/
theorem l2_opNorm_fineOperator_exp_sub_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ a c, γ a * γ c + γ c * γ a = if a = c then 2 else 0) (hη : 0 < η) {e a : ℝ}
    (he : 0 ≤ e) (A₁ A₂ : CubicalCell X (Fin (n + 1)) 1 → ℝ) (ha0 : 0 ≤ a)
    (ha : ∀ l, |A₁ l - A₂ l| ≤ a) (hw : |w (Fin.last (n + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) :
    ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (Circle.exp (e * η * A₁ l) : ℂ)) i +
          (μ : ℂ) • 1) -
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (Circle.exp (e * η * A₂ l) : ℂ)) i +
          (μ : ℂ) • 1)‖ ≤ 6 * (e * a) := by
  have hexp : ∀ x y : ℝ, ‖(Circle.exp x : ℂ) - Circle.exp y‖ ≤ |x - y| := fun x y ↦ by
    have h : (Circle.exp x : ℂ) - Circle.exp y =
        Circle.exp y * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
      rw [Circle.coe_exp, Circle.coe_exp, mul_sub, mul_one, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [h, norm_mul, Circle.norm_coe, one_mul, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hδ : ∀ l, ‖(Circle.exp (e * η * A₁ l) : ℂ) - Circle.exp (e * η * A₂ l)‖ ≤
      e * η * a := fun l ↦ by
    refine (hexp _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg he hη.le)]
    exact mul_le_mul_of_nonneg_left (ha l) (mul_nonneg he hη.le)
  refine (l2_opNorm_fineOperator_sub_le p γ w ρ (μ := μ) hγ hγγ hη
    (fun l ↦ Circle.exp (e * η * A₁ l)) (fun l ↦ Circle.exp (e * η * A₂ l))
    (mul_nonneg (mul_nonneg he hη.le) ha0) hδ).trans ?_
  have hX : |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) ≤ 6 :=
    (mul_le_mul (by linarith : |w (Fin.last (n + 1))| / 2 ≤ 3) (by linarith : |ρ| + 1 ≤ 2)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hea : 0 ≤ e * a := mul_nonneg he ha0
  calc η⁻¹ * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) * (e * η * a)
      = |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (e * a) * (η⁻¹ * η) := by ring
    _ = |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) * (e * a) := by
        rw [inv_mul_cancel₀ hη.ne', mul_one]
    _ ≤ 6 * (e * a) := mul_le_mul_of_nonneg_right hX hea

/-- **Step 8's display with the four-hop bound discharged** (QED3_supplement.tex l.5314–5323 and
l.8722–8734): at the link phases `e^{i e η A_i}` of two real link fields with
`|A₁ - A₂| ≤ a` on every link, Hermitian Clifford `γ`, `0 ≤ ρ ≤ 1`, nonnegative balanced weights
with `w_{n+1} ≤ 6`, `η > 0`, `0 ≤ b ≤ 1`, `0 < μ ≤ 1` and block phases within `(3/2) e a` of
each other, `‖D(A₁, φ₁) - D(A₂, φ₂)‖ ≤ 12 μ⁻² e a`. The block-phase clause is the second
perturbation bound after Definition qcm:rg-operators ("the nested paths have total length at most
`3/2` after multiplication by `η_j`"), kept as the premise `hφ`; the fine-operator clause is
`l2_opNorm_fineOperator_exp_sub_le`. -/
theorem l2_opNorm_coarseOperatorC_exp_sub_le_twelve (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ a c, γ a * γ c + γ c * γ a = if a = c then 2 else 0) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hw6 : w (Fin.last (n + 1)) ≤ 6) (hη : 0 < η) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N)
    (A₁ A₂ : CubicalCell X (Fin (n + 1)) 1 → ℝ) {e a : ℝ} (he : 0 ≤ e) (ha0 : 0 ≤ a)
    (ha : ∀ l, |A₁ l - A₂ l| ≤ a) (φ₁ φ₂ : X → Circle)
    (hφ : ∀ x, ‖(φ₁ x : ℂ) - φ₂ x‖ ≤ 3 / 2 * (e * a)) :
    ‖coarseOperatorC p γ w ρ β η b μ (fun l ↦ (Circle.exp (e * η * A₁ l) : ℂ))
          (fun x ↦ Circle.toUnits (φ₁ x)) -
        coarseOperatorC p γ w ρ β η b μ (fun l ↦ (Circle.exp (e * η * A₂ l) : ℂ))
          (fun x ↦ Circle.toUnits (φ₂ x))‖ ≤ 12 * μ⁻¹ ^ 2 * (e * a) :=
  l2_opNorm_coarseOperatorC_sub_le_twelve p γ w ρ hγ hρ hw0 hwb hη hb hb1 hμ hμ1 hN0 hN
    (fun l ↦ Circle.exp (e * η * A₁ l)) (fun l ↦ Circle.exp (e * η * A₂ l)) φ₁ φ₂
    (mul_nonneg he ha0) hφ
    (l2_opNorm_fineOperator_exp_sub_le p γ w ρ hγ hγγ hη he A₁ A₂ ha0 ha
      (by rw [abs_of_nonneg (hw0 _)]; exact hw6) (by rw [abs_of_nonneg hρ]; exact hρ1))

/-- **The block-phase clause from the phases `e^{i e η τ}`** (Definition qcm:rg-operators,
`φ_A(z, c) = e^{i e_j η_j τ_j A(z, c)}`, and QED3_supplement.tex l.8730–8734): if the angles
`τ₁, τ₂` of two block phases satisfy `η |τ₁ - τ₂| ≤ (3/2) a` (the nested-path clause at the
difference of the fields, `τ` being linear in the field), `e ≥ 0` and `η > 0`, then
`|φ₁ - φ₂| ≤ (3/2) e a`. -/
theorem norm_exp_sub_exp_le_of_pathLength {η e a : ℝ} (hη : 0 < η) (he : 0 ≤ e)
    {τ₁ τ₂ : ℝ} (hτ : η * |τ₁ - τ₂| ≤ 3 / 2 * a) :
    ‖(Circle.exp (e * η * τ₁) : ℂ) - Circle.exp (e * η * τ₂)‖ ≤ 3 / 2 * (e * a) := by
  have h : (Circle.exp (e * η * τ₁) : ℂ) - Circle.exp (e * η * τ₂) =
      Circle.exp (e * η * τ₂) *
        (Complex.exp (Complex.I * ((e * η * τ₁ - e * η * τ₂ : ℝ) : ℂ)) - 1) := by
    rw [Circle.coe_exp, Circle.coe_exp, mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul, Circle.norm_coe, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos hη, mul_assoc]
  calc e * (η * |τ₁ - τ₂|) ≤ e * (3 / 2 * a) := mul_le_mul_of_nonneg_left hτ he
    _ = 3 / 2 * (e * a) := by ring

/-- **Step 8's display at the phases of Definition qcm:rg-operators** (QED3_supplement.tex
l.5314–5334 and l.8722–8730): at the link phases `e^{i e η 𝒜}` and the block phases
`φ_𝒜(x) = e^{i e η τ_k 𝒜(x)}`, `τ_k` the sum of the contour averages through the nested block
centres (`LatticeGauge.Abelian.nestedContourSumₗ`, at an integer lift of the sites), for real
fields with `|𝒜₁ - 𝒜₂| ≤ a` on every link, odd `L`, `η = L^{-k}`, dimension at most three,
Hermitian Clifford `γ`, `0 ≤ ρ ≤ 1`, nonnegative balanced weights with `w_{n+1} ≤ 6`,
`0 ≤ b ≤ 1`, `0 < μ ≤ 1` and blocks of equal size:
`‖D_k(𝒜₁) - D_k(𝒜₂)‖ ≤ 12 μ⁻² e a`. Both perturbation bounds that follow the definition are
proved here: the four-hop bound (`l2_opNorm_fineOperator_exp_sub_le`) and the nested-path bound
`η |τ_k 𝒜| ≤ (3/2) |𝒜|_∞` (`LatticeGauge.Abelian.norm_nestedContourSumₗ_le_of_le_div_pow`). -/
theorem l2_opNorm_coarseOperatorC_nestedPhase_sub_le_twelve (hn : n ≤ 2)
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ a c, γ a * γ c + γ c * γ a = if a = c then 2 else 0) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hw6 : w (Fin.last (n + 1)) ≤ 6) {L k : ℕ} (hL : Odd L) (hη : η = ((L : ℝ) ^ k)⁻¹)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (lift : X → Fin (n + 1) → ℤ)
    (A₁ A₂ : LatticeGauge.LatticeLink X (Fin (n + 1)) → ℝ) {e a : ℝ} (he : 0 ≤ e) (ha0 : 0 ≤ a)
    (ha : ∀ l, |A₁ l - A₂ l| ≤ a) :
    ‖coarseOperatorC p γ w ρ β η b μ
          (fun c ↦ (Circle.exp (e * η * A₁ (LatticeGauge.LatticeLink.equivCubicalCell.symm c)) :
            ℂ))
          (fun x ↦ Circle.toUnits (Circle.exp
            (e * η * LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A₁))) -
        coarseOperatorC p γ w ρ β η b μ
          (fun c ↦ (Circle.exp (e * η * A₂ (LatticeGauge.LatticeLink.equivCubicalCell.symm c)) :
            ℂ))
          (fun x ↦ Circle.toUnits (Circle.exp
            (e * η * LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A₂)))‖ ≤
      12 * μ⁻¹ ^ 2 * (e * a) := by
  have hLk : 0 < (L : ℝ) ^ k := pow_pos (by exact_mod_cast hL.pos) k
  have hη0 : 0 < η := by
    rw [hη]
    exact inv_pos.2 hLk
  have hn' : ((n + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : n + 1 ≤ 3)
  have hτ : ∀ x, η * |LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A₁ -
      LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) A₂| ≤ 3 / 2 * a := fun x ↦ by
    rw [← map_sub, ← Real.norm_eq_abs]
    have h := LatticeGauge.Abelian.norm_nestedContourSumₗ_le_of_le_div_pow p hL k (lift x)
      (A := A₁ - A₂) (mul_nonneg hLk.le ha0) fun l ↦ by
        rw [mul_div_cancel_left₀ _ hLk.ne', Real.norm_eq_abs]
        exact ha l
    rw [Fintype.card_fin] at h
    calc η * ‖LatticeGauge.Abelian.nestedContourSumₗ p L k (lift x) (A₁ - A₂)‖
        ≤ ((L : ℝ) ^ k)⁻¹ * (((n + 1 : ℕ) : ℝ) / 2 * ((L : ℝ) ^ k * a)) := by
          rw [hη]
          exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hLk.le)
      _ = ((n + 1 : ℕ) : ℝ) / 2 * a := by
          rw [mul_left_comm, ← mul_assoc ((L : ℝ) ^ k)⁻¹ ((L : ℝ) ^ k) a,
            inv_mul_cancel₀ hLk.ne', one_mul]
      _ ≤ 3 / 2 * a := mul_le_mul_of_nonneg_right (by linarith) ha0
  exact l2_opNorm_coarseOperatorC_exp_sub_le_twelve p γ w ρ hγ hγγ hρ hρ1 hw0 hwb hw6 hη0 hb
    hb1 hμ hμ1 hN0 hN (fun c ↦ A₁ (LatticeGauge.LatticeLink.equivCubicalCell.symm c))
    (fun c ↦ A₂ (LatticeGauge.LatticeLink.equivCubicalCell.symm c)) he ha0 (fun c ↦ ha _) _ _
    fun x ↦ norm_exp_sub_exp_le_of_pathLength hη0 he (hτ x)

end Operators

end AffineSignedPerm

namespace AbelianGauge

/-- **The last inequality of Step 8 of Proposition 6.2** (QED3_supplement.tex l.5338–5341,
`c(A') ≥ c_⋆ - 7 (c_⋆/28 + ℓ_⋆³ δ_⋆) - 2 δ_2 ≥ c_⋆/2`): the first inequality is the input
the print takes from Steps 9 and 12 of the proof of Theorem 5.16 at `𝒜'` (premise `hc`); the
second follows from the two size bounds of Step 9 of that proof (l.4607,
`ℓ_⋆³ δ_⋆ ≤ 10⁻⁵ e_⋆^{3/4-10ε} d_⋆`, `δ_2 ≤ 10⁻⁶ e_⋆^{5/4-12ε} d_⋆²`), `c_⋆ ≥ d_⋆/3` (l.4644),
`0 ≤ d_⋆ ≤ 1`, `0 ≤ e_⋆ ≤ 1` and `ε ≤ 1/200`. -/
theorem half_le_of_stepEight {c cs ds ℓδ δ₂ e ε : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hε : ε ≤ 1 / 200) (hd0 : 0 ≤ ds) (hd1 : ds ≤ 1) (hcs : ds / 3 ≤ cs)
    (hℓδ : ℓδ ≤ 1 / 100000 * e ^ (3 / 4 - 10 * ε) * ds)
    (hδ₂ : δ₂ ≤ 1 / 1000000 * e ^ (5 / 4 - 12 * ε) * ds ^ 2)
    (hc : cs - 7 * (cs / 28 + ℓδ) - 2 * δ₂ ≤ c) : cs / 2 ≤ c := by
  have h1 : e ^ (3 / 4 - 10 * ε) ≤ 1 := Real.rpow_le_one he0 he1 (by linarith)
  have h2 : e ^ (5 / 4 - 12 * ε) ≤ 1 := Real.rpow_le_one he0 he1 (by linarith)
  have h1' : e ^ (3 / 4 - 10 * ε) * ds ≤ ds := mul_le_of_le_one_left hd0 h1
  have h2' : e ^ (5 / 4 - 12 * ε) * ds ^ 2 ≤ ds :=
    (mul_le_of_le_one_left (sq_nonneg _) h2).trans (by nlinarith)
  nlinarith

/-- **The conclusion of Step 10 of Proposition 6.2** (QED3_supplement.tex l.5360–5370): from the
display of Steps 2, 5, 8 and 9 at the pair of Step 7,
`c_⋆/2 ≤ 12 ρ c_b⁻¹ L^{-k_⋆} + L^{k_⋆} β_N 𝖤^{A'}[‖ψ‖²; 𝒢] + ¼ (e_⋆^{5/4-12ε} + 3 ϖ μ̄(𝒢ᶜ))`
(premise `hdisp`, written with `Lk = L^{k_⋆}`), the two large-`N` clauses of l.5367
(`12 ρ c_b⁻¹ L^{-k_⋆} ≤ c_⋆/8`, `(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16`), and the bounds of the terminal
smallness `c_⋆ ≥ (8/3) e_⋆^{ε/2}`, `e_⋆^{5/4-12.5ε} ≤ 1/8` (l.5366) with `0 < e_⋆`, one has
`L^{k_⋆} β_N 𝖤^{A'}[‖ψ‖²; 𝒢] ≥ c_⋆/4`, hence `β_N > 0` as `𝖤^{A'}[‖ψ‖²; 𝒢] ≥ 0`. -/
theorem pos_of_stepTen_display {cs ρcb Lk β Eψ e ε ϖμ : ℝ} (hLk : 0 < Lk) (hE : 0 ≤ Eψ)
    (he : 0 < e) (hcs : 8 / 3 * e ^ (ε / 2) ≤ cs) (he8 : e ^ (5 / 4 - 25 / 2 * ε) ≤ 1 / 8)
    (h1 : 12 * ρcb / Lk ≤ cs / 8) (h3 : 3 / 4 * ϖμ ≤ cs / 16)
    (hdisp : cs / 2 ≤ 12 * ρcb / Lk + Lk * β * Eψ + 1 / 4 * (e ^ (5 / 4 - 12 * ε) + 3 * ϖμ)) :
    cs / 4 ≤ Lk * β * Eψ ∧ 0 < β := by
  have hsplit : e ^ (5 / 4 - 12 * ε) = e ^ (5 / 4 - 25 / 2 * ε) * e ^ (ε / 2) := by
    rw [← Real.rpow_add he]
    ring_nf
  have hpos : 0 ≤ e ^ (ε / 2) := (Real.rpow_pos_of_pos he _).le
  have h2 : 1 / 4 * e ^ (5 / 4 - 12 * ε) ≤ cs / 16 := by
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_right he8 hpos]
  have hmain : cs / 4 ≤ Lk * β * Eψ := by linarith
  refine ⟨hmain, lt_of_not_ge fun hβ ↦ ?_⟩
  have hcs0 : 0 < cs := lt_of_lt_of_le (by positivity) hcs
  have : Lk * β * Eψ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hLk.le hβ) hE
  linarith

end AbelianGauge

/-! ### Witnesses -/

/-- The last inequality of Step 8 at `e = 1/2`, `d_⋆ = 1/2`, `c_⋆ = 1/6`, nonzero `ℓ³δ`, `δ_2`. -/
example : (1 / 6 : ℝ) / 2 ≤ 1 / 6 - 7 * (1 / 6 / 28 + 1 / 10 ^ 7) - 2 * (1 / 10 ^ 8) :=
  AbelianGauge.half_le_of_stepEight (e := 1 / 2) (ε := 1 / 200) (ds := 1 / 2) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by
      have : (1 / 2 : ℝ) ^ (3 / 4 - 10 * (1 / 200) : ℝ) ≥ 1 / 2 :=
        Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      nlinarith)
    (by
      have : (1 / 2 : ℝ) ^ (5 / 4 - 12 * (1 / 200) : ℝ) ≥ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ (5 / 4 - 12 * (1 / 200) : ℝ) ≥ (1 / 2) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          _ = 1 / 4 := by rw [Real.rpow_two]; norm_num
      nlinarith)
    le_rfl

open AffineSignedPerm in
/-- (K23) at a non-scalar matrix: `X = diag(1/2, 0)`, `‖X‖ ≤ 1`. -/
example : 1 - Fintype.card (Fin 2) *
    ‖(diagonal ![(1 / 2 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      ‖(1 + (diagonal ![(1 / 2 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ)).det‖ := by
  refine Matrix.one_sub_card_mul_norm_le_norm_det_one_add ?_
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  fin_cases i <;> norm_num

/-- The resolvent identity at `1 × 1` matrices with the two fine operators `0` and `1`. -/
example :
    let I : Matrix (Fin 1) (Fin 1) ℂ := 1
    let F₁ := ChamberDirac.terminalFineMaps 0 (I * I) (I * I) 1
    let F₂ := ChamberDirac.terminalFineMaps I (I * I) (I * I) 1
    ‖ChamberDirac.terminalCoarseMaps 0 (I * I) (I * I) 1 -
        ChamberDirac.terminalCoarseMaps I (I * I) (I * I) 1‖ ≤
      1 ^ 2 * (2 * max ‖F₁⁻¹‖ ‖F₂⁻¹‖ * ‖I - I‖ + max ‖F₁⁻¹‖ ‖F₂⁻¹‖ ^ 2 * ‖F₁ - F₂‖) := by
  intro I F₁ F₂
  have hu : ∀ c : ℂ, c ≠ 0 → IsUnit (c • I) := fun c hc ↦
    (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, pow_one]
      exact isUnit_iff_ne_zero.2 hc)
  have h0 : F₁ = (1 : ℂ) • I := by simp [F₁, I, ChamberDirac.terminalFineMaps]
  have h1 : F₂ = (2 : ℂ) • I := by simp [F₂, I, ChamberDirac.terminalFineMaps, two_smul]
  exact ChamberDirac.l2_opNorm_terminalCoarseMaps_sub_le (fun Y ↦ by simp [I])
    (by change IsUnit F₁; rw [h0]; exact hu 1 one_ne_zero)
    (by change IsUnit F₂; rw [h1]; exact hu 2 two_ne_zero)
    (le_max_left _ _) (le_max_right _ _) l2_opNorm_one_le l2_opNorm_one_le le_rfl le_rfl le_rfl

namespace AffineSignedPerm.RGOperatorResolventWitness

/-- The coordinates of the two-site torus `ℤ/2` (a notation, not a definition). -/
local notation "p₂" =>
  AddMonoidHom.comp (Int.castAddHom (ZMod 2)) (Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0)

/-- Step 8 before the constants on the two-site torus: the block phases `1` and
`(1, -1)` (as `e^{iπ x}`), the same `U(1)` connection, `η = b = μ = 1`. -/
example : ‖coarseOperatorC p₂ (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 2 → ℝ) 0
        (fun _ : ZMod 2 ↦ ()) 1 1 1 (fun _ ↦ ((1 : Circle) : ℂ))
        (fun _ ↦ Circle.toUnits (1 : Circle)) -
      coarseOperatorC p₂ (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 2 → ℝ) 0
        (fun _ : ZMod 2 ↦ ()) 1 1 1 (fun _ ↦ ((1 : Circle) : ℂ))
        (fun x ↦ Circle.toUnits (Circle.exp (Real.pi * (x.val : ℝ))))‖ ≤
      12 * (1 : ℝ)⁻¹ ^ 2 * 2 := by
  refine l2_opNorm_coarseOperatorC_sub_le_twelve p₂ _ _ _ (fun _ ↦ isHermitian_zero) le_rfl
    (fun _ ↦ le_rfl) (fun r ↦ by simp) one_pos zero_le_one le_rfl one_pos le_rfl two_ne_zero
    (fun e ↦ by simp) _ _ _ _ zero_le_two (fun x ↦ ?_) (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [Circle.norm_coe, Circle.norm_coe]
  norm_num

/-- The accretivity of the blocked operator and its inverse bound at the same data. -/
example : ‖(blockedOperatorC p₂ (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 2 → ℝ) 0
      (fun _ : ZMod 2 ↦ ()) 1 1 1 (fun _ ↦ ((1 : Circle) : ℂ))
      (fun x ↦ Circle.toUnits (Circle.exp (Real.pi * (x.val : ℝ)))))⁻¹‖ ≤ 1⁻¹ :=
  (isUnit_and_l2_opNorm_inv_blockedOperatorC_le p₂ _ _ _ (fun _ ↦ isHermitian_zero) le_rfl
    (fun _ ↦ le_rfl) (fun r ↦ by simp) one_pos zero_le_one one_pos _ _).2

/-- The four-hop bound at the exponential link phases on the two-site torus: `γ = 1` (a Clifford
family in one direction), unit weights, `ρ = 1`, `η = μ = e = a = 1`, the link fields `0` and
`1`. -/
example : ‖(((1 : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC p₂ (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ (Circle.exp (1 * 1 * 0) : ℂ)) i +
          ((1 : ℝ) : ℂ) • 1) -
        (((1 : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC p₂ (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (fun _ ↦ (Circle.exp (1 * 1 * 1) : ℂ)) i +
          ((1 : ℝ) : ℂ) • 1)‖ ≤ 6 * (1 * 1) :=
  l2_opNorm_fineOperator_exp_sub_le p₂ _ _ _ (fun _ ↦ isHermitian_one)
    (fun a c ↦ by
      obtain rfl : a = c := Fin.ext (by have := a.isLt; have := c.isLt; omega)
      simp [one_add_one_eq_two])
    one_pos zero_le_one (fun _ ↦ 0) (fun _ ↦ 1) zero_le_one (fun _ ↦ by norm_num)
    (by norm_num) (by norm_num)

/-- Step 8's display with the four-hop bound discharged, on the two-site torus: `γ = 1`, zero
weights, `ρ = 1`, the link fields `0` and `1`, equal block phases, `η = b = μ = e = a = 1`. -/
example : ‖coarseOperatorC p₂ (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 2 → ℝ) 1
        (fun _ : ZMod 2 ↦ ()) 1 1 1 (fun _ ↦ (Circle.exp (1 * 1 * 0) : ℂ))
        (fun _ ↦ Circle.toUnits (1 : Circle)) -
      coarseOperatorC p₂ (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 2 → ℝ) 1
        (fun _ : ZMod 2 ↦ ()) 1 1 1 (fun _ ↦ (Circle.exp (1 * 1 * 1) : ℂ))
        (fun _ ↦ Circle.toUnits (1 : Circle))‖ ≤ 12 * (1 : ℝ)⁻¹ ^ 2 * (1 * 1) :=
  l2_opNorm_coarseOperatorC_exp_sub_le_twelve p₂ _ _ _ (fun _ ↦ isHermitian_one)
    (fun a c ↦ by
      obtain rfl : a = c := Fin.ext (by have := a.isLt; have := c.isLt; omega)
      simp [one_add_one_eq_two])
    zero_le_one le_rfl (fun _ ↦ le_rfl) (fun r ↦ by simp) (by norm_num) one_pos zero_le_one
    le_rfl one_pos le_rfl two_ne_zero (fun e ↦ by simp) (fun _ ↦ 0) (fun _ ↦ 1) zero_le_one
    zero_le_one (fun _ ↦ by norm_num) _ _ (fun _ ↦ by norm_num)

/-- The block-phase clause at `η = 2`, `e = 1`, the angles `1` and `0` and `a = 4/3`. -/
example : ‖(Circle.exp (1 * 2 * 1) : ℂ) - Circle.exp (1 * 2 * 0)‖ ≤ 3 / 2 * (1 * (4 / 3)) :=
  norm_exp_sub_exp_le_of_pathLength two_pos zero_le_one (by norm_num)

/-- Step 8's display at the phases of the definition on the two-site torus: `γ = 1`, zero
weights, `ρ = 1`, `L = 1`, depth zero (`η = 1`), the integer lift `x ↦ x.val`, the link fields
`0` and `1`, `b = μ = e = a = 1`. -/
example : ‖coarseOperatorC p₂ (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 2 → ℝ) 1
        (fun _ : ZMod 2 ↦ ()) 1 1 1
        (fun c ↦ (Circle.exp (1 * 1 *
          (fun _ : LatticeGauge.LatticeLink (ZMod 2) (Fin 1) ↦ (0 : ℝ))
            (LatticeGauge.LatticeLink.equivCubicalCell.symm c)) : ℂ))
        (fun x ↦ Circle.toUnits (Circle.exp (1 * 1 *
          LatticeGauge.Abelian.nestedContourSumₗ p₂ 1 0 (fun _ ↦ (x.val : ℤ)) fun _ ↦ 0))) -
      coarseOperatorC p₂ (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0 : Fin 2 → ℝ) 1
        (fun _ : ZMod 2 ↦ ()) 1 1 1
        (fun c ↦ (Circle.exp (1 * 1 *
          (fun _ : LatticeGauge.LatticeLink (ZMod 2) (Fin 1) ↦ (1 : ℝ))
            (LatticeGauge.LatticeLink.equivCubicalCell.symm c)) : ℂ))
        (fun x ↦ Circle.toUnits (Circle.exp (1 * 1 *
          LatticeGauge.Abelian.nestedContourSumₗ p₂ 1 0 (fun _ ↦ (x.val : ℤ)) fun _ ↦ 1)))‖ ≤
      12 * (1 : ℝ)⁻¹ ^ 2 * (1 * 1) :=
  l2_opNorm_coarseOperatorC_nestedPhase_sub_le_twelve p₂ _ _ _ (by norm_num)
    (fun _ ↦ isHermitian_one)
    (fun a c ↦ by
      obtain rfl : a = c := Fin.ext (by have := a.isLt; have := c.isLt; omega)
      simp [one_add_one_eq_two])
    zero_le_one le_rfl (fun _ ↦ le_rfl) (fun r ↦ by simp) (by norm_num) odd_one (by simp)
    zero_le_one le_rfl one_pos le_rfl two_ne_zero (fun e ↦ by simp) (fun x _ ↦ (x.val : ℤ))
    (fun _ ↦ 0) (fun _ ↦ 1) zero_le_one zero_le_one (fun _ ↦ by norm_num)

end AffineSignedPerm.RGOperatorResolventWitness

/-- The conclusion of Step 10 at `e_⋆ = 1/2^{8}`, `ε = 0`, `c_⋆ = 4`, `L^{k_⋆} = 2`,
`𝖤 = 1`, `β = 1`, `ρ c_b⁻¹ = 1/96`, `ϖ μ̄(𝒢ᶜ) = 0`. -/
example : (4 : ℝ) / 4 ≤ 2 * 1 * 1 ∧ (0 : ℝ) < 1 :=
  AbelianGauge.pos_of_stepTen_display (ρcb := 1 / 96) (e := 1 / 2 ^ 8) (ε := 0) (ϖμ := 0)
    two_pos zero_le_one (by norm_num)
    (by rw [zero_div, Real.rpow_zero]; norm_num)
    (by
      rw [mul_zero, sub_zero, show (5 / 4 : ℝ) = (5 : ℕ) / 4 by norm_num]
      calc ((1 : ℝ) / 2 ^ 8) ^ ((5 : ℕ) / 4 : ℝ) ≤ ((1 : ℝ) / 2 ^ 8) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ 1 / 8 := by norm_num)
    (by norm_num) (by norm_num)
    (by
      rw [mul_zero, sub_zero]
      have : 0 ≤ ((1 : ℝ) / 2 ^ 8) ^ (5 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
      linarith)

/-! ### Axiom guards -/

/-- info: 'Matrix.one_sub_norm_pow_card_le_norm_det_one_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_norm_pow_card_le_norm_det_one_add

/-- info: 'Matrix.one_sub_card_mul_norm_le_norm_det_one_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_card_mul_norm_le_norm_det_one_add

/-- info: 'Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le

/-- info: 'ChamberDirac.l2_opNorm_terminalCoarseMaps_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.l2_opNorm_terminalCoarseMaps_sub_le

/-- info: 'AffineSignedPerm.card_filter_fst_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.card_filter_fst_eq

/-- info: 'AffineSignedPerm.blockAverageUnits_mul_clusterAverage'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.blockAverageUnits_mul_clusterAverage

/-- info: 'AffineSignedPerm.clusterLift_mul_blockLiftUnits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.clusterLift_mul_blockLiftUnits

/-- info: 'AffineSignedPerm.clusterLift_mul_blockMeanUnits_mul_clusterAverage'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.clusterLift_mul_blockMeanUnits_mul_clusterAverage

/-- info: 'AffineSignedPerm.coarseOperatorC_eq_cluster'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.coarseOperatorC_eq_cluster

/-- info: 'AffineSignedPerm.mul_sum_norm_sq_le_re_dotProduct_blockedOperatorC'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.mul_sum_norm_sq_le_re_dotProduct_blockedOperatorC

/-- info: 'AffineSignedPerm.isUnit_and_l2_opNorm_inv_blockedOperatorC_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.isUnit_and_l2_opNorm_inv_blockedOperatorC_le

/-- info: 'AffineSignedPerm.l2_opNorm_coarseOperatorC_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.l2_opNorm_coarseOperatorC_sub_le

/-- info: 'AffineSignedPerm.l2_opNorm_coarseOperatorC_sub_le_twelve'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.l2_opNorm_coarseOperatorC_sub_le_twelve

/-- info: 'AbelianGauge.half_le_of_stepEight'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.half_le_of_stepEight

/-- info: 'AffineSignedPerm.l2_opNorm_fineOperator_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.l2_opNorm_fineOperator_sub_le

/-- info: 'AffineSignedPerm.l2_opNorm_fineOperator_exp_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.l2_opNorm_fineOperator_exp_sub_le

/-- info: 'AffineSignedPerm.l2_opNorm_coarseOperatorC_exp_sub_le_twelve'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.l2_opNorm_coarseOperatorC_exp_sub_le_twelve

/-- info: 'AffineSignedPerm.norm_exp_sub_exp_le_of_pathLength'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.norm_exp_sub_exp_le_of_pathLength

/-- info: 'AffineSignedPerm.l2_opNorm_coarseOperatorC_nestedPhase_sub_le_twelve'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.l2_opNorm_coarseOperatorC_nestedPhase_sub_le_twelve

/-- info: 'AbelianGauge.pos_of_stepTen_display'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pos_of_stepTen_display
