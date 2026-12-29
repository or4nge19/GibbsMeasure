/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellParity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelZeroMatch

/-!
# The column chain of the first coarse derivative at the marked connections of the stop

QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-first, first line
(l.17471–17474), with the column sums of eq:interacting-operator-majorants (l.17361–17364), for the
coarse kernel `K(t) = D_*(𝒜 + 𝒞(t)) - D₀` of eq:interacting-tree-interaction (l.18499–18506) along
a mark `t_c` of `𝒞(t) = ∑_c t_c ĉ_c`: the premise `hcol₁` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at the stop's chamber data. The
print's route (l.17421, l.17431–17434): the domain is invariant under sign reversal and the barred
maps are `𝖢⁻¹ H_*(-A) 𝖢` with `𝖢` a signed component permutation. Here at the coarse operator:
`D_*(-A) = (1 ⊗ 𝖢) D_*(A)ᵀ (1 ⊗ 𝖢⁻¹)` at the antiperiodic seam
(`coarseOperatorC_neg_mul_add_chamberSeamField`), so the transposed derivative at `t` is the
conjugated derivative at `-t`, and the columns at `t` are the rows at `-t`
(`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le`, the polydisc is symmetric).

* `Matrix.blockMajorant_one_kronecker_mul_mul_one_kronecker_le`: a conjugation by site-diagonal
  spin matrices with row sums at most one does not increase the block majorant.
* `AbelianGauge.hasDerivAt_apply_of_hasDerivAt_barredRows`: the entries of a matrix curve from
  the derivative of its kernel on the barred rows.
* `AbelianGauge.transpose_eq_conj_neg_of_hasDerivAt_barredRows`: the transposed derivative of a
  curve conjugate to the transpose of a reversed curve.
* `AbelianGauge.blockMajorant_le_of_barredRows`: the block majorant from the barred row sums.
* `AbelianGauge.coarseOperatorC_neg_sum_mark_add_chamberSeamField`: the charge conjugation of the
  coarse operator at the reversed marks on the seam.
* `AbelianGauge.coarseOperatorC_neg_sum_mark_add_of_inv`: the same over two bases with inverse
  phases (a real base and its reversal).
* `AbelianGauge.exists_chargeConj_chamberGamma_rows_le_one`: the charge conjugation of the chamber
  spins with rows of norm at most one.
* `AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base`:
  the derivative of the coarse kernel of the stop along a mark at a real base with its row and
  column chains, a REDUCTION on the base bounds at the base and at its reversal.
* `AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le`: the
  same at the seam.
* `AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_cols_witness`: the
  hypotheses together at a nonzero probe field.

## References

* QED3.tex 31a47c5: l.17361–17364, l.17421, l.17431–17434, l.17471–17474, l.18499–18506.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Kronecker

universe u

namespace Matrix

/-- **A spin conjugation does not increase the block majorant** (QED3.tex 31a47c5 l.17431–17434,
"`𝖢` a signed component permutation ..., so the same estimates apply"): for blocks read off the
site and spin matrices `V`, `V'` with row sums at most one,
`|(1 ⊗ V) M (1 ⊗ V')|(y, y') ≤ |M|(y, y')`. -/
theorem blockMajorant_one_kronecker_mul_mul_one_kronecker_le {Z Z' Y t : Type*} [Fintype Z]
    [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype t] [Finite Y] [DecidableEq Y]
    (p : Z × t → Y) (q : Z' × t → Y) (hp : ∀ a b : Z × t, a.1 = b.1 → p a = p b)
    (hq : ∀ a b : Z' × t, a.1 = b.1 → q a = q b) (V V' : Matrix t t ℂ)
    (hV : ∀ i, ∑ j, ‖V i j‖ ≤ 1) (hV' : ∀ i, ∑ j, ‖V' i j‖ ≤ 1)
    (M : Matrix (Z × t) (Z' × t) ℂ) (y y' : Y) :
    blockMajorant p q (((1 : Matrix Z Z ℂ) ⊗ₖ V) * M * ((1 : Matrix Z' Z' ℂ) ⊗ₖ V')) y y' ≤
      blockMajorant p q M y y' := by
  have := Fintype.ofFinite Y
  have h2 : ∀ y₂, blockMajorant p q (((1 : Matrix Z Z ℂ) ⊗ₖ V) * M) y y₂ ≤
      blockMajorant p q M y y₂ := fun y₂ ↦ by
    refine (blockMajorant_mul_le p p q _ M y y₂).trans ?_
    calc ∑ y₁, blockMajorant p p ((1 : Matrix Z Z ℂ) ⊗ₖ V) y y₁ * blockMajorant p q M y₁ y₂
        ≤ ∑ y₁, (if y = y₁ then 1 else 0) * blockMajorant p q M y₁ y₂ :=
          sum_le_sum fun y₁ _ ↦ mul_le_mul_of_nonneg_right
            (blockMajorant_one_kronecker_le p hp V hV y y₁) (blockMajorant_nonneg _ _ _ _ _)
      _ = blockMajorant p q M y y₂ := by simp
  calc blockMajorant p q (((1 : Matrix Z Z ℂ) ⊗ₖ V) * M * ((1 : Matrix Z' Z' ℂ) ⊗ₖ V')) y y'
      ≤ ∑ y₂, blockMajorant p q (((1 : Matrix Z Z ℂ) ⊗ₖ V) * M) y y₂ *
          blockMajorant q q ((1 : Matrix Z' Z' ℂ) ⊗ₖ V') y₂ y' :=
        blockMajorant_mul_le p q q _ _ y y'
    _ ≤ ∑ y₂, blockMajorant p q (((1 : Matrix Z Z ℂ) ⊗ₖ V) * M) y y₂ *
          (if y₂ = y' then 1 else 0) :=
        sum_le_sum fun y₂ _ ↦ mul_le_mul_of_nonneg_left
          (blockMajorant_one_kronecker_le q hq V' hV' y₂ y') (blockMajorant_nonneg _ _ _ _ _)
    _ = blockMajorant p q (((1 : Matrix Z Z ℂ) ⊗ₖ V) * M) y y' := by simp
    _ ≤ blockMajorant p q M y y' := h2 y'

end Matrix

namespace AbelianGauge

/-- **The entries of a matrix curve from its kernel on the barred rows** (the coarse quadratic
term `-⟨Ψ̄, K Ψ⟩`, QED3.tex 31a47c5 l.18499–18504): if the kernel `K̂ j j' = F(k, k')` at
`j = (k, 1)`, `j' = (k', 0)` (zero elsewhere) has the derivative the kernel of `K` at `x`, then
every entry `F(k, k')` has the derivative `K(k, k')` at `x`. -/
theorem hasDerivAt_apply_of_hasDerivAt_barredRows {κ : Type*} (F : ℂ → Matrix κ κ ℂ)
    (K : Matrix κ κ ℂ) {x : ℂ}
    (hF : ∀ j j' : κ ×ₗ Fin 2, HasDerivAt (fun w ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      F w (ofLex j).1 (ofLex j').1 else 0)
      (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K (ofLex j).1 (ofLex j').1 else 0) x)
    (k k' : κ) : HasDerivAt (fun w ↦ F w k k') (K k k') x := by
  have hc : (ofLex (toLex (k, (1 : Fin 2)))).2 = 1 ∧ (ofLex (toLex (k', (0 : Fin 2)))).2 = 0 :=
    ⟨rfl, rfl⟩
  have h := hF (toLex (k, 1)) (toLex (k', 0))
  rw [ite_eq_left hc] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ (ite_eq_left hc).symm)

/-- **The transposed derivative of a curve conjugate to a reversed curve** (QED3.tex 31a47c5
l.17431–17434 at the coarse operator): if `g(-u) = W f(u)ᵀ W'` for every `u`, `W' W = 1`, and the
kernels on the barred rows of `f - D₀` at `x` and of `g - D₀'` at `-x` have the derivatives the
kernels of `K` and `K'`, then `Kᵀ = W' (-K') W`. -/
theorem transpose_eq_conj_neg_of_hasDerivAt_barredRows {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f g : ℂ → Matrix κ κ ℂ) (W W' D₀ D₀' K K' : Matrix κ κ ℂ) {x x' : ℂ} (hx : x' = -x)
    (hW : W' * W = 1) (hgf : ∀ u, g (-u) = W * (f u)ᵀ * W')
    (hf : ∀ j j' : κ ×ₗ Fin 2, HasDerivAt (fun w ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (f w - D₀) (ofLex j).1 (ofLex j').1 else 0)
      (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K (ofLex j).1 (ofLex j').1 else 0) x)
    (hg : ∀ j j' : κ ×ₗ Fin 2, HasDerivAt (fun w ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (g w - D₀') (ofLex j).1 (ofLex j').1 else 0)
      (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K' (ofLex j).1 (ofLex j').1 else 0) x') :
    Kᵀ = W' * (-K') * W := by
  subst hx
  have hfg : ∀ u, f u = (W' * g (-u) * W)ᵀ := fun u ↦ by
    rw [hgf u, Matrix.mul_assoc W' _ W, Matrix.mul_assoc (W * _) W' W, hW, Matrix.mul_one,
      ← Matrix.mul_assoc, hW, Matrix.one_mul, transpose_transpose]
  have hg' : ∀ a b, HasDerivAt (fun u ↦ (g (-u) - D₀') a b) (-K' a b) x := fun a b ↦ by
    have h := (hasDerivAt_apply_of_hasDerivAt_barredRows (fun w ↦ g w - D₀') K' hg a b).comp
      (x := x) (hasDerivAt_neg (x := x))
    rw [mul_neg_one] at h
    exact h
  ext k' k
  have hsum : HasDerivAt (fun u ↦ (W' * (g (-u) - D₀') * W) k' k) ((W' * (-K') * W) k' k) x := by
    simp only [Matrix.mul_apply, Matrix.neg_apply]
    exact HasDerivAt.fun_sum fun b _ ↦ (HasDerivAt.fun_sum fun a _ ↦
      (hg' a b).const_mul (W' k' a)).mul_const (W b k)
  have h2 : HasDerivAt (fun u ↦ (f u - D₀) k k') ((W' * (-K') * W) k' k) x := by
    refine (hsum.add_const ((W' * D₀' * W) k' k - D₀ k k')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)
    change (f u - D₀) k k' = (W' * (g (-u) - D₀') * W) k' k + ((W' * D₀' * W) k' k - D₀ k k')
    rw [Matrix.sub_apply, hfg u, transpose_apply, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_apply]
    ring
  rw [transpose_apply]
  exact (hasDerivAt_apply_of_hasDerivAt_barredRows (fun w ↦ f w - D₀) K hf k k').unique h2

/-- **The block majorant from the row sums of the kernel on the barred rows** (the coarse
quadratic term, QED3.tex 31a47c5 l.18499–18504; the block majorant, l.17359–17360): if every
barred row `j` at the site `y` has its sum over the generators at `y'` at most `c`, then
`|M|(y, y') ≤ c` (the converse of `sum_norm_barredRows_apply_le_blockMajorant`). -/
theorem blockMajorant_le_of_barredRows {κ Y : Type*} [Fintype κ] [DecidableEq Y] (π : κ → Y)
    (M : Matrix κ κ ℂ) {y y' : Y} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j : κ ×ₗ Fin 2, π (ofLex j).1 = y →
      ∑ j' ∈ univ.filter (fun j' : κ ×ₗ Fin 2 ↦ π (ofLex j').1 = y'),
        ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then M (ofLex j).1 (ofLex j').1 else 0‖ ≤ c) :
    blockMajorant π π M y y' ≤ c := by
  classical
  have hsplit : ∀ f : κ ×ₗ Fin 2 → ℝ,
      ∑ j' ∈ univ.filter (fun j' : κ ×ₗ Fin 2 ↦ π (ofLex j').1 = y'), f j' =
        ∑ k' ∈ univ.filter (fun k' ↦ π k' = y'), (f (toLex (k', 0)) + f (toLex (k', 1))) := by
    intro f
    rw [sum_filter, sum_filter, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases hk : π k = y' <;> simp [hk]
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  refine blockMajorant_le hc fun a ha ↦ ?_
  refine le_trans (le_of_eq ?_) (h (toLex (a, 1)) ha)
  rw [hsplit]
  refine sum_congr rfl fun k' _ ↦ ?_
  have e1 : (if (ofLex (toLex (a, (1 : Fin 2)))).2 = 1 ∧ (ofLex (toLex (k', (0 : Fin 2)))).2 = 0
      then M (ofLex (toLex (a, (1 : Fin 2)))).1 (ofLex (toLex (k', (0 : Fin 2)))).1 else 0) =
      M a k' := ite_eq_left ⟨rfl, rfl⟩
  have e2 : (if (ofLex (toLex (a, (1 : Fin 2)))).2 = 1 ∧ (ofLex (toLex (k', (1 : Fin 2)))).2 = 0
      then M (ofLex (toLex (a, (1 : Fin 2)))).1 (ofLex (toLex (k', (1 : Fin 2)))).1 else 0) =
      0 := ite_eq_right fun hh ↦ h10 hh.2
  rw [e1, e2, norm_zero, add_zero]

/-- **The charge conjugation of the coarse operator at the reversed marks on the seam** (QED3.tex
31a47c5 l.17421 and l.17431–17434, the sign reversal `𝒞(t) ↦ 𝒞(-t)` at the background `A_χ` of a
character with `χ² = 1`): for real copies `ĉ_c`, a charge conjugation `V` (`V V' = 1`,
`V (-γ_νᵀ) V' = γ_ν`) and balanced weights,
`D(∑_c (-τ_c) ĉ_c + A_χ) = (1 ⊗ V) D(∑_c τ_c ĉ_c + A_χ)ᵀ (1 ⊗ V')` for every complex `τ`
(`coarseOperatorC_neg_mul_add_chamberSeamField` at the probe `∑_c τ_c ĉ_c`). -/
theorem coarseOperatorC_neg_sum_mark_add_chamberSeamField {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ)
    {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν)
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) (τ : σ → ℂ) :
    coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
        (chamberSitePhase L k q (∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)) =
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V) *
        (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
          (chamberSitePhase L k q (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))ᵀ *
        ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V') := by
  have hn : (fun l ↦ -1 * (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ))) l) =
      ∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) := by
    funext l
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_one_mul]
  have hp : (fun l ↦ 1 * (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ))) l) =
      ∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) := by
    funext l
    rw [one_mul]
  have key := coarseOperatorC_neg_mul_add_chamberSeamField γ w ρ L k hT μ q αχ
    (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ))) hw hV hγV hχ 1
  rw [hn, hp] at key
  exact key

/-- **The charge conjugation of the coarse operator at the probes `±τ` over two bases with inverse
phases** (QED3.tex 31a47c5 l.15901–15906, l.17431–17434, the charge conjugation `B ↦ -B` at a
general base): if the link field and the block phases of `A₀'` are the inverses of those of `A₀`
(at the seam `A₀' = A₀ = A_χ` for `χ² = 1`, at a real base `A₀' = -A₀`), then for spin data with a
charge conjugation `V` and balanced weights,
`D(∑_c (-τ_c) ĉ_c + A₀') = (1 ⊗ V) D(∑_c τ_c ĉ_c + A₀)ᵀ (1 ⊗ V')` for every complex `τ`.
Proof: the phases of `∑_c (-τ_c) ĉ_c + A₀'` are the inverses of those of `∑_c τ_c ĉ_c + A₀`
(`linkPhaseC_add`, `linkPhaseC_neg`, `chamberSitePhase_add`, `chamberSitePhase_neg`) and
`coarseOperatorC_inv_eq`. -/
theorem coarseOperatorC_neg_sum_mark_add_of_inv {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ)
    {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N') (μ q : ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (A₀ A₀' : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hz : linkPhaseC q A₀' = (linkPhaseC q A₀)⁻¹)
    (hψ : chamberSitePhase L k q A₀' = (chamberSitePhase L k q A₀)⁻¹)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) (τ : σ → ℂ) :
    coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) + A₀'))
        (chamberSitePhase L k q (∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) + A₀')) =
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V) *
        (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) + A₀))
          (chamberSitePhase L k q (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) + A₀)))ᵀ *
        ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V') := by
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hN : ∀ e, #{v : (Fin 3 → ZMod T) × SignedPerm (Fin (2 + 1)) |
      torusBlockIndex (L ^ k) N' (siteCast hT v.1) = e} =
        (L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin (2 + 1))) := fun e ↦
    card_filter_chamber_eq (n := 2)
      (fun x : Fin 3 → ZMod T ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
      (card_filter_torusBlockIndex_siteCast (L ^ k) hT) e
  have hN0 : (L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin (2 + 1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (NeZero.ne L))) Fintype.card_ne_zero
  have hn : ∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) = -∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) := by
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  have hzs : linkPhaseC q (∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) + A₀') =
      (linkPhaseC q (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) + A₀))⁻¹ := by
    rw [linkPhaseC_add, linkPhaseC_add, hn, linkPhaseC_neg, hz, mul_inv]
  have hψs : chamberSitePhase L k q (∑ c, (-τ) c • (fun l ↦ (ĉ c l : ℂ)) + A₀') =
      (chamberSitePhase L k q (∑ c, τ c • (fun l ↦ (ĉ c l : ℂ)) + A₀))⁻¹ := by
    rw [chamberSitePhase_add, chamberSitePhase_add, hn, chamberSitePhase_neg, hψ, mul_inv]
  rw [hzs, hψs]
  exact coarseOperatorC_inv_eq (n := 2) (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ hw _ _ hη hV hγV hN0 hN

/-- **The charge conjugation of the chamber spins with rows of norm at most one** (QED3.tex
31a47c5 l.1124, `𝖢 = iγ₂`; `chamberChargeConj_spec`): there is `V` with `V (-V) = (-V) V = 1`,
`V (-γ_νᵀ) (-V) = γ_ν` at the chamber spin matrices, and the rows of `V` and of `-V` have norm
one. -/
theorem exists_chargeConj_chamberGamma_rows_le_one :
    ∃ V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, V * -V = 1 ∧ -V * V = 1 ∧
      (∀ ν, V * (-(chamberGamma ν)ᵀ) * -V = chamberGamma ν) ∧ (∀ i, ∑ j, ‖V i j‖ ≤ 1) ∧
      ∀ i, ∑ j, ‖(-V) i j‖ ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, -⟩ := chamberChargeConj_spec
  have hI : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have hV : ∀ i, ∑ j, ‖(fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) i j‖ ≤ 1 := fun i ↦
    (sum_norm_fromBlocks_smul_pauli_one_apply Complex.norm_I hI i).le
  refine ⟨fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1), h1,
    by rw [neg_mul, h2, neg_neg], fun ν ↦ h3 ν, hV, fun i ↦ ?_⟩
  simpa only [Matrix.neg_apply, norm_neg] using hV i

/-- **The coarse kernel of the stop along a mark at a real base: its derivative with the row chain
and the column chain of eq:interacting-coarse-first, a REDUCTION on the base** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-coarse-first first line, l.17471–17474, with the
column sums of eq:interacting-operator-majorants, l.17361–17364, at `K(t) = D_*(A₀ + 𝒞(t)) - D₀`
with a real base `A₀` of `𝒲`, l.17416–17422, eq:interacting-tree-interaction l.18499–18506, along
the mark `t_c` of `𝒞(t) = ∑_c t_c ĉ_c`, at every `t` of `𝔻(t_x^+)`, l.17919–17935; the barred
side by the charge conjugation of l.17431–17434). PREMISES, named first: `‖F_k(A₀)⁻¹‖_a ≤ 𝒮` and
`‖F_k(A₀')⁻¹‖_a ≤ 𝒮` in the weight `e^{a d}`, `0 ≤ a ≤ 1`, `𝒮 ≥ 1`, at the base `A₀` and at a
real base `A₀'` whose link field and block phases are the inverses of those of `A₀` (at the seam
`A₀' = A₀`, at the photon base the photon base of the reversed field). WEAKER THAN THE PRINT, said
first: as `exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base` (the decay
`E = e^{-a d}` with `226 (3𝒮)²`; `ε_c = L^k |q| M_c`; the set `P_c` a hypothesis on the copy).
Conclusion: `hK`, `hrow₁` and the column chain `hcol₁`: a column of the derivative summed over a
coarse block `y` is at most `226 (3𝒮)² ε_c ∑_{z ∈ P_c} E(y, z) E(z, y')`, `y'` the site of the
column. The columns at `t` are the rows at `-t` over `A₀'`: `K₁ᵀ = (1 ⊗ 𝖢⁻¹)(-K₁')(1 ⊗ 𝖢)`
(`coarseOperatorC_neg_sum_mark_add_of_inv`). -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hA₀ : ∀ l, (A₀ l).im = 0) (A₀' : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hA₀' : ∀ l, (A₀' l).im = 0) (hz : linkPhaseC q A₀' = (linkPhaseC q A₀)⁻¹)
    (hψ : chamberSitePhase L k q A₀' = (chamberSitePhase L k q A₀)⁻¹)
    {σ : Type*} [Fintype σ] [DecidableEq σ]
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
    (hS' : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q A₀')
        (chamberSitePhase L k q A₀'))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)))
    (c : σ) (Mc : ℝ) (hMc : ∀ l, |ĉ c l| ≤ Mc) (P : Finset (Fin 3 → ZMod N'))
    (hP : ∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P)
    (D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) :
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀))
              (chamberSitePhase L k q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                A₀)) - D₀)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t c)) ∧
        (∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(a * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
              Real.exp (-(a * (ZMod.torusSupDist z y' : ℝ)))) ∧
        ∀ (j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y : Fin 3 → ZMod N'),
          ∑ j ∈ univ.filter
              (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(a * (ZMod.torusSupDist y z : ℝ))) *
              Real.exp (-(a * (ZMod.torusSupDist z (ofLex j').1.1 : ℝ))) := by
  obtain ⟨K₁, hK, hrow⟩ :=
    exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base hρ hρ1 L hLo hL k hk
      N' hμm0 hμm q A₀ hA₀ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 h𝒮 hS hcond t ht c Mc hMc P hP
      D₀
  have ht' : -t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) :=
    Set.mem_univ_pi.2 fun c' ↦ by
      rw [Pi.neg_apply, mem_ball_zero_iff, norm_neg]
      exact mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht c')
  obtain ⟨K₁', hK', hrow'⟩ :=
    exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base hρ hρ1 L hLo hL k hk
      N' hμm0 hμm q A₀' hA₀' ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 h𝒮 hS' hcond (-t) ht' c Mc
      hMc P hP 0
  obtain ⟨V, hVV, hV'V, hγV, hV1, hV'1⟩ := exists_chargeConj_chamberGamma_rows_le_one
  have hW : ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ (-V)) *
      ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV'V, one_kronecker_one]
  have hT := transpose_eq_conj_neg_of_hasDerivAt_barredRows _ _
    ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ V)
    ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ (-V)) D₀ 0 K₁ K₁'
    (Pi.neg_apply t c) hW (fun w ↦ by
      simp only [Function.update_neg]
      exact coarseOperatorC_neg_sum_mark_add_of_inv chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ L k
        (T := L ^ k * N') (N' := N') rfl μ q ĉ A₀ A₀' hz hψ sum_smul_bondDirection_standard hVV
        hγV (Function.update t c w)) hK hK'
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc ⟨0, 0⟩)
  refine ⟨K₁, hK, hrow, fun j' y ↦ ?_⟩
  have hb := sum_norm_barredRows_apply_le_blockMajorant_transpose
    (Prod.fst : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → Fin 3 → ZMod N') K₁ j' y
  rw [hT] at hb
  refine hb.trans ((Matrix.blockMajorant_one_kronecker_mul_mul_one_kronecker_le Prod.fst
    Prod.fst (fun _ _ hab ↦ hab) (fun _ _ hab ↦ hab) (-V) V hV'1 hV1 (-K₁') _ _).trans ?_)
  rw [blockMajorant_neg]
  refine (blockMajorant_le_of_barredRows Prod.fst K₁' (y := (ofLex j').1.1) (y' := y)
    (c := 226 * (3 * 𝒮) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
      Real.exp (-(a * (ZMod.torusSupDist (ofLex j').1.1 z : ℝ))) *
        Real.exp (-(a * (ZMod.torusSupDist z y : ℝ))))
    (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hMc0))
      (sum_nonneg fun _ _ ↦ by positivity)) fun j hj ↦ ?_).trans_eq ?_
  · have hr := hrow' j y
    rw [hj] at hr
    exact hr
  · congr 1
    exact sum_congr rfl fun z _ ↦ by
      rw [ZMod.torusSupDist_comm (ofLex j').1.1 z, ZMod.torusSupDist_comm z y]
      exact mul_comm _ _

/-- **The coarse kernel of the stop along a mark: its derivative with the row chain and the column
chain of eq:interacting-coarse-first, the inputs discharged** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-coarse-first first line, l.17471–17474, with the
column sums of eq:interacting-operator-majorants, l.17361–17364, at
`K(t) = D_*(A_χ + 𝒞(t)) - D₀`, eq:interacting-tree-interaction l.18499–18506, along the mark `t_c`
of `𝒞(t) = ∑_c t_c ĉ_c`, at every `t` of `𝔻(t_x^+)`, l.17919–17935; the barred side by the sign
reversal of l.17421 and the charge conjugation of l.17431–17434). WEAKER THAN THE PRINT, said
first: as `exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le` (the base is the
seam; existential `C^F`, `γ^F` chosen after `ρ`; the decay `E = e^{-(γ^F/2) d}` with the constant
`226 (3𝒮)²`; `ε_c = L^k |q| M_c`; the set `P_c` with the print's defining property, l.17347–17349,
a hypothesis on the copy). For `0 < ρ ≤ 1` there are `C^F ≥ 1`, `0 < γ^F ≤ 1` with
`1 ≤ 𝒮 = C^F (24/γ^F)³` such that, under the hypotheses of that theorem, for every `t` of the
polydisc, mark `c`, bound `M_c`, set `P_c` and matrix `D₀`, the barred rows of
`D_*(A_χ + 𝒞(t)) - D₀` along `t_c` have at `t` the derivative of the barred rows of a matrix `K₁`
(the premise `hK`), a row of it summed over a coarse block `y'` is at most
`226 (3𝒮)² ε_c ∑_{z ∈ P_c} E(y, z) E(z, y')` (`hrow₁`) and a column of it summed over a coarse
block `y` is at most `226 (3𝒮)² ε_c ∑_{z ∈ P_c} E(y, z) E(z, y')`, `y'` the site of the column
(`hcol₁` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `C₁ = 226 (3𝒮)²`,
`γ = γ^F/2`, `Q_c = P_c`). The columns at `t` are the rows at `-t`:
`K₁ᵀ = (1 ⊗ 𝖢⁻¹)(-K₁')(1 ⊗ 𝖢)` with `K₁'` the derivative at `-t`.
The instance at the seam of
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base`. -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ (c : σ) (Mc : ℝ), (∀ l, |ĉ c l| ≤ Mc) → ∀ P : Finset (Fin 3 → ZMod N'),
      (∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P) →
      ∀ D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase L k q (∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) - D₀)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t c)) ∧
        (∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
              Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))) ∧
        ∀ (j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y : Fin 3 → ZMod N'),
          ∑ j ∈ univ.filter
              (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(γF / 2 * (ZMod.torusSupDist y z : ℝ))) *
              Real.exp (-(γF / 2 * (ZMod.torusSupDist z (ofLex j').1.1 : ℝ))) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ _
    ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond t ht c Mc hMc P hP D₀ ↦ ?_⟩
  have hS := (hT L hL k hk N' μ (hμm0.trans_le hμm).le hμ1 q hq).2
  have hA : ∀ l, ((chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q) l).im = 0 := fun l ↦ by
    simp only [chamberSeamField, Complex.ofReal_im]
  have hz := (linkPhaseC_chamberSeamField_inv (T := L ^ k * N') q
    (αχ := fun _ ↦ Real.pi / q) fun _ ↦ (cexp_I_mul_mul_pi_div hq).2).symm
  have hψ : chamberSitePhase L k q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q) =
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))⁻¹ := by
    rw [chamberSitePhase_chamberSeamField L k ⟨N', rfl⟩ q, inv_one]
  have hS' := hS
  exact exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base
    hρ.le hρ1 L hLo hL k hk N' hμm0 hμm q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q) hA
    (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q) hA hz hψ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ
    (by linarith) (by linarith) h𝒮 (by simpa only [siteCast_rfl] using hS)
    (by simpa only [siteCast_rfl] using hS') hcond t ht c Mc hMc P hP D₀

/-- **Witness at a nonzero probe field** for
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le`: at the data of
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_witness` (`ρ = 1`, `L = 3`, `k = 1`, every
side `N'`, one mark with the copy `ĉ = 1`, `P_c` all the unit blocks, `D₀ = 0`) every hypothesis
holds; so at every `t` of a polydisc of positive radius the kernel has its derivative along the mark
with the row chain and the column chain. -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_cols_witness (N' : ℕ) [NeZero N']
    [NeZero (3 ^ 1 * N')] :
    ∃ 𝒮 ≥ (1 : ℝ), ∃ γF > (0 : ℝ), ∃ q : ℝ, q ≠ 0 ∧ ∃ r > (0 : ℝ), ∀ t : Fin 1 → ℂ, ‖t‖ < r →
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x))
              ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
              (linkPhaseC q (∑ c', Function.update t 0 w c' •
                  (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
                chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase 3 1 q (∑ c', Function.update t 0 w c' •
                  (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
                chamberSeamField (3 ^ 1 * N') fun _ ↦ Real.pi / q)) - 0)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t 0)) ∧
        (∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((3 : ℝ) ^ 1 * |q| * 1) *
            ∑ z ∈ (univ : Finset (Fin 3 → ZMod N')),
              Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))) ∧
        ∀ (j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y : Fin 3 → ZMod N'),
          ∑ j ∈ univ.filter
              (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((3 : ℝ) ^ 1 * |q| * 1) *
            ∑ z ∈ (univ : Finset (Fin 3 → ZMod N')),
              Real.exp (-(γF / 2 * (ZMod.torusSupDist y z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z (ofLex j').1.1 : ℝ))) := by
  obtain ⟨CF, -, γF, hγF, -, h𝒮, H⟩ :=
    exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le.{0} (ρ := 1) one_pos
      le_rfl
  obtain ⟨es, hes0, hes1, hesh, hqe, hcond, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 N' (by norm_num) (μm := 1) one_pos h𝒮
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  refine ⟨responseScaleConst CF γF, h𝒮, γF, hγF, es, hes0.ne',
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), by positivity, fun t ht ↦ ?_⟩
  have htm : t ∈ Set.univ.pi fun _ : Fin 1 ↦
      Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ))) :=
    Set.mem_univ_pi.2 fun c ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm t c).trans_lt ht)
  exact H 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N' 1 1 one_pos le_rfl le_rfl es hes0.ne'
    (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
    (by norm_num) hqe hĉ hcond t htm 0 1 (fun _ ↦ by norm_num) univ
    (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) 0

end AbelianGauge

/-- info:
'Matrix.blockMajorant_one_kronecker_mul_mul_one_kronecker_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.blockMajorant_one_kronecker_mul_mul_one_kronecker_le

/-- info:
'AbelianGauge.hasDerivAt_apply_of_hasDerivAt_barredRows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.hasDerivAt_apply_of_hasDerivAt_barredRows

/-- info:
'AbelianGauge.transpose_eq_conj_neg_of_hasDerivAt_barredRows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.transpose_eq_conj_neg_of_hasDerivAt_barredRows

/-- info:
'AbelianGauge.blockMajorant_le_of_barredRows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockMajorant_le_of_barredRows

/-- info:
'AbelianGauge.coarseOperatorC_neg_sum_mark_add_chamberSeamField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.coarseOperatorC_neg_sum_mark_add_chamberSeamField

/-- info:
'AbelianGauge.exists_chargeConj_chamberGamma_rows_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeConj_chamberGamma_rows_le_one

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_cols_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_cols_witness

/-- info:
'AbelianGauge.coarseOperatorC_neg_sum_mark_add_of_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.coarseOperatorC_neg_sum_mark_add_of_inv

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base
