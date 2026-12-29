/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockAverage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection
public import GibbsMeasure.Model.ChamberDirac.BlockedDecay
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantDomain
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockCombesThomas
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryTrace

/-!
# The real covariance: block decay and the Gaussian covariance bounds

QED3.tex 31a47c5, the covariance at a real field (l.17727–17805). At a `U(1)` connection `u` and
averaging phases of modulus one, the fine operator `R = η⁻¹ ∑ᵢ Δᵢ(u) + μ` has real part at least
`μ`, the coarse operator `D_*` is invertible with `D_*⁻¹ = b⁻¹ + Q R⁻¹ Q♯`
(eq:interacting-coarse-covariance, l.17744–17747), and conjugating `R` by `e^ψ`, `ψ` a weight
that changes by at most `δ` along the external hops, costs at most
`η⁻¹ (e^δ - 1) (|w_{n+1}|/2) (|ρ| + 1)` (the print's `6 η⁻¹ (e^{ϑη} - 1) ≤ 6eϑ = μ/2`,
l.17760–17764). The Combes–Thomas localization then bounds the blocks of `Q R⁻¹ Q♯` between unit
blocks at coarse distance `d` by `c⁻¹ e^{ϑ} e^{-ϑ d}` (eq:interacting-real-covariance-decay,
l.17765–17778), and a component row or column of a block has sum at most `√|s|` times the block's
Hilbert-space norm, which with the lattice exponential sum gives the weighted row and column bounds
eq:interacting-Gaussian-covariance (l.17780–17805).

* `AffineSignedPerm.norm_star_dotProduct_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_le`:
  the localized pairing of `Q R⁻¹ Q♯` between two blocks, from a conjugated lower bound of `R`.
* `Matrix.sum_norm_apply_le_sqrt_card_mul_blockNorm`: the component rows and columns of a block
  have sum at most `√|s|` times its block norm.
* `AffineSignedPerm.mul_re_dotProduct_le_re_dotProduct_exp_conj_fineOperator_mulVec`: the
  conjugated lower bound of the fine operator at a `U(1)` connection.
* `EuclideanSpace.exists_lipschitz_weight_torusCoarse`: the weight `ϑ/a` times the fine distance
  to a block of `(ℤ/aN)^ι`.
* `AffineSignedPerm.blockNorm_inv_coarseOperatorC_le_of_circle`: the block decay of `D_*⁻¹`.
* `AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_of_circle`: `‖D_*⁻¹‖`, its
  weighted rows and its weighted columns.
* `AffineSignedPerm.blockNorm_inv_coarseOperatorC_le_realCovarianceDecay`,
  `AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance`: the two
  displays at the print's constants, with `η = a⁻¹`; witness at the printed data.

## References

* QED3.tex 31a47c5: l.17727–17805.
* J. M. Combes, L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle Schrödinger
  operators*, Comm. Math. Phys. 34 (1973), 251–270.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

/-! ### The localized pairing of `Q R⁻¹ Q♯` -/

/-- **Sums over the fine components of a block**: if every block of `β` has `N` sites, a function
of the block and the component sums over `V × s` to `N` times its sum over `B × s`. -/
theorem sum_blockIndex_eq_mul_sum {V B s : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    [Fintype s] (β : V → B) {N : ℕ} (hN : ∀ e, #{v | β v = e} = N)
    (F : B × s → ℝ) : ∑ z : V × s, F (β z.1, z.2) = N * ∑ x, F x := by
  classical
  rw [← Finset.sum_fiberwise' univ (fun z : V × s ↦ (β z.1, z.2)) F, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hc : #{z : V × s | (β z.1, z.2) = x} = N := by
    rw [← hN x.1, ← card_filter_fst β x.1 x.2]
    congr 1
  rw [sum_const, hc, nsmul_eq_mul]

/-- **`Q` on the left**: `(U Q)(v, α) = U(β v, α) φ(v) / N` for blocks of `N` sites. -/
theorem vecMul_blockAverageUnits_apply {V B s : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    [Fintype s] [DecidableEq s] (β : V → B) (φ : V → ℂˣ) {N : ℕ}
    (hN : ∀ e, #{v | β v = e} = N) (U : B × s → ℂ) (z : V × s) :
    (U ᵥ* blockAverageUnits (s := s) β φ) z = U (β z.1, z.2) * ((φ z.1 : ℂ) * (N : ℂ)⁻¹) := by
  simp only [vecMul, dotProduct]
  refine (Fintype.sum_eq_single (β z.1, z.2) fun x hx ↦ ?_).trans ?_
  · rw [blockAverageUnits_apply, ite_eq_right (fun h ↦ hx (Prod.ext h.1.symm h.2.symm)),
      mul_zero]
  · rw [blockAverageUnits_apply, ite_eq_left ⟨rfl, rfl⟩, hN]

/-- **The localized pairing of `Q R⁻¹ Q♯`** (QED3.tex 31a47c5 l.17765–17771: the conjugated `R`
with real part at least `c` has inverse of norm at most `c⁻¹`, "Apply it between `Q*` times unit
spinors at `y` and `y'` [...] Moving the weight across the scalar product"): for blocks of
`N ≠ 0` sites and phases of modulus one, if `e^a R e^{-a}` has real part at least `c > 0`, `a = 0`
on the block `e'` and `a ≥ D` on the block `e`, then for `g` on the block `e` and `f` on the block
`e'`, `|⟨g, Q R⁻¹ Q♯ f⟩| ≤ c⁻¹ e^{-D} ‖g‖ ‖f‖`. -/
theorem norm_star_dotProduct_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_le
    {V B s : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype s]
    [DecidableEq s] (β : V → B) {φ : V → ℂˣ} (hφ : ∀ v, ‖(φ v : ℂ)‖ = 1) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) {R : Matrix (V × s) (V × s) ℂ} (hR : IsUnit R) {c : ℝ}
    (hc : 0 < c) {a : V × s → ℝ}
    (hconj : ∀ v, c * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ
      ((diagonal (fun z ↦ (Real.exp (a z) : ℂ)) * R *
        diagonal (fun z ↦ (Real.exp (-a z) : ℂ))) *ᵥ v)))
    {e e' : B} {D : ℝ} (ha0 : ∀ z : V × s, β z.1 = e' → a z = 0)
    (haD : ∀ z : V × s, β z.1 = e → D ≤ a z) {g f : B × s → ℂ}
    (hg : ∀ x, g x ≠ 0 → x.1 = e) (hf : ∀ x, f x ≠ 0 → x.1 = e') :
    ‖star g ⬝ᵥ ((blockAverageUnits (s := s) β φ * R⁻¹ * blockLiftUnits (s := s) β φ) *ᵥ f)‖ ≤
      c⁻¹ * Real.exp (-D) * (√(∑ x, ‖g x‖ ^ 2) * √(∑ x, ‖f x‖ ^ 2)) := by
  set Q := blockAverageUnits (s := s) β φ with hQ
  set Q' := blockLiftUnits (s := s) β φ with hQ'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hgQ : ∀ z, (star g ᵥ* Q) z = star g (β z.1, z.2) * ((φ z.1 : ℂ) * (N : ℂ)⁻¹) :=
    vecMul_blockAverageUnits_apply β φ hN (star g)
  have hfQ : ∀ z, (Q' *ᵥ f) z = (((φ z.1)⁻¹ : ℂˣ) : ℂ) * f (β z.1, z.2) :=
    blockLiftUnits_mulVec_apply β φ f
  have hpair : star g ⬝ᵥ ((Q * R⁻¹ * Q') *ᵥ f) =
      star (star (star g ᵥ* Q)) ⬝ᵥ (R⁻¹ *ᵥ (Q' *ᵥ f)) := by
    rw [star_star, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hfs : ∀ z, (Q' *ᵥ f) z ≠ 0 → a z = 0 := fun z hz ↦ by
    rw [hfQ] at hz
    exact ha0 z (hf _ (right_ne_zero_of_mul hz))
  have hgs : ∀ z, star (star g ᵥ* Q) z ≠ 0 → D ≤ a z := fun z hz ↦ by
    rw [Pi.star_apply, star_ne_zero, hgQ] at hz
    have h1 := left_ne_zero_of_mul hz
    rw [Pi.star_apply, star_ne_zero] at h1
    exact haD z (hg _ h1)
  have key := norm_star_dotProduct_inv_mulVec_le_of_exp_conj hR hc hconj hfs hgs
  have hA0 : 0 ≤ ∑ x, ‖g x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgn : RCLike.re (star (star (star g ᵥ* Q)) ⬝ᵥ star (star g ᵥ* Q)) =
      (N : ℝ)⁻¹ * ∑ x, ‖g x‖ ^ 2 := by
    rw [re_star_dotProduct_self]
    have h1 : ∀ z : V × s, ‖star (star g ᵥ* Q) z‖ ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ‖g (β z.1, z.2)‖ ^ 2 := fun z ↦ by
      rw [Pi.star_apply, norm_star, hgQ, norm_mul, norm_mul, hφ, norm_inv, Complex.norm_natCast,
        Pi.star_apply, norm_star]
      ring
    rw [sum_congr rfl fun z _ ↦ h1 z, ← mul_sum,
      sum_blockIndex_eq_mul_sum β hN (fun x ↦ ‖g x‖ ^ 2), ← mul_assoc, sq,
      mul_assoc ((N : ℝ)⁻¹), inv_mul_cancel₀ hN', mul_one]
  have hfn : RCLike.re (star (Q' *ᵥ f) ⬝ᵥ (Q' *ᵥ f)) = (N : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    rw [re_star_dotProduct_self, ← sum_blockIndex_eq_mul_sum β hN (fun x ↦ ‖f x‖ ^ 2)]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [hfQ, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hφ, inv_one, one_mul]
  rw [hpair]
  refine key.trans (le_of_eq ?_)
  rw [hgn, hfn, ← Real.sqrt_mul (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hA0),
    ← Real.sqrt_mul hA0, mul_mul_mul_comm, inv_mul_cancel₀ hN', one_mul]

end AffineSignedPerm

namespace Matrix

/-- **The scalar part between two blocks**: for `g` on the block `e` and `f` on the block `e'`,
`|⟨g, (r • 1) f⟩|` is at most `‖r‖ ‖g‖ ‖f‖` if `e = e'`, and `0` otherwise. -/
theorem norm_star_dotProduct_smul_one_mulVec_le {B s : Type*} [Fintype B] [DecidableEq B]
    [Fintype s] [DecidableEq s] (r : ℂ) {e e' : B} {g f : B × s → ℂ}
    (hg : ∀ x, g x ≠ 0 → x.1 = e) (hf : ∀ x, f x ≠ 0 → x.1 = e') :
    ‖star g ⬝ᵥ ((r • (1 : Matrix (B × s) (B × s) ℂ)) *ᵥ f)‖ ≤
      (if e = e' then ‖r‖ else 0) * (√(∑ x, ‖g x‖ ^ 2) * √(∑ x, ‖f x‖ ^ 2)) := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, norm_mul]
  split_ifs with he
  · gcongr
    have h := norm_star_dotProduct_le g f
    rwa [re_star_dotProduct_self, re_star_dotProduct_self] at h
  · have h0 : star g ⬝ᵥ f = 0 := sum_eq_zero fun x _ ↦ by
      by_cases hgx : g x = 0
      · simp [hgx]
      · have hfx : f x = 0 := by
          by_contra hfx
          exact he ((hg x hgx).symm.trans (hf x hfx))
        simp [hfx]
    rw [h0, norm_zero, mul_zero, zero_mul]

/-- A component column of a square matrix over `B × s`, read on one block row, has sum at most
`√|s|` times the `ℓ²` operator norm (Cauchy–Schwarz on the `|s|` components). -/
theorem sum_norm_apply_fst_le_sqrt_card_mul_l2_opNorm {B s : Type*} [Fintype B] [DecidableEq B]
    [Fintype s] [DecidableEq s] (Y : Matrix (B × s) (B × s) ℂ) (e : B) (j : B × s) :
    ∑ σ, ‖Y (e, σ) j‖ ≤ √(Fintype.card s) * ‖Y‖ := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : s ↦ (1 : ℝ)) fun σ ↦ ‖Y (e, σ) j‖
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have h2 : ∑ σ, ‖Y (e, σ) j‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    refine le_trans ?_ (sum_norm_apply_sq_le_l2_opNorm_sq Y j)
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun b ↦ ∑ σ, ‖Y (b, σ) j‖ ^ 2)
      (fun b _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ e)
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg _))) (Real.sqrt_nonneg _))

/-- **A component row or column of a block has sum at most `√|s|` times the block norm**
(QED3.tex 31a47c5 l.17793–17794: "A component row or column of a `4 × 4` matrix has sum at most
twice its Hilbert-space norm", here for `|s|` components and blocks of the first coordinate). -/
theorem sum_norm_apply_le_sqrt_card_mul_blockNorm {B s : Type*} [Fintype B] [DecidableEq B]
    [Fintype s] [DecidableEq s] (A : Matrix (B × s) (B × s) ℂ) (e e' : B) (σ : s) :
    ∑ σ', ‖A (e, σ) (e', σ')‖ ≤ √(Fintype.card s) * blockNorm Prod.fst Prod.fst A e e' ∧
      ∑ σ', ‖A (e, σ') (e', σ)‖ ≤ √(Fintype.card s) * blockNorm Prod.fst Prod.fst A e e' := by
  set X := blockIndicator Prod.fst Prod.fst A e e' with hX
  have hXe : ∀ σ σ', X (e, σ) (e', σ') = A (e, σ) (e', σ') := fun σ σ' ↦ by
    rw [hX, blockIndicator_apply, ite_eq_left ⟨rfl, rfl⟩]
  have hb : blockNorm Prod.fst Prod.fst A e e' = ‖X‖ := rfl
  rw [hb]
  refine ⟨?_, ?_⟩
  · have h := sum_norm_apply_fst_le_sqrt_card_mul_l2_opNorm Xᴴ e' (e, σ)
    rw [l2_opNorm_conjTranspose] at h
    refine (sum_congr rfl fun σ' _ ↦ ?_).trans_le h
    rw [conjTranspose_apply, norm_star, hXe]
  · refine (sum_congr rfl fun σ' _ ↦ ?_).trans_le
      (sum_norm_apply_fst_le_sqrt_card_mul_l2_opNorm X e (e', σ))
    rw [hXe]

end Matrix

namespace AffineSignedPerm

/-! ### The conjugated fine operator at a `U(1)` connection -/

/-- **The conjugated fine operator at a `U(1)` connection** (QED3.tex 31a47c5 l.17755–17766:
"Only the external Dirac hop changes under conjugation by `e^ψ` [...] The conjugated `R` has real
part at least `μ_*/2`"): if the weight `a` of the photon sites changes by at most `δ` along every
external hop, then `e^a R(u) e^{-a}`, `R(u) = η⁻¹ ∑ᵢ Δᵢ(u) + μ`, has real part at least
`μ - η⁻¹ (e^δ - 1) (|w_{n+1}|/2) (|ρ| + 1)`, for Hermitian spin matrices with the Clifford
relation, nonnegative balanced weights, `ρ ≥ 0` and `η > 0`. -/
theorem mul_re_dotProduct_le_re_dotProduct_exp_conj_fineOperator_mulVec {n : ℕ} {X : Type*}
    [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {η μ : ℝ} (hη : 0 < η) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (a : X → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ x, |a (chamberNeighbor p x (Fin.last (n + 1))).1 - a x.1| ≤ δ)
    (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (μ - η⁻¹ * ((Real.exp δ - 1) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) *
        RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ ((diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦
          (Real.exp (a z.1.1) : ℂ)) *
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1) *
        diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦
          (Real.exp (-a z.1.1) : ℂ))) *ᵥ v)) := by
  have hD : ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i =
      chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u := by
    rw [← chamberDiracC_eq_sum_bondDifferenceC p γ w ρ hwb, chamberDiracC_coe]
  have hacc := mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec p γ w ρ η μ hγ hρ hw0 hwb
    hη u v
  rw [hD] at hacc ⊢
  set W := diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (a z.1.1) : ℂ))
    with hW
  set W' := diagonal (fun z : (X × SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (-a z.1.1) : ℂ))
    with hW'
  set Dm := chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u with hDm
  set Rm := (η : ℂ)⁻¹ • Dm + (μ : ℂ) • 1 with hRm
  have hWW : W * W' = 1 :=
    diagonal_exp_mul_diagonal_exp_neg fun z : (X × SignedPerm (Fin (n + 1))) × s ↦ a z.1.1
  have hE : W * Rm * W' - Rm = (η : ℂ)⁻¹ • (W * Dm * W' - Dm) := by
    rw [hRm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, hWW, smul_sub]
    abel
  have hEn : ‖W * Rm * W' - Rm‖ ≤
      η⁻¹ * ((Real.exp δ - 1) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) := by
    rw [hE, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left
      (l2_opNorm_exp_conj_chamberDirac_sub_le p w ρ _ u hγ hγγ a hδ0 hδ) (inv_nonneg.2 hη.le)
  have hS : 0 ≤ ∑ x, ‖v x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 := (RCLike.abs_re_le_norm _).trans
    (norm_star_dotProduct_mulVec_le_l2_opNorm (W * Rm * W' - Rm) v)
  rw [sub_mulVec, dotProduct_sub, map_sub] at h2
  have h3 := mul_le_mul_of_nonneg_right hEn hS
  have h4 := (abs_le.1 (h2.trans h3)).1
  rw [re_star_dotProduct_self, sub_mul]
  linarith

end AffineSignedPerm

namespace EuclideanSpace

/-- **The fine distance to a block, in coarse units** (QED3.tex 31a47c5 l.17750–17757: "Fix `y'`
and put `ψ(c) = ϑ d(c, Δ_{y'})` [...] This weight is zero on `Δ_{y'}`, is `ϑ`-Lipschitz, and on
`Δ_y` is at least `ϑ(d(y, y') - 1)`"): on `(ℤ/aN)^ι` with the blocks `torusCoarse a N`, for
`ϑ ≥ 0` and a block `e'`, there is a weight that vanishes on the block `e'`, is at least
`ϑ (d(e, e') - 1)` on every block `e`, and changes by at most `ϑ/a` times the fine distance. -/
theorem exists_lipschitz_weight_torusCoarse {ι : Type*} [Fintype ι] {a N : ℕ}
    [NeZero a] [NeZero N] {θ : ℝ} (hθ : 0 ≤ θ) (e' : ι → ZMod N) :
    ∃ f : (ι → ZMod (a * N)) → ℝ, (∀ x, torusCoarse a N x = e' → f x = 0) ∧
      (∀ x, θ * ((ZMod.torusSupDist (torusCoarse a N x) e' : ℝ) - 1) ≤ f x) ∧
      ∀ x y, f y ≤ f x + θ / a * ZMod.torusSupDist x y := by
  classical
  set S : Finset (ι → ZMod (a * N)) := {x' | torusCoarse a N x' = e'} with hS
  have hne : S.Nonempty := by
    rw [← card_pos, hS, card_filter_torusCoarse_eq]
    exact pow_pos (NeZero.pos a) _
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 (NeZero.pos a)
  have hmem : ∀ x', x' ∈ S ↔ torusCoarse a N x' = e' := fun x' ↦ by
    rw [hS, mem_filter]
    exact and_iff_right (mem_univ _)
  refine ⟨fun x ↦ θ / a * S.inf' hne fun x' ↦ (ZMod.torusSupDist x x' : ℝ), fun x hx ↦ ?_,
    fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h0 : S.inf' hne (fun x' ↦ (ZMod.torusSupDist x x' : ℝ)) = 0 :=
      le_antisymm ((inf'_le _ ((hmem x).2 hx)).trans_eq (by simp))
        (le_inf' _ _ fun _ _ ↦ Nat.cast_nonneg _)
    simp only [h0, mul_zero]
  · obtain ⟨x', hx', hmin⟩ := Finset.exists_mem_eq_inf' hne fun x' ↦ (ZMod.torusSupDist x x' : ℝ)
    have h1 := mul_torusSupDist_torusCoarse_le x x'
    rw [(hmem x').1 hx'] at h1
    have h2 : (a : ℝ) * ZMod.torusSupDist (torusCoarse a N x) e' ≤
        ZMod.torusSupDist x x' + a := by exact_mod_cast h1
    have h3 : (ZMod.torusSupDist (torusCoarse a N x) e' : ℝ) - 1 ≤
        ZMod.torusSupDist x x' / a := by
      rw [le_div_iff₀ ha]
      linarith
    simp only [hmin]
    calc θ * ((ZMod.torusSupDist (torusCoarse a N x) e' : ℝ) - 1)
        ≤ θ * (ZMod.torusSupDist x x' / a) := mul_le_mul_of_nonneg_left h3 hθ
      _ = θ / a * ZMod.torusSupDist x x' := by ring
  · obtain ⟨x', hx', hmin⟩ := Finset.exists_mem_eq_inf' hne fun x' ↦ (ZMod.torusSupDist x x' : ℝ)
    have h1 : S.inf' hne (fun x' ↦ (ZMod.torusSupDist y x' : ℝ)) ≤ ZMod.torusSupDist y x' :=
      inf'_le _ hx'
    have h2 : (ZMod.torusSupDist y x' : ℝ) ≤ ZMod.torusSupDist x y + ZMod.torusSupDist x x' := by
      have h := ZMod.torusSupDist_triangle y x x'
      rw [ZMod.torusSupDist_comm y x] at h
      exact_mod_cast h
    simp only [hmin]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg hθ ha.le)
    linarith

end EuclideanSpace

namespace Matrix

/-- **Weighted component rows and columns from block decay**: if the blocks of `G` over `B × s`
have norm at most `r 1_{e = e'} + K e^{-ϑ d(e, e')}` (`K ≥ 0`, `d` symmetric and zero on the
diagonal) and the tails `∑_{e'} e^{-(ϑ - ϑ₀) d(e, e')}` are at most `T`, then every component row
and column of `G` with the weight `e^{ϑ₀ d}` has sum at most `√|s| (r + K T)`. -/
theorem sum_norm_mul_exp_le_of_blockNorm_le {B s : Type*} [Fintype B] [DecidableEq B]
    [Fintype s] [DecidableEq s] (G : Matrix (B × s) (B × s) ℂ) (d : B → B → ℝ)
    (hd0 : ∀ e, d e e = 0) (hds : ∀ e e', d e e' = d e' e) {r K θ ϑ₀ T : ℝ} (hK : 0 ≤ K)
    (hG : ∀ e e', blockNorm Prod.fst Prod.fst G e e' ≤
      (if e = e' then r else 0) + K * Real.exp (-(θ * d e e')))
    (hT : ∀ e, ∑ e', Real.exp (-((θ - ϑ₀) * d e e')) ≤ T) :
    (∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x.1 z.1) ≤ √(Fintype.card s) * (r + K * T)) ∧
      ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x.1 z.1) ≤ √(Fintype.card s) * (r + K * T) := by
  have hw : ∀ e e', Real.exp (ϑ₀ * d e e') *
      ((if e = e' then r else 0) + K * Real.exp (-(θ * d e e'))) =
      (if e = e' then r else 0) + K * Real.exp (-((θ - ϑ₀) * d e e')) := fun e e' ↦ by
    split_ifs with h
    · subst h
      simp [hd0]
    · simp only [zero_add]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
  have hs : 0 ≤ √(Fintype.card s) := Real.sqrt_nonneg _
  refine ⟨fun x ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨e, σ⟩ := x
    calc ∑ z, ‖G (e, σ) z‖ * Real.exp (ϑ₀ * d (e, σ).1 z.1)
        = ∑ e', Real.exp (ϑ₀ * d e e') * ∑ σ', ‖G (e, σ) (e', σ')‖ := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun e' _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun σ' _ ↦ mul_comm _ _
      _ ≤ ∑ e', Real.exp (ϑ₀ * d e e') * (√(Fintype.card s) *
          ((if e = e' then r else 0) + K * Real.exp (-(θ * d e e')))) :=
          sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_left
            ((sum_norm_apply_le_sqrt_card_mul_blockNorm G e e' σ).1.trans
              (mul_le_mul_of_nonneg_left (hG e e') hs)) (Real.exp_pos _).le
      _ = √(Fintype.card s) * ∑ e', ((if e = e' then r else 0) +
          K * Real.exp (-((θ - ϑ₀) * d e e'))) := by
          rw [mul_sum]
          exact sum_congr rfl fun e' _ ↦ by rw [← hw, mul_left_comm]
      _ ≤ √(Fintype.card s) * (r + K * T) := by
          refine mul_le_mul_of_nonneg_left ?_ hs
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), ← mul_sum]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hT e) hK) r
  · obtain ⟨e', σ'⟩ := z
    calc ∑ x, ‖G x (e', σ')‖ * Real.exp (ϑ₀ * d x.1 (e', σ').1)
        = ∑ e, Real.exp (ϑ₀ * d e e') * ∑ σ, ‖G (e, σ) (e', σ')‖ := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun e _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun σ _ ↦ mul_comm _ _
      _ ≤ ∑ e, Real.exp (ϑ₀ * d e e') * (√(Fintype.card s) *
          ((if e = e' then r else 0) + K * Real.exp (-(θ * d e e')))) :=
          sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
            ((sum_norm_apply_le_sqrt_card_mul_blockNorm G e e' σ').2.trans
              (mul_le_mul_of_nonneg_left (hG e e') hs)) (Real.exp_pos _).le
      _ = √(Fintype.card s) * ∑ e, ((if e = e' then r else 0) +
          K * Real.exp (-((θ - ϑ₀) * d e e'))) := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ ↦ by rw [← hw, mul_left_comm]
      _ ≤ √(Fintype.card s) * (r + K * T) := by
          refine mul_le_mul_of_nonneg_left ?_ hs
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum]
          refine add_le_add_right (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hT e')) hK) r
          exact sum_congr rfl fun e _ ↦ by rw [hds]

end Matrix

namespace AffineSignedPerm

/-! ### The real covariance on the torus -/

/-- **eq:interacting-real-covariance-decay at a `U(1)` connection** (QED3.tex 31a47c5
l.17749–17778), on `(ℤ/aN)^{n+1}` with the blocks `torusCoarse a N` of `a^{n+1}` sites, the
standard embedding of the bonds, link phases `u` and averaging phases `ψ` of modulus one, Hermitian
spin matrices with the Clifford relation, nonnegative balanced weights, `ρ ≥ 0`, `η, b, μ > 0`,
`ϑ ≥ 0` and `c = μ - η⁻¹ (e^{ϑ/a} - 1) (|w_{n+1}|/2) (|ρ| + 1) > 0`: the Hilbert block norm of
`D_*(u)⁻¹` between the coarse sites `e`, `e'` is at most
`b⁻¹ 1_{e = e'} + c⁻¹ e^{ϑ} e^{-ϑ d(e, e')}`, `d` the periodic sup distance. The print's
display is the case `η = a⁻¹`, `ϑ = μ/(12e)`
(`blockNorm_inv_coarseOperatorC_le_realCovarianceDecay`). -/
theorem blockNorm_inv_coarseOperatorC_le_of_circle {n : ℕ} {s : Type*} [DecidableEq s]
    [Fintype s] {a N : ℕ} [NeZero a] [NeZero N] {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {η b μ θ : ℝ} (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) (hθ : 0 ≤ θ)
    (hc : 0 < μ - η⁻¹ * ((Real.exp (θ / a) - 1) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))))
    (u : CubicalCell (Fin (n + 1) → ZMod (a * N)) (Fin (n + 1)) 1 → Circle)
    (ψ : (Fin (n + 1) → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (e e' : Fin (n + 1) → ZMod N) :
    blockNorm Prod.fst Prod.fst (coarseOperatorC (ZMod.torusCast (a * N)) γ w ρ
        (EuclideanSpace.torusCoarse a N) η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ e e' ≤
      (if e = e' then b⁻¹ else 0) +
        (μ - η⁻¹ * ((Real.exp (θ / a) - 1) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))))⁻¹ *
          Real.exp θ * Real.exp (-(θ * ZMod.torusSupDist e e')) := by
  have hN : ∀ e : Fin (n + 1) → ZMod N,
      #{x : Fin (n + 1) → ZMod (a * N) | EuclideanSpace.torusCoarse a N x = e} = a ^ (n + 1) :=
    fun e ↦ by rw [EuclideanSpace.card_filter_torusCoarse_eq, Fintype.card_fin]
  have hN0 : a ^ (n + 1) ≠ 0 := pow_ne_zero _ (NeZero.ne a)
  obtain ⟨hRd, hF, -⟩ := isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (ZMod.torusCast (a * N)) hγ hw0 hwb hρ (EuclideanSpace.torusCoarse a N) hη hb hμ hN0 hN u ψ
    hψ
  have hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Units.val_inv_eq_inv_val, norm_inv, hψ x, inv_one]
  obtain ⟨-, hinv, -⟩ := inv_coarseOperatorC_and_l2_opNorm_le (ZMod.torusCast (a * N)) γ w ρ
    (EuclideanSpace.torusCoarse a N) η b μ hγ hρ hw0 hwb hη hb hμ hN0 hN (fun l ↦ (u l : ℂ)) ψ
    zero_le_one zero_le_one (fun x ↦ (hψ x).le) hψ' hF u
    (by rw [sub_self, norm_zero]; exact (half_pos hμ).le)
  obtain ⟨f, hf0, hfD, hfL⟩ := EuclideanSpace.exists_lipschitz_weight_torusCoarse (a := a)
    (N := N) hθ e'
  have hstep : ∀ x : (Fin (n + 1) → ZMod (a * N)) × SignedPerm (Fin (n + 1)),
      ZMod.torusSupDist x.1 (chamberNeighbor (ZMod.torusCast (a * N)) x (Fin.last (n + 1))).1 ≤
        1 := by
    intro x
    rw [chamberNeighbor_last_fst, ZMod.torusCast_single]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
    · rw [h, Units.val_one, one_smul]
      exact AbelianGauge.torusSupDist_add_single_le x.1 _
    · rw [h, Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg,
        ZMod.torusSupDist_comm]
      have h1 := AbelianGauge.torusSupDist_add_single_le (x.1 - Pi.single (x.2.right 0) 1)
        (x.2.right 0)
      rwa [sub_add_cancel] at h1
  have hθa : 0 ≤ θ / a := div_nonneg hθ (Nat.cast_nonneg a)
  have hδ : ∀ x : (Fin (n + 1) → ZMod (a * N)) × SignedPerm (Fin (n + 1)),
      |f (chamberNeighbor (ZMod.torusCast (a * N)) x (Fin.last (n + 1))).1 - f x.1| ≤ θ / a := by
    intro x
    have h1 := hfL x.1 (chamberNeighbor (ZMod.torusCast (a * N)) x (Fin.last (n + 1))).1
    have h2 := hfL (chamberNeighbor (ZMod.torusCast (a * N)) x (Fin.last (n + 1))).1 x.1
    rw [ZMod.torusSupDist_comm] at h2
    have h3 : (ZMod.torusSupDist x.1
        (chamberNeighbor (ZMod.torusCast (a * N)) x (Fin.last (n + 1))).1 : ℝ) ≤ 1 := by
      exact_mod_cast hstep x
    have h4 := mul_le_of_le_one_right hθa h3
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hconj := mul_re_dotProduct_le_re_dotProduct_exp_conj_fineOperator_mulVec
    (ZMod.torusCast (a * N)) hγ hγγ hw0 hwb hρ (μ := μ) hη u f hθa hδ
  have hR := (isUnit_iff_isUnit_det _).2 hRd
  have hb' : ‖((b : ℂ)⁻¹)‖ = b⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have hK0 : 0 ≤ (μ - η⁻¹ * ((Real.exp (θ / a) - 1) * (|w (Fin.last (n + 1))| / 2 *
      (|ρ| + 1))))⁻¹ * Real.exp θ * Real.exp (-(θ * ZMod.torusSupDist e e')) :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 hc.le) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hD : Real.exp (-(θ * ((ZMod.torusSupDist e e' : ℝ) - 1))) =
      Real.exp θ * Real.exp (-(θ * ZMod.torusSupDist e e')) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le
    (add_nonneg (by split_ifs <;> simp [hb.le]) hK0) fun g g' hg hg' ↦ ?_
  rw [hinv, add_mulVec, dotProduct_add, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := Matrix.norm_star_dotProduct_smul_one_mulVec_le ((b : ℂ)⁻¹) hg hg'
    rwa [hb'] at h
  · have h := norm_star_dotProduct_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_le
      (fun v : (Fin (n + 1) → ZMod (a * N)) × SignedPerm (Fin (n + 1)) ↦
        EuclideanSpace.torusCoarse a N v.1) (φ := fun v ↦ ψ v.1) (fun v ↦ hψ v.1)
      (Nat.mul_ne_zero hN0 Fintype.card_ne_zero)
      (card_filter_chamber_eq (EuclideanSpace.torusCoarse a N) hN) hR hc hconj
      (e := e) (e' := e') (D := θ * ((ZMod.torusSupDist e e' : ℝ) - 1))
      (fun z hz ↦ hf0 z.1.1 hz) (fun z hz ↦ by
        have h1 := hfD z.1.1
        rwa [show EuclideanSpace.torusCoarse a N z.1.1 = e from hz] at h1) hg hg'
    rw [hD] at h
    exact h.trans_eq (by ring)

/-- **eq:interacting-Gaussian-covariance at a `U(1)` connection** (QED3.tex 31a47c5
l.17780–17805), under the hypotheses of `blockNorm_inv_coarseOperatorC_le_of_circle` and
`0 ≤ ϑ₀ < ϑ ≤ ϑ₀ + 2(n + 1)`: `G = D_*(u)⁻¹` has `‖G‖ ≤ b⁻¹ + μ⁻¹`, and every component row and
column of `G` with the weight `e^{ϑ₀ d}` of the coarse sites has sum at most
`√|s| (b⁻¹ + c⁻¹ e^{ϑ} (4(n + 1)/(ϑ - ϑ₀))^{n+1})`: the premises `hG`, `hrow`, `hcol` of
`AbelianGauge.analyticOnNhd_and_treeMixed_of_tsum_connectedTree` at this `G`, with `d` the
periodic sup distance of the coarse sites. -/
theorem l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_of_circle {n : ℕ} {s : Type*}
    [DecidableEq s] [Fintype s] {a N : ℕ} [NeZero a] [NeZero N] {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {η b μ θ ϑ₀ : ℝ} (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ)
    (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ < θ) (hθd : θ - ϑ₀ ≤ 2 * (n + 1))
    (hc : 0 < μ - η⁻¹ * ((Real.exp (θ / a) - 1) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))))
    (u : CubicalCell (Fin (n + 1) → ZMod (a * N)) (Fin (n + 1)) 1 → Circle)
    (ψ : (Fin (n + 1) → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    ‖(coarseOperatorC (ZMod.torusCast (a * N)) γ w ρ (EuclideanSpace.torusCoarse a N) η b μ
        (fun l ↦ (u l : ℂ)) ψ)⁻¹‖ ≤ b⁻¹ + μ⁻¹ ∧
      (∀ x, ∑ z, ‖(coarseOperatorC (ZMod.torusCast (a * N)) γ w ρ
          (EuclideanSpace.torusCoarse a N) η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ x z‖ *
            Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
        √(Fintype.card s) * (b⁻¹ + (μ - η⁻¹ * ((Real.exp (θ / a) - 1) *
          (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))))⁻¹ * Real.exp θ *
            (4 * ((n + 1 : ℕ) : ℝ) / (θ - ϑ₀)) ^ (n + 1))) ∧
      ∀ z, ∑ x, ‖(coarseOperatorC (ZMod.torusCast (a * N)) γ w ρ
          (EuclideanSpace.torusCoarse a N) η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ x z‖ *
            Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
        √(Fintype.card s) * (b⁻¹ + (μ - η⁻¹ * ((Real.exp (θ / a) - 1) *
          (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))))⁻¹ * Real.exp θ *
            (4 * ((n + 1 : ℕ) : ℝ) / (θ - ϑ₀)) ^ (n + 1)) := by
  have hθ : 0 ≤ θ := hϑ₀.trans hϑ₀θ.le
  have hdec := blockNorm_inv_coarseOperatorC_le_of_circle hγ hγγ hw0 hwb hρ hη hb hμ hθ hc u ψ
    hψ
  have hT : ∀ e : Fin (n + 1) → ZMod N, ∑ e', Real.exp (-((θ - ϑ₀) *
      (ZMod.torusSupDist e e' : ℝ))) ≤ (4 * ((n + 1 : ℕ) : ℝ) / (θ - ϑ₀)) ^ (n + 1) := by
    intro e
    have h := LatticeGauge.sum_exp_neg_mul_torusSupDist_le_pow e (sub_pos.2 hϑ₀θ)
      (by rw [Fintype.card_fin]; push_cast; linarith)
    simpa only [Fintype.card_fin] using h
  have hw := Matrix.sum_norm_mul_exp_le_of_blockNorm_le _ (fun e e' ↦ (ZMod.torusSupDist e e' : ℝ))
    (fun e ↦ by simp) (fun e e' ↦ congrArg (Nat.cast : ℕ → ℝ) (ZMod.torusSupDist_comm e e'))
    (r := b⁻¹) (mul_nonneg (inv_nonneg.2 hc.le) (Real.exp_pos _).le) hdec hT
  refine ⟨?_, hw.1, hw.2⟩
  have hN : ∀ e : Fin (n + 1) → ZMod N,
      #{x : Fin (n + 1) → ZMod (a * N) | EuclideanSpace.torusCoarse a N x = e} = a ^ (n + 1) :=
    fun e ↦ by rw [EuclideanSpace.card_filter_torusCoarse_eq, Fintype.card_fin]
  have hN0 : a ^ (n + 1) ≠ 0 := pow_ne_zero _ (NeZero.ne a)
  obtain ⟨-, hF, -⟩ := isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (ZMod.torusCast (a * N)) hγ hw0 hwb hρ (EuclideanSpace.torusCoarse a N) hη hb hμ hN0 hN u ψ
    hψ
  have hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Units.val_inv_eq_inv_val, norm_inv, hψ x, inv_one]
  obtain ⟨-, hinv, -⟩ := inv_coarseOperatorC_and_l2_opNorm_le (ZMod.torusCast (a * N)) γ w ρ
    (EuclideanSpace.torusCoarse a N) η b μ hγ hρ hw0 hwb hη hb hμ hN0 hN (fun l ↦ (u l : ℂ)) ψ
    zero_le_one zero_le_one (fun x ↦ (hψ x).le) hψ' hF u
    (by rw [sub_self, norm_zero]; exact (half_pos hμ).le)
  have hRn := Matrix.l2_opNorm_inv_le_of_mul_re_dotProduct_le hμ fun v ↦
    mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec (ZMod.torusCast (a * N)) γ w ρ η μ hγ hρ
      hw0 hwb hη u v
  rw [hinv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_of_le_one_right (inv_nonneg.2 hb.le) Matrix.l2_opNorm_one_le
  · refine (l2_opNorm_blockAverageUnits_mul_mul_blockLiftUnits_le
      (fun v : (Fin (n + 1) → ZMod (a * N)) × SignedPerm (Fin (n + 1)) ↦
        EuclideanSpace.torusCoarse a N v.1) (Nat.mul_ne_zero hN0 Fintype.card_ne_zero)
      (card_filter_chamber_eq _ hN) zero_le_one zero_le_one (fun v ↦ (hψ v.1).le)
      (fun v ↦ hψ' v.1) _).trans ?_
    rw [one_mul, one_mul]
    exact hRn

/-! ### The print's constants -/

/-- **The conjugation constant at the print's rate** (QED3.tex 31a47c5 l.17762–17764,
`6 η⁻¹ (e^{ϑη} - 1) ≤ 6eϑ = μ/2`, here at `η = a⁻¹` and `ϑ = μ₋/(12e)`): for `a ≥ 1`,
`0 ≤ K ≤ 6` and `0 < μ₋ ≤ min μ (12e)`, `μ - (a⁻¹)⁻¹ (e^{ϑ/a} - 1) K ≥ μ/2`. -/
theorem half_le_sub_inv_inv_mul_exp_div_sub_one_mul {a : ℕ} [NeZero a] {K μ μm : ℝ}
    (hK0 : 0 ≤ K) (hK : K ≤ 6) (hμm0 : 0 < μm) (hμm : μm ≤ μ) (hμe : μm ≤ 12 * Real.exp 1) :
    μ / 2 ≤ μ - ((a : ℝ)⁻¹)⁻¹ * ((Real.exp (μm / (12 * Real.exp 1) / a) - 1) * K) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne a))
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = μm / (12 * Real.exp 1) := ⟨_, rfl⟩
  rw [← hθ, inv_inv]
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg hμm0.le (by positivity)
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact (div_le_one (by positivity)).2 hμe
  have heθ : Real.exp 1 * θ = μm / 12 := by
    rw [hθ, mul_div_assoc', mul_comm (Real.exp 1) μm, mul_div_mul_right _ _ he.ne']
  have h1 := LatticeGauge.mul_exp_div_sub_one_le ha hθ0
  have h2 : θ * Real.exp θ ≤ Real.exp 1 * θ := by
    rw [mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hθ1) hθ0
  have h3 : (a : ℝ) * ((Real.exp (θ / a) - 1) * K) ≤ μm / 2 := by
    calc (a : ℝ) * ((Real.exp (θ / a) - 1) * K) = (a * (Real.exp (θ / a) - 1)) * K := by ring
      _ ≤ (Real.exp 1 * θ) * 6 :=
          mul_le_mul (h1.trans h2) hK hK0 (mul_nonneg he.le hθ0)
      _ = μm / 2 := by rw [heθ]; ring
  linarith

/-- **eq:interacting-real-covariance-decay** (QED3.tex 31a47c5 l.17765–17778) at `η = a⁻¹`, with
`(|w_{n+1}|/2)(|ρ| + 1) ≤ 6` (the print's `6`) and `μ ≤ 12e` (`ϑ = μ/(12e) ≤ 1`), under the
hypotheses of `blockNorm_inv_coarseOperatorC_le_of_circle` otherwise: the block of `D_*(u)⁻¹`
between the coarse sites `e`, `e'` has Hilbert norm at most
`b⁻¹ 1_{e = e'} + (2e/μ) e^{-μ d(e, e')/(12e)}`. -/
theorem blockNorm_inv_coarseOperatorC_le_realCovarianceDecay {n : ℕ} {s : Type*}
    [DecidableEq s] [Fintype s] {a N : ℕ} [NeZero a] [NeZero N] {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hK : |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) ≤ 6) {b μ : ℝ}
    (hb : 0 < b) (hμ : 0 < μ) (hμe : μ ≤ 12 * Real.exp 1)
    (u : CubicalCell (Fin (n + 1) → ZMod (a * N)) (Fin (n + 1)) 1 → Circle)
    (ψ : (Fin (n + 1) → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (e e' : Fin (n + 1) → ZMod N) :
    blockNorm Prod.fst Prod.fst (coarseOperatorC (ZMod.torusCast (a * N)) γ w ρ
        (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ e e' ≤
      (if e = e' then b⁻¹ else 0) +
        2 * Real.exp 1 / μ * Real.exp (-(μ * ZMod.torusSupDist e e' / (12 * Real.exp 1))) := by
  have hθ0 : 0 ≤ μ / (12 * Real.exp 1) := div_nonneg hμ.le (by positivity)
  have hθ1 : μ / (12 * Real.exp 1) ≤ 1 := (div_le_one (by positivity)).2 hμe
  have hcb := half_le_sub_inv_inv_mul_exp_div_sub_one_mul (a := a) (by positivity) hK hμ le_rfl
    hμe
  have h := blockNorm_inv_coarseOperatorC_le_of_circle hγ hγγ hw0 hwb hρ
    (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos a))) hb hμ hθ0 ((half_pos hμ).trans_le hcb) u ψ hψ e e'
  obtain ⟨c, hcd⟩ : ∃ c, c = μ - ((a : ℝ)⁻¹)⁻¹ * ((Real.exp (μ / (12 * Real.exp 1) / a) - 1) *
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) := ⟨_, rfl⟩
  rw [← hcd] at hcb h
  refine h.trans (add_le_add_right ?_ _)
  have h1 : c⁻¹ ≤ 2 / μ := (inv_anti₀ (half_pos hμ) hcb).trans_eq (inv_div _ _)
  have h2 : Real.exp (μ / (12 * Real.exp 1)) ≤ Real.exp 1 := Real.exp_le_exp.2 hθ1
  have h3 : Real.exp (-(μ / (12 * Real.exp 1) * ZMod.torusSupDist e e')) =
      Real.exp (-(μ * ZMod.torusSupDist e e' / (12 * Real.exp 1))) := by
    congr 1
    ring
  rw [h3]
  calc c⁻¹ * Real.exp (μ / (12 * Real.exp 1)) *
        Real.exp (-(μ * ZMod.torusSupDist e e' / (12 * Real.exp 1)))
      ≤ 2 / μ * Real.exp 1 * Real.exp (-(μ * ZMod.torusSupDist e e' / (12 * Real.exp 1))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_pos _).le (div_pos two_pos hμ).le)
          (Real.exp_pos _).le
    _ = 2 * Real.exp 1 / μ * Real.exp (-(μ * ZMod.torusSupDist e e' / (12 * Real.exp 1))) := by
        ring

end AffineSignedPerm

namespace AffineSignedPerm

/-- **eq:interacting-Gaussian-covariance at the print's constants** (QED3.tex 31a47c5
l.17780–17805) on `(ℤ/aN)³` with four spin components, `η = a⁻¹`,
`(|w_3|/2)(|ρ| + 1) ≤ 6`, `0 < b₋ ≤ b`, `0 < μ₋ ≤ μ`, `θ_CT = μ₋/(12e) ≤ 1` and
`0 ≤ ϑ₀ ≤ θ_CT/2`, under the hypotheses of `blockNorm_inv_coarseOperatorC_le_of_circle` otherwise:
with `g = (b₋⁻¹ + μ₋⁻¹)^{1/2}` and `α_G = 2b₋⁻¹ + 4eμ₋⁻¹(24/θ_CT)³`, `G = D_*(u)⁻¹` has
`‖G‖ ≤ g²` and every component row and column of `G` with the weight `e^{ϑ₀ d}` has sum at most
`α_G`. The print's `ϑ₀` is `min{θ_CT/2, γ^F/8, 1/M}` (l.17788): every such value is admitted. -/
theorem l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance {a N : ℕ} [NeZero a]
    [NeZero N] {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hK : |w (Fin.last 3)| / 2 * (|ρ| + 1) ≤ 6) {b bm μ μm ϑ₀ : ℝ}
    (hbm0 : 0 < bm) (hbm : bm ≤ b) (hμm0 : 0 < μm) (hμm : μm ≤ μ)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (u : CubicalCell (Fin 3 → ZMod (a * N)) (Fin 3) 1 → Circle)
    (ψ : (Fin 3 → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    ‖(coarseOperatorC (n := 2) (ZMod.torusCast (a * N)) γ w ρ (EuclideanSpace.torusCoarse a N)
        ((a : ℝ)⁻¹) b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹‖ ≤ √(bm⁻¹ + μm⁻¹) ^ 2 ∧
      (∀ x, ∑ z, ‖(coarseOperatorC (n := 2) (ZMod.torusCast (a * N)) γ w ρ
          (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ x z‖ *
            Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
        2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3) ∧
      ∀ z, ∑ x, ‖(coarseOperatorC (n := 2) (ZMod.torusCast (a * N)) γ w ρ
          (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ x z‖ *
            Real.exp (ϑ₀ * ZMod.torusSupDist x.1 z.1) ≤
        2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3 := by
  have hμ : 0 < μ := hμm0.trans_le hμm
  have hb : 0 < b := hbm0.trans_le hbm
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hθ : 0 < μm / (12 * Real.exp 1) := div_pos hμm0 (by positivity)
  have hθ1 : μm / (12 * Real.exp 1) ≤ 1 := (div_le_one (by positivity)).2 hμe
  have hcb := half_le_sub_inv_inv_mul_exp_div_sub_one_mul (a := a) (by positivity) hK hμm0 hμm
    hμe
  have hϑ₀θ' : ϑ₀ < μm / (12 * Real.exp 1) := by linarith
  have h := l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_of_circle (n := 2) (N := N) hγ hγγ
    hw0 hwb hρ (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos a))) hb hμ hϑ₀ hϑ₀θ'
    (by norm_num; linarith) ((half_pos hμ).trans_le hcb) u ψ hψ
  obtain ⟨c, hcd⟩ : ∃ c, c = μ - ((a : ℝ)⁻¹)⁻¹ * ((Real.exp (μm / (12 * Real.exp 1) / a) - 1) *
      (|w (Fin.last 3)| / 2 * (|ρ| + 1))) := ⟨_, rfl⟩
  rw [← hcd] at hcb h
  have hcard : √(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, show ((2 + 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hα : √(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) * (b⁻¹ + c⁻¹ *
      Real.exp (μm / (12 * Real.exp 1)) * (4 * ((2 + 1 : ℕ) : ℝ) /
        (μm / (12 * Real.exp 1) - ϑ₀)) ^ (2 + 1)) ≤
      2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / (μm / (12 * Real.exp 1))) ^ 3 := by
    have h1 : b⁻¹ ≤ bm⁻¹ := inv_anti₀ hbm0 hbm
    have h2 : c⁻¹ ≤ 2 * μm⁻¹ := by
      refine (inv_anti₀ (half_pos hμ) hcb).trans ?_
      rw [inv_div]
      exact (div_le_div_of_nonneg_left zero_le_two hμm0 hμm).trans_eq (div_eq_mul_inv _ _)
    have h3 : Real.exp (μm / (12 * Real.exp 1)) ≤ Real.exp 1 := Real.exp_le_exp.2 hθ1
    have hd0 : 0 < μm / (12 * Real.exp 1) - ϑ₀ := sub_pos.2 hϑ₀θ'
    have h4 : (4 * ((2 + 1 : ℕ) : ℝ) / (μm / (12 * Real.exp 1) - ϑ₀)) ^ (2 + 1) ≤
        (24 / (μm / (12 * Real.exp 1))) ^ 3 := by
      have h5 : 4 * ((2 + 1 : ℕ) : ℝ) / (μm / (12 * Real.exp 1) - ϑ₀) ≤
          24 / (μm / (12 * Real.exp 1)) := by
        rw [show 4 * ((2 + 1 : ℕ) : ℝ) = 12 by norm_num]
        calc 12 / (μm / (12 * Real.exp 1) - ϑ₀) ≤ 12 / (μm / (12 * Real.exp 1) / 2) :=
              div_le_div_of_nonneg_left (by norm_num) (half_pos hθ) (by linarith)
          _ = 24 / (μm / (12 * Real.exp 1)) := by
              rw [div_div_eq_mul_div]
              ring
      exact pow_le_pow_left₀ (div_nonneg (by positivity) hd0.le) h5 3
    have h6 : c⁻¹ * Real.exp (μm / (12 * Real.exp 1)) * (4 * ((2 + 1 : ℕ) : ℝ) /
        (μm / (12 * Real.exp 1) - ϑ₀)) ^ (2 + 1) ≤
        2 * μm⁻¹ * Real.exp 1 * (24 / (μm / (12 * Real.exp 1))) ^ 3 :=
      mul_le_mul (mul_le_mul h2 h3 (Real.exp_pos _).le
          (mul_nonneg zero_le_two (inv_nonneg.2 hμm0.le)))
        h4 (pow_nonneg (div_nonneg (by positivity) hd0.le) _)
        (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 hμm0.le)) he.le)
    rw [hcard]
    linarith
  refine ⟨?_, fun x ↦ (h.2.1 x).trans hα, fun z ↦ (h.2.2 z).trans hα⟩
  rw [Real.sq_sqrt (add_nonneg (inv_nonneg.2 hbm0.le) (inv_nonneg.2 hμm0.le))]
  exact h.1.trans (add_le_add (inv_anti₀ hbm0 hbm) (inv_anti₀ hμm0 hμm))

end AffineSignedPerm

namespace AffineSignedPerm

/-- **Witness at the printed data** (QED3.tex 31a47c5: `γ_μ = diag(σ_μ, -σ_μ)` and the weights
`(6, 6√2, 6√2, 6)`, `chamberGamma` and the standard weights, with `ρ = 1`): the hypotheses of
`l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance` hold at `b = b₋ = 1`,
`μ = μ₋ = 1` and `ϑ₀ = θ_CT/2`, for every block side `a`, every coarse side `N`, every `U(1)`
connection `u` and all averaging phases of modulus one. -/
theorem l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance_witness (a N : ℕ)
    [NeZero a] [NeZero N] (u : CubicalCell (Fin 3 → ZMod (a * N)) (Fin 3) 1 → Circle)
    (ψ : (Fin 3 → ZMod (a * N)) → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    ‖(coarseOperatorC (n := 2) (ZMod.torusCast (a * N)) AbelianGauge.Extraction.chamberGamma
        ![6, 6 * √2, 6 * √2, 6] 1 (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) 1 1
        (fun l ↦ (u l : ℂ)) ψ)⁻¹‖ ≤ √((1 : ℝ)⁻¹ + 1⁻¹) ^ 2 ∧
      (∀ x, ∑ z, ‖(coarseOperatorC (n := 2) (ZMod.torusCast (a * N))
          AbelianGauge.Extraction.chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
          (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) 1 1 (fun l ↦ (u l : ℂ)) ψ)⁻¹ x z‖ *
            Real.exp (1 / (12 * Real.exp 1) / 2 * ZMod.torusSupDist x.1 z.1) ≤
        2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ * (24 / (1 / (12 * Real.exp 1))) ^ 3) ∧
      ∀ z, ∑ x, ‖(coarseOperatorC (n := 2) (ZMod.torusCast (a * N))
          AbelianGauge.Extraction.chamberGamma ![6, 6 * √2, 6 * √2, 6] 1
          (EuclideanSpace.torusCoarse a N) ((a : ℝ)⁻¹) 1 1 (fun l ↦ (u l : ℂ)) ψ)⁻¹ x z‖ *
            Real.exp (1 / (12 * Real.exp 1) / 2 * ZMod.torusSupDist x.1 z.1) ≤
        2 * (1 : ℝ)⁻¹ + 4 * Real.exp 1 * (1 : ℝ)⁻¹ * (24 / (1 / (12 * Real.exp 1))) ^ 3 := by
  have hw3 : (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3) = 6 := rfl
  have hK : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 * (|(1 : ℝ)| + 1) ≤ 6 := by
    rw [hw3]
    norm_num
  have hμe : (1 : ℝ) ≤ 12 * Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  exact l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance
    AbelianGauge.isHermitian_chamberGamma AbelianGauge.chamberGamma_mul_add_chamberGamma_mul
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard zero_le_one hK one_pos
    le_rfl one_pos le_rfl hμe (by positivity) le_rfl u ψ hψ

end AffineSignedPerm

open AffineSignedPerm

/-- info:
'AffineSignedPerm.sum_blockIndex_eq_mul_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_blockIndex_eq_mul_sum

/-- info:
'AffineSignedPerm.vecMul_blockAverageUnits_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vecMul_blockAverageUnits_apply

/-- info:
'AffineSignedPerm.norm_star_dotProduct_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_star_dotProduct_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_le

/-- info:
'Matrix.norm_star_dotProduct_smul_one_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_star_dotProduct_smul_one_mulVec_le

/-- info:
'Matrix.sum_norm_apply_fst_le_sqrt_card_mul_l2_opNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_norm_apply_fst_le_sqrt_card_mul_l2_opNorm

/-- info:
'Matrix.sum_norm_apply_le_sqrt_card_mul_blockNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_norm_apply_le_sqrt_card_mul_blockNorm

/-- info:
'AffineSignedPerm.mul_re_dotProduct_le_re_dotProduct_exp_conj_fineOperator_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_re_dotProduct_le_re_dotProduct_exp_conj_fineOperator_mulVec

/-- info:
'EuclideanSpace.exists_lipschitz_weight_torusCoarse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EuclideanSpace.exists_lipschitz_weight_torusCoarse

/-- info:
'Matrix.sum_norm_mul_exp_le_of_blockNorm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_norm_mul_exp_le_of_blockNorm_le

/-- info:
'AffineSignedPerm.blockNorm_inv_coarseOperatorC_le_of_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockNorm_inv_coarseOperatorC_le_of_circle

/-- info:
'AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_of_circle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_of_circle

/-- info:
'AffineSignedPerm.half_le_sub_inv_inv_mul_exp_div_sub_one_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_le_sub_inv_inv_mul_exp_div_sub_one_mul

/-- info:
'AffineSignedPerm.blockNorm_inv_coarseOperatorC_le_realCovarianceDecay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockNorm_inv_coarseOperatorC_le_realCovarianceDecay

/-- info:
'AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance

/-- info:
'AffineSignedPerm.l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms l2_opNorm_and_sum_norm_inv_coarseOperatorC_le_gaussianCovariance_witness
