/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Cluster
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The free chamber symbol and its Schur complement

The free chamber symbol `𝒟_m(q)` (FBM1 §2.2) is the chamber Dirac matrix over the one-site
quotient `ℤ^(n+1) → Unit` with the momentum link field `e^{i q_μ}` (`chamberSymbol`). This file
owns its cluster blocks, the heavy inverse `H_m(q)` and the Schur symbol `B_m(q)` (through
`Matrix.splitHeavyInverse` and `Matrix.splitSchur` for the splitting of `J`, `J*`), and their
bounds on the real momenta.

## Main results (FBM1 Proposition 2.2, real momenta)

* `clusterMean_chamberSymbol_mulVec_clusterLift`: the light block is the Wilson symbol,
  `D_ll = m + κ (ρ t(q) + i ∑_μ sin q_μ γ_μ)`, `κ = w_{n+1}/(2(n+1))`, `t(q) = ∑_μ (1 - cos q_μ)`.
* `isUnit_det_chamberSymbol_heavy`, `l2_opNorm_chamberHeavySymbol_le` (symbol-heavy):
  `‖H_m(q)‖ ≤ (g_h + m)⁻¹`, `g_h = ρ λ_int / 2`.
* `sum_norm_clusterRemainder_chamberSymbol_mulVec_clusterLift_sq_le`,
  `sum_norm_clusterMean_chamberSymbol_mulVec_clusterRemainder_sq_le` (symbol-cross):
  `‖D_hl‖, ‖D_lh‖ ≤ c_lh (2 t(q))^{1/2}` in the chamber measure.

## References

* FBM1: *Chamber fermion locality and local integration*, §2.2, Proposition 2.2
  (`prop:schur-symbol`).
-/

@[expose] public section

open Finset Function Matrix SemidirectProduct CubicalCell

namespace AffineSignedPerm

variable {n : ℕ}

/-! ### The free symbol -/

/-- The **momentum link field** on the one-site quotient `ℤ^(n+1) → Unit`: the phase `e^{i q_μ}`
on the link of direction `μ`. -/
noncomputable def momentumLink (q : Fin (n + 1) → ℝ) : CubicalCell Unit (Fin (n + 1)) 1 → Circle :=
  fun b ↦ Circle.exp (q (linkEquiv.symm b).2)

@[simp]
theorem momentumLink_linkEquiv (q : Fin (n + 1) → ℝ) (l : Unit × Fin (n + 1)) :
    momentumLink q (linkEquiv l) = Circle.exp (q l.2) := by
  simp [momentumLink]

/-- `t(q) = ∑_μ (1 - cos q_μ)`. -/
noncomputable def wilsonT (q : Fin (n + 1) → ℝ) : ℝ :=
  ∑ μ, (1 - Real.cos (q μ))

theorem wilsonT_nonneg (q : Fin (n + 1) → ℝ) : 0 ≤ wilsonT q :=
  sum_nonneg fun μ _ ↦ by linarith [Real.cos_le_one (q μ)]

/-- The bond phase of the momentum link field: `U(g, g r) = e^{i σ q_μ}` for `g e₀ = σ e_μ`. -/
theorem coe_bondPhase_momentumLink (q : Fin (n + 1) → ℝ) (x : Unit × SignedPerm (Fin (n + 1))) :
    (bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) x (Fin.last (n + 1)) : ℂ) =
      Complex.exp ((((x.2.left (x.2.right 0) : ℤ) : ℝ) * q (x.2.right 0) : ℝ) * Complex.I) := by
  rw [bondPhase, ite_eq_left (rfl : Fin.last (n + 1) = Fin.last (n + 1))]
  rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
  · rw [ite_eq_left h, momentumLink_linkEquiv, Circle.coe_exp, h]
    simp
  · rw [ite_eq_right (by rw [h]; decide), momentumLink_linkEquiv, Circle.coe_inv, Circle.coe_exp,
      h, ← Complex.exp_neg]
    simp [neg_mul]

/-- The direction of a bond of type `n + 1`: `g e₀ = σ e_μ`. -/
theorem bondDirection_last (r : SignedPerm (Fin (n + 1))) :
    bondDirection r (Fin.last (n + 1)) =
      Pi.single (r.right 0) (((r.left (r.right 0) : ℤ) : ℝ)) := by
  have h1 : (wallNormal (Fin.last (n + 1)) ⬝ᵥ wallNormal (Fin.last (n + 1)) : ℤ) = 1 := by
    simp [wallNormal_last]
  have h2 : (fun μ ↦ (wallNormal (Fin.last (n + 1)) μ : ℝ)) = -Pi.single 0 1 := by
    funext μ
    rw [wallNormal_last]
    rcases eq_or_ne μ 0 with rfl | hμ <;> simp [*]
  rw [bondDirection, h1, h2, Int.cast_one, Real.sqrt_one, inv_one, one_smul, smul_neg, neg_neg,
    SignedPerm.smul_single, Units.smul_def, zsmul_eq_mul, mul_one]

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The free chamber symbol** `𝒟_m(q)` (FBM1 §2.2) on `V = ℓ²(O; ℂ^s)`: the chamber Dirac
matrix over the one-site quotient `ℤ^(n+1) → Unit`, with the momentum link field and lattice mass
`m` (`M = m + (ρ/2) ∑ᵢ wᵢ`, `chamberDirac_eq_smul_one_add_sum`): the internal hops are those of
the chamber operator and the external hop carries the phase `e^{i q · g e₀}`
(`coe_bondPhase_momentumLink`). -/
noncomputable def chamberSymbol (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ m : ℝ) (q : Fin (n + 1) → ℝ) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ (m + ρ / 2 * ∑ i, w i) (momentumLink q)

/-- A spin matrix acting on the one-site light space `Unit × s`. -/
def spinLift (A : Matrix s s ℂ) : Matrix (Unit × s) (Unit × s) ℂ :=
  of fun a b ↦ A a.2 b.2

omit [DecidableEq s] in
theorem spinLift_mulVec (A : Matrix s s ℂ) (ξ : Unit × s → ℂ) (a : Unit × s) :
    (spinLift A *ᵥ ξ) a = (A *ᵥ fun β ↦ ξ ((), β)) a.2 := by
  simp [spinLift, mulVec, dotProduct, Fintype.sum_prod_type]

theorem sum_units_int {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) :
    ∑ σ, f σ = f 1 + f (-1) :=
  Fintype.sum_eq_add 1 (-1) (by decide) fun σ hσ ↦ absurd (Int.units_eq_one_or σ) (by tauto)

omit [DecidableEq s] in
/-- **The photon differences of a constant spinor under the momentum link field**:
`∑_μ |e^{i q_μ} - 1|² = 2 t(q)`. -/
theorem sum_norm_photonDiff_momentumLink_sq (q : Fin (n + 1) → ℝ) (ξ : Unit × s → ℂ) :
    ∑ l, ∑ α, ‖photonDiff (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) ξ l α‖ ^ 2 =
      2 * wilsonT q * ∑ b, ‖ξ b‖ ^ 2 := by
  have h : ∀ (μ : Fin (n + 1)) (z : ℂ),
      ‖(Circle.exp (q μ) : ℂ) * z - z‖ ^ 2 = 2 * (1 - Real.cos (q μ)) * ‖z‖ ^ 2 := by
    intro μ z
    rw [← sub_one_mul, norm_mul, mul_pow, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im,
      Complex.add_im, Complex.mul_im, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq (q μ)]
  have hS : ∑ b, ‖ξ b‖ ^ 2 = ∑ α, ‖ξ ((), α)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp
  have hl : ∀ l : Unit × Fin (n + 1),
      ∑ α, ‖photonDiff (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) ξ l α‖ ^ 2 =
        2 * (1 - Real.cos (q l.2)) * ∑ α, ‖ξ ((), α)‖ ^ 2 := by
    rintro ⟨⟨⟩, μ⟩
    simp only [photonDiff, momentumLink_linkEquiv, AddMonoidHom.zero_apply, add_zero, h,
      ← mul_sum]
  rw [hS, Fintype.sum_prod_type]
  simp only [Fintype.univ_unit, sum_singleton, hl, wilsonT, ← sum_mul, ← mul_sum]

/-! ### The light block -/

variable {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ m : ℝ}

/-- The hop of type `n + 1` on a constant spinor in the symbol: `(1 - e^{iσq_μ}) w(g) ξ`. -/
theorem clusterLiftHop_momentumLink_apply (q : Fin (n + 1) → ℝ) (ξ : Unit × s → ℂ)
    (g : SignedPerm (Fin (n + 1))) (α : s) :
    clusterLiftHop (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) γ w ρ ξ (((), g), α) =
      (1 - Complex.exp ((((g.left (g.right 0) : ℤ) : ℝ) * q (g.right 0) : ℝ) * Complex.I)) *
        (((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) * ((ρ : ℂ) * ξ ((), α) -
          (((g.left (g.right 0) : ℤ) : ℝ) : ℂ) * (γ (g.right 0) *ᵥ fun β ↦ ξ ((), β)) α)) := by
  rw [clusterLiftHop_apply, coe_bondPhase_momentumLink]
  have hξ : ((fun β ↦ ξ ((), β)) - Complex.exp ((((g.left (g.right 0) : ℤ) : ℝ) *
      q (g.right 0) : ℝ) * Complex.I) • fun β ↦
        ξ ((chamberNeighbor (0 : (Fin (n + 1) → ℤ) →+ Unit) ((), g) (Fin.last (n + 1))).1, β)) =
      (1 - Complex.exp ((((g.left (g.right 0) : ℤ) : ℝ) * q (g.right 0) : ℝ) * Complex.I)) •
        fun β ↦ ξ ((), β) := by
    funext β
    simp [sub_mul]
  rw [hξ, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [bondHopping, bondDirection_last, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    sum_mulVec, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Finset.sum_apply, sum_eq_single (g.right 0)]
  · simp [smul_mulVec]
  · intro ν _ hν
    simp [hν]
  · simp

/-- **FBM1 §2.2, the light block is the Wilson symbol**: for balanced weights,
`J* 𝒟_m(q) J = m + κ (ρ t(q) + i ∑_μ sin q_μ γ_μ)`, `κ = w_{n+1} / (2 (n + 1))`; for the
standard weights in three dimensions `κ = 6/6 = 1` and this is FBM1's
`D_ll(p) = m + i γ · sin p + ρ t(p)`. -/
theorem clusterMean_chamberSymbol_mulVec_clusterLift
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (q : Fin (n + 1) → ℝ) (ξ : Unit × s → ℂ) :
    clusterMean (chamberSymbol γ w ρ m q *ᵥ clusterLift ξ) =
      (m : ℂ) • ξ + ((w (Fin.last (n + 1)) / (2 * (n + 1)) : ℝ) : ℂ) •
        (((ρ * wilsonT q : ℝ) : ℂ) • ξ +
          Complex.I • ∑ μ, ((Real.sin (q μ) : ℝ) : ℂ) • (spinLift (γ μ) *ᵥ ξ)) := by
  funext ⟨u, α⟩
  obtain rfl : u = () := rfl
  rw [chamberSymbol, chamberDirac_mulVec_clusterLift_eq _ _ ρ _ hw, clusterMean_add,
    clusterMean_smul, clusterMean_clusterLift, add_sub_cancel_right]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, spinLift_mulVec]
  congr 1
  rw [clusterMean]
  simp only [clusterLiftHop_momentumLink_apply]
  rw [sum_apply_right_zero_left (fun μ σ ↦ (1 - Complex.exp ((((σ : ℤ) : ℝ) * q μ : ℝ) *
      Complex.I)) * (((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) * ((ρ : ℂ) * ξ ((), α) -
        (((σ : ℤ) : ℝ) : ℂ) * (γ μ *ᵥ fun β ↦ ξ ((), β)) α)))]
  simp only [sum_units_int, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
    neg_mul, Complex.ofReal_one, Complex.ofReal_neg]
  have he : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.cos θ + Complex.sin θ * Complex.I := fun θ ↦ Complex.exp_mul_I _
  have he' : ∀ θ : ℝ, Complex.exp (-((θ : ℂ) * Complex.I)) =
      Complex.cos θ - Complex.sin θ * Complex.I := fun θ ↦ by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul, sub_eq_add_neg]
  have hN : (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ) =
      2 * ((n : ℂ) + 1) * ((2 ^ n * n.factorial : ℕ) : ℂ) := by
    rw [card_signedPerm_eq]
    push_cast
    ring
  have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hN, nsmul_eq_mul, wilsonT]
  push_cast
  simp only [he, he', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  field_simp
  ring

/-! ### The heavy block and the Schur complement -/

/-- The **heavy inverse** `H_m(q) = Q (Q 𝒟_m(q) Q + P)⁻¹ Q` of the symbol, `P = J J*`
(`Matrix.splitHeavyInverse`): the inverse of the block `Q 𝒟_m(q) Q` on `ran Q`. -/
noncomputable def chamberHeavySymbol (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ m : ℝ) (q : Fin (n + 1) → ℝ) :
    Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ :=
  splitHeavyInverse (clusterLiftMatrix (n := n)) clusterMeanMatrix (chamberSymbol γ w ρ m q)

/-- The **Schur symbol** `B_m(q) = D_ll - D_lh H_m D_hl` (`Matrix.splitSchur`), a matrix on the
light space `Unit × s`. -/
noncomputable def chamberSchurSymbol (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ m : ℝ) (q : Fin (n + 1) → ℝ) : Matrix (Unit × s) (Unit × s) ℂ :=
  splitSchur (clusterLiftMatrix (n := n)) clusterMeanMatrix (chamberSymbol γ w ρ m q)

theorem clusterMeanMatrix_mul_clusterLiftMatrix_unit :
    clusterMeanMatrix (X := Unit) (s := s) (n := n) * clusterLiftMatrix (X := Unit) (s := s) =
      (1 : Matrix (Unit × s) (Unit × s) ℂ) :=
  clusterMeanMatrix_mul_clusterLiftMatrix

theorem clusterLiftMatrix_mul_clusterMeanMatrix_mulVec
    (f : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (clusterLiftMatrix (n := n) * clusterMeanMatrix) *ᵥ f = clusterLift (clusterMean f) := by
  rw [← mulVec_mulVec, clusterMeanMatrix_mulVec, clusterLiftMatrix_mulVec]

/-- **The heavy block is coercive** (FBM1 (heavy-inverse) at zero shift): on `ran Q`,
`‖Q 𝒟_m(q) h‖ ≥ (m + g_h) ‖h‖`, `g_h = ρ λ_int / 2`. -/
theorem sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_chamberSymbol_sq
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hm : 0 ≤ m + ρ * internalGap w / 2) (q : Fin (n + 1) → ℝ)
    {h : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ} (hh : clusterMean h = 0) :
    (m + ρ * internalGap w / 2) ^ 2 * ∑ a, ‖h a‖ ^ 2 ≤
      ∑ a, ‖clusterRemainder (chamberSymbol γ w ρ m q *ᵥ h) a‖ ^ 2 := by
  have key := sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_sq
    (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) ρ (m + ρ / 2 * ∑ i, w i) hγ hρ hw0 0
    (by simpa using hm) hh
  simp only [Complex.ofReal_zero, zero_smul, add_zero, add_sub_cancel_right] at key
  exact key

/-- **The heavy block of the symbol is invertible**: `Q 𝒟_m(q) Q + P` has nonzero
determinant for `m + g_h > 0`. -/
theorem isUnit_det_chamberSymbol_heavy (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) (hm : 0 < m + ρ * internalGap w / 2) (q : Fin (n + 1) → ℝ) :
    IsUnit ((1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) * chamberSymbol γ w ρ m q *
      (1 - clusterLiftMatrix * clusterMeanMatrix) +
        clusterLiftMatrix * clusterMeanMatrix).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  have hlin : ∀ d, ((1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) *
      chamberSymbol γ w ρ m q * (1 - clusterLiftMatrix * clusterMeanMatrix) +
        clusterLiftMatrix * clusterMeanMatrix) *ᵥ d =
      clusterRemainder (chamberSymbol γ w ρ m q *ᵥ clusterRemainder d) +
        clusterLift (clusterMean d) := by
    intro d
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, one_sub_clusterLiftMatrix_mul_mulVec,
      one_sub_clusterLiftMatrix_mul_mulVec, clusterLiftMatrix_mul_clusterMeanMatrix_mulVec]
  intro f g hfg
  rw [← sub_eq_zero]
  set d := f - g
  have hd : ((1 - clusterLiftMatrix (n := n) * clusterMeanMatrix) *
      chamberSymbol γ w ρ m q * (1 - clusterLiftMatrix * clusterMeanMatrix) +
        clusterLiftMatrix * clusterMeanMatrix) *ᵥ d = 0 := by
    rw [mulVec_sub, hfg, sub_self]
  rw [hlin] at hd
  have hmean : clusterMean d = 0 := by
    have := congrArg clusterMean hd
    rwa [clusterMean_add, clusterMean_clusterRemainder, clusterMean_clusterLift, zero_add,
      show clusterMean (0 : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) = 0 by
        funext a; simp [clusterMean]] at this
  rw [hmean, clusterLift_zero, add_zero, clusterRemainder_of_clusterMean_eq_zero hmean] at hd
  have key := sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_chamberSymbol_sq hγ hρ hw0
    hm.le q hmean
  rw [hd] at key
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero] at key
  have hS : ∑ a, ‖d a‖ ^ 2 = 0 := by
    have h0 : 0 ≤ ∑ a, ‖d a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
    have := mul_nonneg (sq_nonneg (m + ρ * internalGap w / 2)) h0
    nlinarith [pow_pos hm 2]
  funext a
  have := (sum_eq_zero_iff_of_nonneg fun a _ ↦ by positivity).1 hS a (mem_univ a)
  simpa using this

/-- **FBM1 (symbol-heavy)**: `(m + g_h) ‖H_m(q) y‖ ≤ ‖Q y‖`, so `‖H_m(q)‖ ≤ (g_h + m)⁻¹`
(`l2_opNorm_chamberHeavySymbol_le`). -/
theorem sq_mul_sum_norm_chamberHeavySymbol_mulVec_sq_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hm : 0 < m + ρ * internalGap w / 2)
    (q : Fin (n + 1) → ℝ) (y : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (m + ρ * internalGap w / 2) ^ 2 * ∑ a, ‖(chamberHeavySymbol γ w ρ m q *ᵥ y) a‖ ^ 2 ≤
      ∑ a, ‖clusterRemainder y a‖ ^ 2 := by
  have hJ := clusterMeanMatrix_mul_clusterLiftMatrix_unit (s := s) (n := n)
  have hA := isUnit_det_chamberSymbol_heavy hγ hρ hw0 hm q
  set h := chamberHeavySymbol γ w ρ m q *ᵥ y
  have hmean : clusterMean h = 0 := by
    rw [← clusterMeanMatrix_mulVec, mulVec_mulVec, chamberHeavySymbol,
      mul_splitHeavyInverse _ hJ, zero_mulVec]
  have hQ : clusterRemainder (chamberSymbol γ w ρ m q *ᵥ h) = clusterRemainder y := by
    rw [← one_sub_clusterLiftMatrix_mul_mulVec, ← one_sub_clusterLiftMatrix_mul_mulVec,
      mulVec_mulVec, mulVec_mulVec, chamberHeavySymbol, one_sub_mul_mul_splitHeavyInverse hJ hA]
  rw [← hQ]
  exact sq_mul_sum_norm_sq_le_sum_norm_clusterRemainder_chamberSymbol_sq hγ hρ hw0 hm.le q
    hmean

open scoped Matrix.Norms.L2Operator in
/-- **FBM1 (symbol-heavy)**: `‖H_m(q)‖ ≤ (g_h + m)⁻¹` in the `L²` operator norm. -/
theorem l2_opNorm_chamberHeavySymbol_le (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) (hm : 0 < m + ρ * internalGap w / 2) (q : Fin (n + 1) → ℝ) :
    ‖chamberHeavySymbol γ w ρ m q‖ ≤ (m + ρ * internalGap w / 2)⁻¹ := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (inv_nonneg.2 hm.le) fun y ↦ ?_
  have h1 := sq_mul_sum_norm_chamberHeavySymbol_mulVec_sq_le hγ hρ hw0 hm q y
  have h2 := sum_norm_clusterRemainder_sq_le y
  have hc : 0 < (m + ρ * internalGap w / 2) ^ 2 := pow_pos hm 2
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  linarith

/-- **FBM1 (symbol-cross), the block `D_hl = Q 𝒟 J`**: in the chamber measure,
`‖Q 𝒟_m(q) J ξ‖² ≤ c_lh² · 2 t(q) ‖ξ‖²`, `c_lh² = ((|w_{n+1}|/2)(1 + |ρ|))² / (n + 1)`. -/
theorem sum_norm_clusterRemainder_chamberSymbol_mulVec_clusterLift_sq_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (q : Fin (n + 1) → ℝ) (ξ : Unit × s → ℂ) :
    (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
        ∑ a, ‖clusterRemainder (chamberSymbol γ w ρ m q *ᵥ clusterLift ξ) a‖ ^ 2 ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) *
        (2 * wilsonT q * ∑ b, ‖ξ b‖ ^ 2) := by
  have h := sum_norm_clusterRemainder_chamberDirac_mulVec_clusterLift_sq_le
    (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) ρ (m + ρ / 2 * ∑ i, w i) hγ hγγ hw ξ
  rwa [sum_norm_photonDiff_momentumLink_sq] at h

/-- **FBM1 (symbol-cross), the block `D_lh = J* 𝒟 Q`**: in the chamber measure,
`‖J* 𝒟_m(q) Q f‖² ≤ c_lh² · 2 t(q) ‖f‖²`. -/
theorem sum_norm_clusterMean_chamberSymbol_mulVec_clusterRemainder_sq_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (q : Fin (n + 1) → ℝ)
    (f : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ b, ‖clusterMean (chamberSymbol γ w ρ m q *ᵥ clusterRemainder f) b‖ ^ 2 ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) * (2 * wilsonT q) *
        ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ * ∑ a, ‖f a‖ ^ 2) := by
  set ζ := clusterMean (chamberSymbol γ w ρ m q *ᵥ clusterRemainder f)
  have h : ‖(Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ *
      (star (clusterLift ζ) ⬝ᵥ (chamberSymbol γ w ρ m q *ᵥ clusterRemainder f))‖ ^ 2 ≤
      (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) *
        (∑ l, ∑ α, ‖photonDiff (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) ζ l α‖ ^ 2) *
          ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ * ∑ a, ‖f a‖ ^ 2) :=
    norm_clusterLift_dotProduct_chamberDirac_mulVec_clusterRemainder_sq_le
      (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) ρ (m + ρ / 2 * ∑ i, w i) hγ hγγ hw ζ f
  rw [sum_norm_photonDiff_momentumLink_sq] at h
  have hdot : ∀ (ζ' : Unit × s → ℂ) (y : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ),
      (Fintype.card (SignedPerm (Fin (n + 1))) : ℂ)⁻¹ * (star (clusterLift ζ') ⬝ᵥ y) =
        star ζ' ⬝ᵥ clusterMean y := fun ζ' y ↦ by
    rw [star_clusterLift_dotProduct, inv_mul_cancel_left₀ card_signedPerm_ne_zero]
  have hζ : star ζ ⬝ᵥ ζ = ((∑ b, ‖ζ b‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_dotProduct_self_eq]
    rfl
  rw [hdot, ← show ζ = clusterMean (chamberSymbol γ w ρ m q *ᵥ clusterRemainder f) from rfl, hζ,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  set Z := ∑ b, ‖ζ b‖ ^ 2
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ ↦ by positivity
  rcases hZ0.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : 0 ≤ (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ * ∑ a, ‖f a‖ ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
    have := wilsonT_nonneg q
    positivity
  · have h' : Z * Z ≤ Z * ((|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1) *
        (2 * wilsonT q) * ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)⁻¹ *
          ∑ a, ‖f a‖ ^ 2)) := by
      rw [← sq]
      refine h.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h' hpos

/-! ### The Schur symbol -/

/-- **The light block as a matrix**: `J* 𝒟_m(q) J = m + κ (ρ t(q) + i ∑_μ sin q_μ γ_μ)`. -/
theorem clusterMeanMatrix_mul_chamberSymbol_mul_clusterLiftMatrix
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (q : Fin (n + 1) → ℝ) :
    clusterMeanMatrix * chamberSymbol γ w ρ m q * clusterLiftMatrix =
      (m : ℂ) • (1 : Matrix (Unit × s) (Unit × s) ℂ) +
        ((w (Fin.last (n + 1)) / (2 * (n + 1)) : ℝ) : ℂ) •
          (((ρ * wilsonT q : ℝ) : ℂ) • 1 +
            Complex.I • ∑ μ, ((Real.sin (q μ) : ℝ) : ℂ) • spinLift (γ μ)) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun ξ ↦ ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    clusterLiftMatrix_mulVec, clusterMeanMatrix_mulVec,
    clusterMean_chamberSymbol_mulVec_clusterLift hw]
  simp only [add_mulVec, smul_mulVec, one_mulVec, sum_mulVec]

/-- **The vector of the Schur complement** (FBM1 Prop 2.2, proof): `u = J v - H_m D_hl v` has
`J* u = v` and `𝒟_m(q) u = J (B_m v)`. -/
theorem clusterMean_eq_and_chamberSymbol_mulVec_eq (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) (hm : 0 < m + ρ * internalGap w / 2) (q : Fin (n + 1) → ℝ)
    (v : Unit × s → ℂ) :
    clusterMean ((clusterLiftMatrix - chamberHeavySymbol γ w ρ m q * chamberSymbol γ w ρ m q *
        clusterLiftMatrix) *ᵥ v) = v ∧
      chamberSymbol γ w ρ m q *ᵥ ((clusterLiftMatrix - chamberHeavySymbol γ w ρ m q *
        chamberSymbol γ w ρ m q * clusterLiftMatrix) *ᵥ v) =
        clusterLift (chamberSchurSymbol γ w ρ m q *ᵥ v) := by
  have hJ := clusterMeanMatrix_mul_clusterLiftMatrix_unit (s := s) (n := n)
  have hA := isUnit_det_chamberSymbol_heavy hγ hρ hw0 hm q
  refine ⟨?_, ?_⟩
  · rw [← clusterMeanMatrix_mulVec, mulVec_mulVec, chamberHeavySymbol,
      mul_sub_splitHeavyInverse_mul _ hJ, one_mulVec]
  · rw [mulVec_mulVec, chamberHeavySymbol, mul_mul_sub_splitHeavyInverse_mul hJ hA,
      ← mulVec_mulVec, clusterLiftMatrix_mulVec]
    rfl

/-- `‖J* 𝒟 H 𝒟 J‖ ≤ 2 c_lh² t(q) / (m + g_h)`, the heavy correction to the light block. -/
theorem sum_norm_clusterMean_heavy_sq_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hm : 0 < m + ρ * internalGap w / 2) (q : Fin (n + 1) → ℝ) (v : Unit × s → ℂ) :
    ∑ b, ‖((clusterMeanMatrix (X := Unit) (s := s) (n := n) * chamberSymbol γ w ρ m q *
        chamberHeavySymbol γ w ρ m q * chamberSymbol γ w ρ m q * clusterLiftMatrix) *ᵥ v) b‖ ^ 2 ≤
      (2 * ((|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)) * wilsonT q /
        (m + ρ * internalGap w / 2)) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
  set c := (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)
  set g := m + ρ * internalGap w / 2
  set N : ℝ := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)
  have hJ := clusterMeanMatrix_mul_clusterLiftMatrix_unit (s := s) (n := n)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hc : 0 ≤ c := by positivity
  have ht := wilsonT_nonneg q
  set y := chamberSymbol γ w ρ m q *ᵥ clusterLift v
  set h := chamberHeavySymbol γ w ρ m q *ᵥ y
  have hmean : clusterMean h = 0 := by
    rw [← clusterMeanMatrix_mulVec, mulVec_mulVec, chamberHeavySymbol,
      mul_splitHeavyInverse _ hJ, zero_mulVec]
  have hvec : (clusterMeanMatrix (X := Unit) (s := s) (n := n) * chamberSymbol γ w ρ m q *
      chamberHeavySymbol γ w ρ m q * chamberSymbol γ w ρ m q * clusterLiftMatrix) *ᵥ v =
      clusterMean (chamberSymbol γ w ρ m q *ᵥ clusterRemainder h) := by
    rw [clusterRemainder_of_clusterMean_eq_zero hmean, ← clusterMeanMatrix_mulVec]
    simp only [← mulVec_mulVec, clusterLiftMatrix_mulVec]
    rfl
  rw [hvec]
  have h1 := sum_norm_clusterMean_chamberSymbol_mulVec_clusterRemainder_sq_le (ρ := ρ) (m := m)
    hγ hγγ hw q h
  have h2 := sq_mul_sum_norm_chamberHeavySymbol_mulVec_sq_le hγ hρ hw0 hm q y
  have h3 := sum_norm_clusterRemainder_chamberSymbol_mulVec_clusterLift_sq_le (ρ := ρ) (m := m)
    hγ hγγ hw q v
  set H := ∑ a, ‖h a‖ ^ 2
  set Y := ∑ a, ‖clusterRemainder y a‖ ^ 2
  set V := ∑ b, ‖v b‖ ^ 2
  have hH : H ≤ Y / g ^ 2 := by
    rw [le_div_iff₀ (pow_pos hm 2), mul_comm]
    exact h2
  have hY : N⁻¹ * Y ≤ c * (2 * wilsonT q * V) := h3
  calc _ ≤ c * (2 * wilsonT q) * (N⁻¹ * H) := h1
    _ ≤ c * (2 * wilsonT q) * (N⁻¹ * (Y / g ^ 2)) := by gcongr
    _ = c * (2 * wilsonT q) * (N⁻¹ * Y) / g ^ 2 := by ring
    _ ≤ c * (2 * wilsonT q) * (c * (2 * wilsonT q * V)) / g ^ 2 := by gcongr
    _ = (2 * c * wilsonT q / g) ^ 2 * V := by field_simp

open scoped Matrix.Norms.L2Operator in
/-- **FBM1 (schur-expansion)**: `B_m(q) = m + i κ γ · sin q + E_m(q)` with
`‖E_m(q)‖ ≤ (κ ρ + 2 c_lh² / (m + g_h)) t(q) ≤ K_ρ t(q)`, `K_ρ = κ ρ + 2 c_lh² / g_h`;
for the standard weights in three dimensions `κ = 1` and `K_ρ = ρ + 2 c_lh² / g_h`. -/
theorem l2_opNorm_chamberSchurSymbol_sub_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hm : 0 < m + ρ * internalGap w / 2) (q : Fin (n + 1) → ℝ) :
    ‖chamberSchurSymbol γ w ρ m q - ((m : ℂ) • 1 +
        ((w (Fin.last (n + 1)) / (2 * (n + 1)) : ℝ) : ℂ) •
          (Complex.I • ∑ μ, ((Real.sin (q μ) : ℝ) : ℂ) • spinLift (γ μ)))‖ ≤
      (w (Fin.last (n + 1)) / (2 * (n + 1)) * ρ +
        2 * ((|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)) /
          (m + ρ * internalGap w / 2)) * wilsonT q := by
  set κ := w (Fin.last (n + 1)) / (2 * (n + 1))
  have hκ : 0 ≤ κ := by have := hw0 (Fin.last (n + 1)); positivity
  have ht := wilsonT_nonneg q
  have hsplit : chamberSchurSymbol γ w ρ m q - ((m : ℂ) • 1 +
      (κ : ℂ) • (Complex.I • ∑ μ, ((Real.sin (q μ) : ℝ) : ℂ) • spinLift (γ μ))) =
      ((κ * (ρ * wilsonT q) : ℝ) : ℂ) • (1 : Matrix (Unit × s) (Unit × s) ℂ) -
        clusterMeanMatrix (X := Unit) (s := s) (n := n) * chamberSymbol γ w ρ m q *
          chamberHeavySymbol γ w ρ m q * chamberSymbol γ w ρ m q * clusterLiftMatrix := by
    rw [chamberSchurSymbol, splitSchur,
      clusterMeanMatrix_mul_chamberSymbol_mul_clusterLiftMatrix hw]
    simp only [chamberHeavySymbol, Complex.ofReal_mul, smul_add, mul_smul]
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hE := l2_opNorm_le_of_sum_norm_mulVec_sq_le (by positivity)
    (sum_norm_clusterMean_heavy_sq_le hγ hγγ hw hρ hw0 hm q)
  have h1 : ‖((κ * (ρ * wilsonT q) : ℝ) : ℂ) • (1 : Matrix (Unit × s) (Unit × s) ℂ)‖ ≤
      κ * ρ * wilsonT q := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc κ * (ρ * wilsonT q) * ‖(1 : Matrix (Unit × s) (Unit × s) ℂ)‖ ≤
          κ * (ρ * wilsonT q) * 1 := by gcongr; exact l2_opNorm_one_le
      _ = κ * ρ * wilsonT q := by ring
  calc _ ≤ κ * ρ * wilsonT q +
        2 * ((|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) ^ 2 / (n + 1)) * wilsonT q /
          (m + ρ * internalGap w / 2) := add_le_add h1 hE
    _ = _ := by ring

/-- **FBM1 (schur-realpart)**: `Re ⟨v, B_m(q) v⟩ ≥ (m + ρ c_* t(q)) |v|²` for `m ≥ 0`,
`c_* = min(w_{n+1}, λ_int) / (6 (n + 1))`. -/
theorem re_dotProduct_chamberSchurSymbol_mulVec_ge (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ)
    (hw0 : ∀ i, 0 ≤ w i) (hm0 : 0 ≤ m) (hm : 0 < m + ρ * internalGap w / 2)
    (q : Fin (n + 1) → ℝ) (v : Unit × s → ℂ) :
    (m + ρ * (min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1))) * wilsonT q) *
        ∑ b, ‖v b‖ ^ 2 ≤ (star v ⬝ᵥ (chamberSchurSymbol γ w ρ m q *ᵥ v)).re := by
  obtain ⟨hJu, hAu⟩ := clusterMean_eq_and_chamberSymbol_mulVec_eq hγ hρ hw0 hm q v
  set u := (clusterLiftMatrix - chamberHeavySymbol γ w ρ m q * chamberSymbol γ w ρ m q *
    clusterLiftMatrix) *ᵥ v
  set N : ℝ := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ)
  set cs := min (w (Fin.last (n + 1))) (internalGap w) / (6 * (n + 1))
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hre := re_star_dotProduct_chamberDirac_mulVec (0 : (Fin (n + 1) → ℤ) →+ Unit)
    (momentumLink q) hγ w ρ (m + ρ / 2 * ∑ i, w i) u
  rw [add_sub_cancel_right] at hre
  have hdot : star u ⬝ᵥ (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ
      (m + ρ / 2 * ∑ i, w i) (momentumLink q) *ᵥ u) =
      (N : ℂ) * (star v ⬝ᵥ (chamberSchurSymbol γ w ρ m q *ᵥ v)) := by
    have := hAu
    rw [chamberSymbol] at this
    rw [this, star_dotProduct_clusterLift, hJu, Complex.ofReal_natCast]
  rw [hdot, Complex.re_ofReal_mul] at hre
  have hu := sum_norm_sq_eq_card_mul_add u
  rw [hJu] at hu
  have hR0 : 0 ≤ ∑ a, ‖clusterRemainder u a‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hE := mul_sum_norm_photonDiff_sq_le_chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit)
    (momentumLink q) hw0 u
  rw [hJu, sum_norm_photonDiff_momentumLink_sq] at hE
  set V := ∑ b, ‖v b‖ ^ 2
  set E := chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit) (momentumLink q) w u
  have hE' : N * (cs * (2 * wilsonT q * V)) ≤ E := by
    have := mul_le_mul_of_nonneg_left hE hN.le
    calc N * (cs * (2 * wilsonT q * V)) ≤ N * (N⁻¹ * E) := this
      _ = E := mul_inv_cancel_left₀ hN.ne' E
  have key : N * ((m + ρ * cs * wilsonT q) * V) ≤
      N * (star v ⬝ᵥ (chamberSchurSymbol γ w ρ m q *ᵥ v)).re := by
    rw [hre, hu]
    nlinarith [mul_le_mul_of_nonneg_left hE' hρ]
  exact le_of_mul_le_mul_left key hN

end AffineSignedPerm
