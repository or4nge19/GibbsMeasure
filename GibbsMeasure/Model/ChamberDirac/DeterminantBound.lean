/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ConnectionMap
public import GibbsMeasure.Mathlib.Analysis.Matrix.Determinant

/-!
# Strip bounds for chamber determinants

The chamber hopping entries and the finite Leibniz expansion bound the complex determinant
uniformly in the real background link field. Only the imaginary external connection enters
its strip bound.
-/

@[expose] public section

noncomputable section

open Matrix Finset CubicalCell AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- The sum of the norms of all the bond hopping entries. -/
def hoppingMass : ℝ :=
  ∑ r : SignedPerm (Fin (n + 1)), ∑ i, ∑ σ, ∑ τ, ‖bondHopping γ w ρ r i σ τ‖

omit [DecidableEq X] [Fintype X] in
theorem norm_bondPhaseC_le {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hz : ∀ b, ‖z b‖ ≤ R ∧ ‖(z b)⁻¹‖ ≤ R) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖bondPhaseC p z x i‖ ≤ R := by
  unfold bondPhaseC
  split_ifs
  · exact (hz _).1
  · exact (hz _).2
  · simpa using hR

omit [Fintype X] in
/-- **The entries of the complex chamber Dirac matrix are bounded** when the link phases and
their inverses are: `‖𝒟 a b‖ ≤ |M| + R · hoppingMass`. -/
theorem norm_chamberDiracC_apply_le (M : ℝ) {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {R : ℝ}
    (hR : 1 ≤ R) (hz : ∀ b, ‖z b‖ ≤ R ∧ ‖(z b)⁻¹‖ ≤ R)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    ‖chamberDiracC p γ w ρ M z a b‖ ≤ |M| + R * hoppingMass γ w ρ := by
  rw [chamberDiracC_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · simp
    · simp
  · refine (norm_sum_le _ _).trans ?_
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    calc ∑ i, ‖if chamberNeighbor p a.1 i = b.1 then
          bondPhaseC p z a.1 i * bondHopping γ w ρ a.1.2 i a.2 b.2 else 0‖
        ≤ ∑ i, R * ‖bondHopping γ w ρ a.1.2 i a.2 b.2‖ := sum_le_sum fun i _ ↦ by
          split_ifs
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (norm_bondPhaseC_le p hR hz _ _) (norm_nonneg _)
          · rw [norm_zero]
            positivity
      _ = R * ∑ i, ‖bondHopping γ w ρ a.1.2 i a.2 b.2‖ := by rw [mul_sum]
      _ ≤ R * hoppingMass γ w ρ := by
        refine mul_le_mul_of_nonneg_left ?_ hR0
        calc ∑ i, ‖bondHopping γ w ρ a.1.2 i a.2 b.2‖
            ≤ ∑ i, ∑ σ, ∑ τ, ‖bondHopping γ w ρ a.1.2 i σ τ‖ := sum_le_sum fun i _ ↦
              (single_le_sum (f := fun τ ↦ ‖bondHopping γ w ρ a.1.2 i a.2 τ‖)
                (fun _ _ ↦ norm_nonneg _) (mem_univ b.2)).trans
                (single_le_sum (f := fun σ ↦ ∑ τ, ‖bondHopping γ w ρ a.1.2 i σ τ‖)
                  (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ a.2))
          _ ≤ hoppingMass γ w ρ :=
              single_le_sum (f := fun r : SignedPerm (Fin (n + 1)) ↦
                ∑ i, ∑ σ, ∑ τ, ‖bondHopping γ w ρ r i σ τ‖)
                (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
                  norm_nonneg _) (mem_univ a.1.2)


omit [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- Unit-modulus real background phases do not affect the strip bound. The inverse phase has
the same bound because it changes the sign of the imaginary connection. -/
theorem norm_mul_expLinkC_le (q : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {a : CubicalCell X (Fin (n + 1)) 1 → ℂ} {R : ℝ}
    (ha : ∀ b, |(a b).im| ≤ R) (b : CubicalCell X (Fin (n + 1)) 1) :
    ‖(u b : ℂ) * expLinkC q a b‖ ≤ Real.exp (|q| * R) ∧
      ‖((u b : ℂ) * expLinkC q a b)⁻¹‖ ≤ Real.exp (|q| * R) := by
  have hre : (Complex.I * q * a b).re = -(q * (a b).im) := by
    simp [Complex.mul_re]
  have h := mul_le_mul_of_nonneg_left (ha b) (abs_nonneg q)
  rw [← abs_mul] at h
  constructor
  · rw [norm_mul, Circle.norm_coe, one_mul, expLinkC, Complex.norm_exp, hre,
      Real.exp_le_exp]
    exact (neg_le_abs _).trans h
  · rw [norm_inv, norm_mul, Circle.norm_coe, one_mul, expLinkC, Complex.norm_exp,
      ← Real.exp_neg, hre, neg_neg, Real.exp_le_exp]
    exact (le_abs_self _).trans h

/-- The finite Leibniz expansion gives a uniform strip bound for the actual complex chamber
determinant, for every real connection and twist (encoded by the arbitrary circle field `u`). -/
theorem norm_det_chamberDiracC_mul_expLinkC_le (M q : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {a : CubicalCell X (Fin (n + 1)) 1 → ℂ} (ha : ∀ b, |(a b).im| ≤ R) :
    ‖(chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ) * expLinkC q a b)).det‖ ≤
      (Fintype.card ((X × SignedPerm (Fin (n + 1))) × s)).factorial *
        (|M| + Real.exp (|q| * R) * hoppingMass γ w ρ) ^
          Fintype.card ((X × SignedPerm (Fin (n + 1))) × s) :=
  Matrix.norm_det_le_of_norm_apply_le fun i j ↦
    norm_chamberDiracC_apply_le p γ w ρ M
      (Real.one_le_exp (mul_nonneg (abs_nonneg _) hR)) (norm_mul_expLinkC_le q u ha) i j

/-- The chamber determinant is entire in all complex external link values. Backward bonds
use inverses of nowhere-zero exponential phases. -/
theorem differentiable_det_chamberDiracC_mul_expLinkC (M q : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    Differentiable ℂ fun a : CubicalCell X (Fin (n + 1)) 1 → ℂ ↦
      (chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ) * expLinkC q a b)).det := by
  have hz (b : CubicalCell X (Fin (n + 1)) 1) :
      Differentiable ℂ fun a : CubicalCell X (Fin (n + 1)) 1 → ℂ ↦
        (u b : ℂ) * expLinkC q a b :=
    (((differentiable_apply b).const_mul _).cexp).const_mul _
  have hn (a : CubicalCell X (Fin (n + 1)) 1 → ℂ) (b) :
      (u b : ℂ) * expLinkC q a b ≠ 0 :=
    mul_ne_zero (Circle.coe_ne_zero _) (expLinkC_ne_zero _ _ _)
  have he (i j : (X × SignedPerm (Fin (n + 1))) × s) :
      Differentiable ℂ fun a : CubicalCell X (Fin (n + 1)) 1 → ℂ ↦
        chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ) * expLinkC q a b) i j := by
    simp only [chamberDiracC_apply]
    refine (differentiable_const _).sub (Differentiable.fun_sum fun k _ ↦ ?_)
    split_ifs
    · refine Differentiable.mul ?_ (differentiable_const _)
      unfold bondPhaseC
      split_ifs
      · exact hz _
      · exact (hz _).inv fun a ↦ hn a _
      · exact differentiable_const _
    · exact differentiable_const _
  classical
  simp only [Matrix.det_apply]
  refine Differentiable.fun_sum fun σ _ ↦ ?_
  have hp (t : Finset ((X × SignedPerm (Fin (n + 1))) × s)) :
      Differentiable ℂ fun a : CubicalCell X (Fin (n + 1)) 1 → ℂ ↦
        ∏ i ∈ t, chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ) * expLinkC q a b) (σ i) i := by
    induction t using Finset.induction with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.prod_insert hi]
      exact (he (σ i) i).mul ih
  exact (hp Finset.univ).const_smul _

/-- For a fixed complex external connection the determinant is continuous in the compact
real background field, including arbitrary twists. -/
theorem continuous_det_chamberDiracC_mul_expLinkC (M q : ℝ)
    (a : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      (chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ) * expLinkC q a b)).det := by
  have hz (b : CubicalCell X (Fin (n + 1)) 1) :
      Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
        (u b : ℂ) * expLinkC q a b :=
    (continuous_subtype_val.comp (continuous_apply b)).mul continuous_const
  have he : Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ) * expLinkC q a b) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [chamberDiracC_apply]
    refine continuous_const.sub (continuous_finsetSum _ fun k _ ↦ ?_)
    split_ifs
    · refine Continuous.mul ?_ continuous_const
      unfold bondPhaseC
      split_ifs
      · exact hz _
      · exact (hz _).inv₀ fun u ↦ mul_ne_zero (Circle.coe_ne_zero _)
          (expLinkC_ne_zero _ _ _)
      · exact continuous_const
    · exact continuous_const
  exact he.matrix_det

omit [Fintype X] [Fintype s] in
/-- Complex external transport restricts to the original circle-valued transport on real
connections, for every real background field. -/
theorem chamberDiracC_mul_expLinkC_ofReal (M q : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (a : CubicalCell X (Fin (n + 1)) 1 → ℝ) :
    chamberDiracC p γ w ρ M (fun b ↦ (u b : ℂ) * expLinkC q (fun b ↦ (a b : ℂ)) b) =
      chamberDirac p γ w ρ M (u * fun b ↦ Circle.exp (q * a b)) := by
  rw [← chamberDiracC_coe]
  congr 1
  funext b
  simp only [expLinkC, Pi.mul_apply, Circle.coe_mul, Circle.coe_exp, Complex.ofReal_mul]
  congr 2
  ring

end AbelianGauge
