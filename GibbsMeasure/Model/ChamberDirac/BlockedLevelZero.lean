/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSmallField
public import GibbsMeasure.Model.ChamberDirac.Chirality
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse

/-!
# The level-zero blocked operator

FBM1 §3.1, the first level: on the torus at unit mesh, with `L`-blocks of side `ℓ`,
`F_y(0) = D₀ + μ + b_L Π_L + i γ₅ y` (`levelZeroDirac`). This file proves FBM1
(level-zero-kernel):

  `|F_y(0)⁻¹(x, x')| ≤ C₀₀ (1 + |y|)⁻¹ e^{-a_z d(x, x')}`

(`exists_norm_levelZeroDirac_inv_apply_le`), uniformly in the torus, the mass `μ ≥ 0`, `y` and `γ₅`.

## The proof

* `re_star_dotProduct_levelZeroDirac_mulVec`:
  `Re (f, F f) = μ ‖f‖² + (ρ/2)(f, 𝓛₀ f) + b_L ‖Π_L f‖²`; the term `i γ₅ y` has zero real part.
* `mul_sum_norm_sq_le_re_levelZeroDirac`: with the chamber Poincaré inequality on the blocks,
  `Re (f, F f) ≥ c ‖f‖²`, `c = (max (1/b_L) (2 C_P ℓ²/ρ))⁻¹` (FBM1's `c_r/L`).
* `sqrt_sum_norm_sq_le_levelZeroDirac`: `‖f‖ ≤ (1 + c⁻¹)/(1 + |y|) ‖F f‖`, combining the
  coercivity with `‖F f‖ ≥ |y| ‖f‖` (`Matrix.sq_mul_re_le_re_star_mulVec_add_smul`: the
  chirality identity `F₀ᴴ = γ₅ F₀ γ₅` of `D₀ + μ + b_L Π_L`).
* The exponential weight `e^{a_z d(·, x')}` changes the operator only along the external hops and
  inside the blocks (`i γ₅ y` commutes with it), which gives the kernel bound.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1, (level-zero-kernel).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker NNReal Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The level-zero blocked operator** `F_y(0) = D + b_L Π_L + i y γ₅` (FBM1
(blocked-zero-operator), `k = 0`), `D` the zero-field chamber Dirac matrix (with the mass). -/
def levelZeroDirac {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chamberDirac p γ w ρ M (fun _ ↦ 1) + (bL : ℂ) • P + ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ)

/-- The quadratic form of a Hermitian matrix is real. -/
theorem im_star_dotProduct_mulVec_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (f : ι → ℂ) : (star f ⬝ᵥ (A *ᵥ f)).im = 0 := by
  have hstar : star f ⬝ᵥ (Aᴴ *ᵥ f) = star (star f ⬝ᵥ (A *ᵥ f)) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rw [hA.eq] at hstar
  have := congrArg Complex.im hstar
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

section Torus

variable {N : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  {γ : Fin (n + 1) → Matrix s s ℂ} (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The real part of the level-zero operator**:
`Re (f, F f) = μ ‖f‖² + (ρ/2) (f, 𝓛₀ f) + b_L ‖Π_L f‖²`. -/
theorem re_star_dotProduct_levelZeroDirac_mulVec (hγ : ∀ μ, (γ μ).IsHermitian) (m : ℝ)
    {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) {B : Type*} [DecidableEq B]
    (β : (Fin (n + 1) → ZMod N) → B) (bL y : ℝ)
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (star f ⬝ᵥ (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
      (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) bL y
        *ᵥ f)).re =
      m * ∑ a, ‖f a‖ ^ 2 + ρ / 2 * chamberEnergy p (fun _ ↦ 1) w f +
        bL * ∑ a, ‖(blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *ᵥ f) a‖ ^ 2 := by
  have hS : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hΓ.eq]
  rw [levelZeroDirac, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, Complex.add_re,
    Complex.add_re, re_star_dotProduct_chamberDirac_mulVec p (fun _ ↦ 1) hγ w ρ, smul_mulVec,
    dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul,
    star_dotProduct_mulVec_eq_of_isHermitian_of_mul_self (isHermitian_blockMean _ _)
      (blockMean_mul_self _ _), Complex.re_ofReal_mul, Complex.mul_re,
    im_star_dotProduct_mulVec_eq_zero hS]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, Complex.mul_im, zero_mul, add_zero, mul_zero, sub_self]
  rw [← RCLike.re_to_complex, RCLike.ofReal_re]
  ring

/-- **The coercivity of the level-zero operator** (FBM1 §3.1: `Re (u, F_y(0) u) ≥ (c_r/L)‖u‖²`):
with `L`-blocks the embedded cubes of side `ℓ`, `μ ≥ 0` and `b_L > 0`,
`Re (f, F f) ≥ c ‖f‖²`, `c = (max (1/b_L) (2 C_P ℓ²/ρ))⁻¹`. -/
theorem mul_sum_norm_sq_le_re_levelZeroDirac (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {m : ℝ} (hm : 0 ≤ m) {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian)
    {B : Type*} [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) {ℓ : ℕ} [NeZero ℓ]
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ)
    {bL : ℝ} (hbL : 0 < bL) (y : ℝ)
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (max (1 / bL) (2 * (chamberPoincareConst w * ℓ ^ 2) / ρ))⁻¹ * ∑ a, ‖f a‖ ^ 2 ≤
      (star f ⬝ᵥ (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
        (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) bL y
          *ᵥ f)).re := by
  set PL := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 with hPLdef
  set E := chamberEnergy p (fun _ ↦ 1) w f
  set P := ∑ a, ‖(PL *ᵥ f) a‖ ^ 2
  set R := ∑ a, ‖f a - (PL *ᵥ f) a‖ ^ 2
  set CP := chamberPoincareConst w
  have hCP : 0 ≤ CP := chamberPoincareConst_nonneg w hw0
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hw0 i])
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hP0 : 0 ≤ P := sum_nonneg fun _ _ ↦ by positivity
  have hpyth : ∑ a, ‖f a‖ ^ 2 = P + R :=
    sum_norm_sq_eq_add_of_isHermitian_of_mul_self (isHermitian_blockMean _ _)
      (blockMean_mul_self _ _) f
  have hpoin : R ≤ CP * ℓ ^ 2 * E := sum_norm_sub_blockMean_mulVec_sq_le p hw0 β hβ f
  rw [re_star_dotProduct_levelZeroDirac_mulVec p w ρ hγ m hΓ β bL y f]
  set M := max (1 / bL) (2 * (CP * ℓ ^ 2) / ρ)
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  rw [inv_mul_le_iff₀ hM, hpyth]
  have h1 : P ≤ M * (bL * P) := by
    calc P = 1 / bL * (bL * P) := by field_simp
      _ ≤ M * (bL * P) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : CP * ℓ ^ 2 * E ≤ M * (ρ / 2 * E) := by
    calc CP * ℓ ^ 2 * E = 2 * (CP * ℓ ^ 2) / ρ * (ρ / 2 * E) := by field_simp
      _ ≤ M * (ρ / 2 * E) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h3 : 0 ≤ M * (m * (P + R)) := by
    have : 0 ≤ R := sum_nonneg fun _ _ ↦ by positivity
    positivity
  nlinarith

/-- **The level-zero lower bound**: `‖f‖ ≤ (1 + M)/(1 + |y|) ‖F f‖`,
`M = max (1/b_L) (2 C_P ℓ²/ρ)` (FBM1: the coercivity for `|y|` small, `‖F f‖ ≥ |y| ‖f‖` for
`|y|` large). -/
theorem sqrt_sum_norm_sq_le_levelZeroDirac (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {m : ℝ} (hm : 0 ≤ m) {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian)
    (hΓΓ : Γ * Γ = 1) (hanti : ∀ μ, Γ * γ μ * Γ = -γ μ) {B : Type*} [DecidableEq B]
    (β : (Fin (n + 1) → ZMod N) → B) {ℓ : ℕ} [NeZero ℓ]
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ)
    {bL : ℝ} (hbL : 0 < bL) (y : ℝ)
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    √(∑ a, ‖f a‖ ^ 2) ≤ (1 + max (1 / bL) (2 * (chamberPoincareConst w * ℓ ^ 2) / ρ)) /
      (1 + |y|) * √(∑ a, ‖(levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
        (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) bL y
          *ᵥ f) a‖ ^ 2) := by
  set PL := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 with hPLdef
  set F := levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ PL bL y with hFdef
  set M := max (1 / bL) (2 * (chamberPoincareConst w * ℓ ^ 2) / ρ) with hMdef
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  set X := √(∑ a, ‖f a‖ ^ 2)
  set Y := √(∑ a, ‖(F *ᵥ f) a‖ ^ 2)
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = ∑ a, ‖f a‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)
  have hY2 : Y ^ 2 = ∑ a, ‖(F *ᵥ f) a‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)
  -- the coercivity: `X ≤ M Y`
  have h1 : X ≤ M * Y := by
    have hc := mul_sum_norm_sq_le_re_levelZeroDirac p w ρ hγ hρ hw0 hm hΓ β hβ hbL y f
    have hCS : (star f ⬝ᵥ (F *ᵥ f)).re ≤ X * Y := by
      refine (Complex.re_le_norm _).trans ((norm_star_dotProduct_le f (F *ᵥ f)).trans
        (le_of_eq ?_))
      rw [re_star_dotProduct_self, re_star_dotProduct_self]
    rw [← hX2] at hc
    have h2 : X ^ 2 ≤ M * (X * Y) := by
      have := hc.trans hCS
      rw [inv_mul_le_iff₀ hM] at this
      exact this
    rcases hX0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · nlinarith
  -- the resolvent bound: `|y| X ≤ Y`
  have h2 : |y| * X ≤ Y := by
    set S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := 1 ⊗ₖ Γ with hSdef
    have hS : Sᴴ = S := by
      simp only [hSdef, conjTranspose_kronecker, conjTranspose_one, hΓ.eq]
    have hSS : S * S = 1 := by
      simp only [hSdef, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
    have hSL : S * PL = PL * S := kronecker_one_mul_blockMean _ _ Γ
    have hK : (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) + (bL : ℂ) • PL)ᴴ =
        S * (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) + (bL : ℂ) • PL) * S := by
      rw [conjTranspose_add, conjTranspose_smul, (isHermitian_blockMean _ _).eq,
        ← one_kronecker_mul_chamberDirac_mul_one_kronecker_eq_conjTranspose p w ρ _ _ hγ hΓΓ
          hanti, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hSL,
        Matrix.mul_assoc PL, hSS, Matrix.mul_one, Complex.star_def, Complex.conj_ofReal]
    have h := sq_mul_re_le_re_star_mulVec_add_smul hS hSS hK y f
    simp only [← RCLike.re_to_complex, re_star_dotProduct_self] at h
    have hF : chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) + (bL : ℂ) • PL +
        ((y : ℂ) * Complex.I) • S = F := rfl
    rw [hF, ← hX2, ← hY2] at h
    have h3 : (|y| * X) ^ 2 ≤ Y ^ 2 := by
      rw [mul_pow, sq_abs]
      exact h
    nlinarith [mul_nonneg (abs_nonneg y) hX0]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

end Torus

/-! ### The kernel -/

section Kernel

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 (level-zero-kernel)**: on the torus at unit mesh with `L`-blocks the embedded cubes
of side `ℓ`, for `μ ≥ 0`, every real `y` and every `γ₅ = Γ` (Hermitian, `Γ² = 1`,
anticommuting with the `γ_μ`), the level-zero operator is invertible and
`|F_y(0)⁻¹(x, x')| ≤ C₀₀ (1 + |y|)⁻¹ e^{-a_z d(x, x')}`, `d` the `ℓ¹` distance of the torus
between the photon sites, with `C₀₀` and `a_z > 0` depending only on the dimension, the spins,
the weights, `ρ`, `ℓ` and `b_L` (not on `Γ`). -/
theorem exists_norm_levelZeroDirac_inv_apply_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) :
    ∃ C₀₀, 0 ≤ C₀₀ ∧ ∃ az > 0, ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m → ∀ y : ℝ,
      IsUnit (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y) ∧
        ∀ x x', ‖(levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y)⁻¹ x x'‖ ≤ C₀₀ * (1 + |y|)⁻¹ * Real.exp (-(az * torusDist x.1.1 x'.1.1)) := by
  set M := max (1 / bL) (2 * (chamberPoincareConst w * ℓ ^ 2) / ρ) with hMdef
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  have hcw : 0 ≤ cw := by positivity
  set K₁ := (1 + M) * (Real.exp 1 * cw + bL * ((n + 1) * ℓ * Real.exp ((n + 1) * ℓ)))
    with hK₁def
  have hK₁ : 0 ≤ K₁ := by positivity
  set az := min 1 (1 / (2 * (K₁ + 1))) with hazdef
  have haz0 : 0 < az := lt_min one_pos (by positivity)
  have haz1 : az ≤ 1 := min_le_left _ _
  have hazK : K₁ * az ≤ 1 / 2 := by
    have h := min_le_right 1 (1 / (2 * (K₁ + 1)))
    calc K₁ * az ≤ K₁ * (1 / (2 * (K₁ + 1))) := mul_le_mul_of_nonneg_left h hK₁
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hexp : ∀ t : ℝ, 0 ≤ t → Real.exp t - 1 ≤ t * Real.exp t := fun t _ ↦ by
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
    nlinarith
  refine ⟨2 * (1 + M), by positivity, az, haz0, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm
    y ↦ ?_⟩
  set PL := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 with hPLdef
  set F := levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ PL bL y with hFdef
  have hlow := sqrt_sum_norm_sq_le_levelZeroDirac p w ρ hγ hρ hw0 hm hΓ hΓΓ hanti β hβ hbL y
  set Ky := (1 + M) / (1 + |y|) with hKydef
  have hKy0 : 0 ≤ Ky := by positivity
  have hKyM : Ky ≤ 1 + M := div_le_self (by positivity) (by linarith [abs_nonneg y])
  -- invertibility
  have hU : IsUnit F := by
    rw [← mulVec_injective_iff_isUnit]
    intro u v huv
    have h := hlow (u - v)
    rw [mulVec_sub, huv, sub_self] at h
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero, Real.sqrt_zero, mul_zero] at h
    have h0 : ∑ a, ‖(u - v) a‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero (sum_nonneg fun _ _ ↦ by positivity)).1 (le_antisymm h
        (Real.sqrt_nonneg _))
    funext a
    have := (sum_eq_zero_iff_of_nonneg fun a _ ↦ by positivity).1 h0 a (mem_univ a)
    simpa [sub_eq_zero] using this
  refine ⟨hU, fun x x' ↦ ?_⟩
  -- the weight
  set ψ : (Fin (n + 1) → ZMod N) → ℝ := fun t ↦ az * torusDist t x'.1.1 with hψdef
  set Dp := diagonal (fun z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    (Real.exp (ψ z.1.1) : ℂ)) with hDpdef
  set Dm := diagonal (fun z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    (Real.exp (-ψ z.1.1) : ℂ)) with hDmdef
  have hDmDp : Dm * Dp = 1 := by
    rw [hDmdef, hDpdef, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hDpDm : Dp * Dm = 1 := by
    rw [hDmdef, hDpdef, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  -- the conjugation error
  set S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := 1 ⊗ₖ Γ with hSdef
  have hDS : Dp * S * Dm = S := by
    rw [hSdef, hDpdef, diagonal_mul_kronecker_one
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (Real.exp (ψ v.1) : ℂ)) Γ,
      Matrix.mul_assoc, ← hDpdef, hDpDm, Matrix.mul_one]
  have hstep : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      |ψ (chamberNeighbor p v (Fin.last (n + 1))).1 - ψ v.1| ≤ az := fun v ↦ by
    simp only [hψdef]
    rw [← mul_sub, abs_mul, abs_of_pos haz0]
    refine mul_le_of_le_one_right haz0.le ?_
    have h1 := torusDist_chamberNeighbor_last_le hp v
    have h2 := torusDist_triangle v.1 (chamberNeighbor p v (Fin.last (n + 1))).1 x'.1.1
    have h3 := torusDist_triangle (chamberNeighbor p v (Fin.last (n + 1))).1 v.1 x'.1.1
    rw [torusDist_comm (chamberNeighbor p v (Fin.last (n + 1))).1 v.1] at h3
    rw [abs_le]
    constructor <;> linarith
  have hblk : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      |ψ v.1 - ψ v'.1| ≤ az * ((n + 1) * ℓ) := fun v v' h ↦ by
    obtain ⟨k₀, -, hk⟩ := hβ v.1
    have h1 : v.1 ∈ photonCube p k₀ ℓ := by rw [← hk]; simp
    have h2 : v'.1 ∈ photonCube p k₀ ℓ := by rw [← hk]; simp [h]
    have hd := torusDist_le_of_mem_photonCube hp h1 h2
    simp only [hψdef]
    rw [← mul_sub, abs_mul, abs_of_pos haz0]
    refine mul_le_mul_of_nonneg_left ?_ haz0.le
    have h3 := torusDist_triangle v.1 v'.1 x'.1.1
    have h4 := torusDist_triangle v'.1 v.1 x'.1.1
    rw [torusDist_comm v'.1 v.1] at h4
    rw [abs_le]
    constructor <;> linarith
  have hE : ‖Dp * F * Dm - F‖ ≤ (Real.exp az - 1) * cw +
      bL * (Real.exp (az * ((n + 1) * ℓ)) - 1) := by
    have hsplit : Dp * F * Dm - F =
        (Dp * chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) * Dm -
          chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)) +
        (bL : ℂ) • (Dp * PL * Dm - PL) + ((y : ℂ) * Complex.I) • (Dp * S * Dm - S) := by
      simp only [hFdef, levelZeroDirac, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub]
      abel
    rw [hsplit, hDS, sub_self, smul_zero, add_zero]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact l2_opNorm_exp_conj_chamberDirac_sub_le p w ρ _ (fun _ ↦ 1) hγ hγγ ψ haz0.le hstep
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hbL.le]
      exact mul_le_mul_of_nonneg_left (l2_opNorm_exp_conj_blockMean_sub_le (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1
        (fun v ↦ ψ v.1) (by positivity) hblk) hbL.le
  have hsmall : Ky * ((Real.exp az - 1) * cw + bL * (Real.exp (az * ((n + 1) * ℓ)) - 1)) ≤
      1 / 2 := by
    have e1 : Real.exp az - 1 ≤ az * Real.exp 1 :=
      (hexp az haz0.le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 haz1) haz0.le)
    have ha : 0 ≤ az * ((n + 1) * ℓ) := by positivity
    have e2 : Real.exp (az * ((n + 1) * ℓ)) - 1 ≤ az * ((n + 1) * ℓ) * Real.exp ((n + 1) * ℓ) :=
      (hexp _ ha).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_of_le_one_left (by positivity) haz1)) ha)
    have hnn : 0 ≤ (Real.exp az - 1) * cw + bL * (Real.exp (az * ((n + 1) * ℓ)) - 1) :=
      add_nonneg (mul_nonneg (by linarith [Real.one_le_exp haz0.le]) hcw)
        (mul_nonneg hbL.le (by linarith [Real.one_le_exp ha]))
    calc _ ≤ (1 + M) * (az * Real.exp 1 * cw + bL * (az * ((n + 1) * ℓ) *
          Real.exp ((n + 1) * ℓ))) :=
          mul_le_mul hKyM (add_le_add (mul_le_mul_of_nonneg_right e1 hcw)
            (mul_le_mul_of_nonneg_left e2 hbL.le)) hnn (by positivity)
      _ = K₁ * az := by rw [hK₁def]; ring
      _ ≤ 1 / 2 := hazK
  -- the weighted lower bound
  have hFψ : ∀ u, √(∑ a, ‖u a‖ ^ 2) ≤ 2 * Ky * √(∑ a, ‖((Dp * F * Dm) *ᵥ u) a‖ ^ 2) := by
    intro u
    have h := sqrt_sum_norm_sq_le_two_mul_of_l2_opNorm_le hKy0 hlow hE hsmall u
    rwa [add_sub_cancel] at h
  -- the column of the inverse
  set e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ := Pi.single x' 1
    with hedef
  set u := (Dp * F⁻¹ * Dm) *ᵥ e with hudef
  have hFu : (Dp * F * Dm) *ᵥ u = e := by
    rw [hudef, mulVec_mulVec]
    have : Dp * F * Dm * (Dp * F⁻¹ * Dm) = 1 := by
      calc Dp * F * Dm * (Dp * F⁻¹ * Dm) = Dp * F * (Dm * Dp) * F⁻¹ * Dm := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hDmDp, Matrix.mul_one, Matrix.mul_assoc Dp,
              mul_nonsing_inv F ((isUnit_iff_isUnit_det F).1 hU), Matrix.mul_one, hDpDm]
    rw [this, one_mulVec]
  have hu := hFψ u
  rw [hFu] at hu
  have he : √(∑ a, ‖e a‖ ^ 2) = 1 := by
    rw [hedef, sum_eq_single x' (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  rw [he, mul_one] at hu
  have h1 : Dm *ᵥ e = Pi.single x' ((Real.exp (-ψ x'.1.1) : ℂ)) := by
    funext z
    rw [hDmdef, mulVec_diagonal, hedef]
    by_cases hz : z = x'
    · subst hz
      simp
    · simp [Pi.single_eq_of_ne hz]
  have hux : u x = (Real.exp (ψ x.1.1) : ℂ) * (F⁻¹ x x' * (Real.exp (-ψ x'.1.1) : ℂ)) := by
    rw [hudef, ← mulVec_mulVec, ← mulVec_mulVec, h1, hDpdef, mulVec_diagonal, mulVec_single]
    rfl
  have hψx' : ψ x'.1.1 = 0 := by simp [hψdef, torusDist_self]
  rw [hψx', neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at hux
  have hux' : ‖u x‖ ≤ 2 * Ky := by
    refine le_trans ?_ hu
    exact (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)).2
      (single_le_sum (f := fun a ↦ ‖u a‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ x))
  have hFx : F⁻¹ x x' = (Real.exp (-ψ x.1.1) : ℂ) * u x := by
    rw [hux, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  rw [hFx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-ψ x.1.1) * ‖u x‖ ≤ Real.exp (-ψ x.1.1) * (2 * Ky) :=
        mul_le_mul_of_nonneg_left hux' (Real.exp_pos _).le
    _ = 2 * (1 + M) * (1 + |y|)⁻¹ * Real.exp (-(az * torusDist x.1.1 x'.1.1)) := by
        rw [hKydef, hψdef]
        ring

end Kernel

end AffineSignedPerm
