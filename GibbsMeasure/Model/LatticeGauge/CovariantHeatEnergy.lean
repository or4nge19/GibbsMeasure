/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantHeatDomination

/-!
# Weighted energy of the covariant Dirichlet heat semigroup

On a finite additive group `X` with unit steps `e : ι → X`, let `U` be a gauge field with values in
the unitaries of `𝔼 →L[ℂ] 𝔼`, `𝔼 = EuclideanSpace ℂ κ`, `D` the covariant difference matrix
(`covariantDiffMatrix`), `S` a set of sites, `P = diag 1_S`, and `p_t = exp (-t P Dᴴ D P) v` the
Dirichlet covariant heat semigroup. With a weight exponent `σ(t)` and a distance-like function `r`,
write `F(t) = ∑_y e^{σ(t) r(y)} ‖p_t(y)‖²` and `E(t) = ∑_b e^{σ(t) r(b₋)} ‖(D p_t)(b)‖²` (`b₋` the
tail of the bond `b`, `d = card ι`). This file proves:

* `sum_mul_norm_sq_covariantDiffMatrix_mulVec_le`: the static weighted energy inequality
  `∑_b ω(b₋) ‖(D p)(b)‖² ≤ 2 Re ⟨ω p, Dᴴ D p⟩ + q d a² ∑_y ω(y) ‖p(y)‖²` for a weight `ω ≥ 0` with
  `|ω(y + e_μ) - ω(y)| ≤ a ω(y)` and `ω(y) ≤ q ω(y + e_μ)`;
* `hasDerivAt_sum_exp_mul_norm_sq_dirichlet_covariantHeat_add_le`: the differential inequality
  `F' + E ≤ 4 e^{σ} d σ² F` when `σ' ≤ 0`, `0 ≤ σ ≤ 1`, `r ≥ 0` and `|r(y + e_μ) - r(y)| ≤ 1`
  (from the derivative of a matrix heat semigroup, `hasDerivAt_exp_neg_smul_mulVec_apply`, and the
  support preservation `exp_neg_smul_dirichlet_mulVec_apply_eq_zero`);
* `integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_le`: at `σ(t) = (4 √(t + 1))⁻¹`,
  a bound `√(t + 1)^m F(t) ≤ A` on `[0, T]` gives
  `∫_0^T √(t + 1)^{m + 1} E(t) dt ≤ A + (m + 1 + 2 d) A √(T + 1)`, by integrating a differential
  inequality for `√(t + 1)^{m + 1} F(t) - (m + 1 + 2 d) A √(t + 1)` (no dyadic decomposition of
  the time axis);
* on the torus `(ℤ/n)^ι`, from `x ∈ S`, with `r = |· - x|` (`torusDist`) and `0 ≤ T ≤ n²`:
  `sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le`
  (`√(t + 1)^d F(t) ≤ 30^d ‖c‖²` for the kernel `p_t = exp (-t P Dᴴ D P) δ_x c`),
  `integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le`
  (`∫_0^T √(t + 1)^{d + 1} E(t) dt ≤ 30^d ‖c‖² (1 + (3 d + 1) √(T + 1))`) and the integrated bond
  `ℓ¹` norm of the heat gradient, `integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le`:
  `∫_0^T ∑_b ‖(D p_t)(b)‖ dt ≤ (3 d + 1) 30^d √(T + 1) ‖c‖`; at `T = R²`, `1 ≤ R ≤ n`,
  `integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le_mul` gives
  `≤ 2 (3 d + 1) 30^d R ‖c‖`. These are time-integrated bounds; no pointwise-in-time bound of the
  heat gradient is asserted.
* off the diagonal, on the torus, for `ρ ≥ 0`:
  `pow_mul_sum_filter_norm_sq_covariantHeat_single_le`
  (`ρ^d ∑_{|y - x| ≥ ρ} ‖p_t(y)‖² ≤ d! 120^d ‖c‖²` for `0 ≤ t ≤ n²`) and, for `ρ > 0`,
  `pow_mul_sq_integral_sqrt_sum_filter_norm_sq_covariantDiff_heat_single_le`
  (`ρ^d (∫_0^T (∑_{|b₋ - x| ≥ ρ} ‖(D p_t)(b)‖²)^{1/2} dt)² ≤ 2 (3 d + 2) d! 120^d (T + 1) ‖c‖²`),
  from the tail bound `pow_mul_sum_filter_le_factorial_mul_sum_exp_mul` and the abstract
  `pow_mul_sq_integral_sqrt_le_of_pow_mul_le`;
* for a local estimate from the heat semigroup: `sqrt_pow_mul_sum_norm_sq_covariantHeat_single_le`
  (`√(t + 1)^d ∑_y ‖p_t(y)‖² ≤ 10^d ‖c‖²`), `sum_norm_covariantHeat_single_le`
  (`∑_y ‖p_t(y)‖ ≤ ‖c‖`), the paired Duhamel formula of a Hermitian heat semigroup
  `star_dotProduct_eq_add_integral_exp_neg_smul` and `isHermitian_dirichlet_conjTranspose_mul_self`;
* the cutoff algebra of a local estimate: the product rule
  `euclideanField_covariantDiffMatrix_mulVec_mul`, `star_dotProduct_dirichlet_mulVec_eq`
  (`⟨p, P Dᴴ D P q⟩ = ⟨D p, D q⟩` for `p`, `q` supported in `S`) and the localized pairing identity
  `star_dotProduct_covariantDiffMatrix_mulVec_mul_eq`, in which only the cutoff is differenced and
  never the source `J`; its five terms are bounded in
  `norm_star_dotProduct_covariantDiffMatrix_mulVec_mul_le`, and on the torus, at the cutoff
  `torusCutoff W r x` (whose differences live at distance `≥ r - W` from `x`,
  `sub_le_torusDist_of_torusCutoff_add_single_ne`), in
  `norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le`;
* estimates at `x` of a solution of `(Dᴴ D u)(y) = (Dᴴ J)(y) + f(y)` on `S ∩ {χ ≠ 0}`, in which no
  derivative, Hölder norm or curl of `J` enters:
  `norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_local` bounds `‖u(x)‖` by `‖u‖₂` on
  `{χ ≠ 0}`, `‖J‖_∞`, `‖f‖_∞` and the `L²` norms of `D u` and `u(b₊)` over the whole outer tail
  `|b₋ - x| ≥ r - W` (initial term `norm_star_dotProduct_covariantHeat_torusCutoff_mul_le`, Duhamel
  integral `norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le`, comparison
  `intervalIntegral_le_mul_add_add_mul`);
  `norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus` reads the norms of `u` only on
  a set of bonds containing those where `χ` changes
  (`norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le_annulus`,
  `norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le_annulus`); both ends of such a
  bond lie within `#ι (r + W - 1) + 1` of `x` (`torusDist_le_add_one_of_torusCutoff_ne_zero_or`);
  and `norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball` is the bound in ball norms:
  for `1 ≤ R ≤ n` and the equation on `S ∩ B_R(x)`,
  `‖u(x)‖ ≤ A_d R^{-d/2} ‖u‖_{2, B_R} + B_d R^{1 - d/2} ‖D u‖_{2, B_R} + C_d R ‖J‖_∞ + R² ‖f‖_∞`
  with explicit `A_d`, `B_d`, `C_d` depending on `d` only (cutoff `torusCutoff W (3 W) x` at
  `W = ⌊R / (8 d)⌋`; arithmetic `le_ball_bound_of_le_annulus_bound`, small `R`
  `le_ball_bound_of_le_of_pow_le`). An `example` after it holds every premise of the ball
  theorem jointly at a curved shear field (square holonomy `-1`), with the rough source `J = D u`.

No smallness or regularity of the connection is assumed, the set `S` is arbitrary, and no bound
depends on the fibre dimension. The generic facts used on the way (the entrywise derivative of a
matrix heat semigroup, a weighted arithmetic-geometric mean inequality for finite sums, the
integral of `(t + 1)^{-1/2}`, an interval-integral comparison, and the two inequalities
`sqrt_le_mul_add_inv_mul_of_le_mul`, `sq_le_four_mul_mul_of_forall_le_mul_add_div`) are collapse
candidates for the Mathlib staging tree.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-- **The derivative of a matrix heat semigroup, entrywise**: for a square complex matrix `K`, a
vector `v` and an index `q`, `d/dt (exp (-t K) v)(q) = -((K exp (-t K) v)(q))` (the derivative of
the exponential, `hasDerivAt_exp_smul_const'`, in the complete normed algebra of matrices with the
`ℓ^∞` operator norm, read entrywise). -/
theorem hasDerivAt_exp_neg_smul_mulVec_apply {Z : Type*} [Fintype Z] [DecidableEq Z]
    (K : Matrix Z Z ℂ) (v : Z → ℂ) (t : ℝ) (q : Z) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((-s) • K) *ᵥ v) q)
      (-(K *ᵥ (NormedSpace.exp ((-t) • K) *ᵥ v)) q) t := by
  have hE : NormedSpace.exp ((-t) • K) = NormedSpace.exp (t • -K) := by rw [neg_smul, smul_neg]
  have key : ∀ E : Matrix Z Z ℂ, ∑ j, ((-K) * E) q j * v j = (-(K *ᵥ (E *ᵥ v))) q := by
    intro E
    simp only [Pi.neg_apply, mulVec, dotProduct, Matrix.mul_apply, Matrix.neg_apply, neg_mul,
      sum_neg_distrib, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  let _ := Matrix.linftyOpNormedRing (n := Z) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Z) (α := ℂ) (R := ℝ)
  have _ : CompleteSpace (Matrix Z Z ℂ) := inferInstanceAs (CompleteSpace (Z → Z → ℂ))
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-K) t
  have hij : ∀ j, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • -K) q j)
      (((-K) * NormedSpace.exp (t • -K)) q j) t := fun j ↦
    hasDerivAt_pi.1 (hasDerivAt_pi.1 h q) j
  have hs := HasDerivAt.fun_sum (u := univ) fun j _ ↦ (hij j).mul_const (v j)
  have hfun : (fun s : ℝ ↦ (NormedSpace.exp ((-s) • K) *ᵥ v) q) =
      fun s ↦ ∑ j ∈ univ, NormedSpace.exp (s • -K) q j * v j := by
    funext s
    rw [neg_smul, ← smul_neg]
    rfl
  rw [hfun]
  convert hs using 1
  exact (congrArg (fun E ↦ (-(K *ᵥ (E *ᵥ v))) q) hE).trans (key _).symm

variable {X ι κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The static weighted energy inequality of the covariant difference**: for a weight `ω ≥ 0`
with `|ω(y + e_μ) - ω(y)| ≤ a ω(y)` and `ω(y) ≤ q ω(y + e_μ)` and any field `p`,
`∑_b ω(b₋) ‖(D p)(b)‖² ≤ 2 Re ⟨ω p, Dᴴ D p⟩ + q d a² ∑_y ω(y) ‖p(y)‖²` (`d = card ι`): on a bond,
`D(ω p)_b = ω(b₋) (D p)_b + (ω(b₊) - ω(b₋)) U_b p(b₊)`, and the cross term is absorbed by
`ω(b₋) (‖(D p)_b‖ - a ‖p(b₊)‖)² ≥ 0`. For every unitary gauge field `U`. -/
theorem sum_mul_norm_sq_covariantDiffMatrix_mulVec_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (ω : X → ℝ) {a q : ℝ}
    (hω0 : ∀ y, 0 ≤ ω y) (hωa : ∀ y μ, |ω (y + e μ) - ω y| ≤ a * ω y)
    (hωq : ∀ y μ, ω y ≤ q * ω (y + e μ)) (p : X × κ → ℂ) :
    ∑ b : X × ι, ω b.1 * ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b‖ ^ 2 ≤
      2 * RCLike.re (star (fun z : X × κ ↦ (ω z.1 : ℂ) * p z) ⬝ᵥ
        (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ p)) +
      q * Fintype.card ι * a ^ 2 * ∑ y, ω y * ‖euclideanField p y‖ ^ 2 := by
  set D := covariantDiffMatrix e (fun _ _ ↦ True) U with hD
  set w : X × κ → ℂ := fun z ↦ (ω z.1 : ℂ) * p z with hw
  have hadj : star w ⬝ᵥ ((Dᴴ * D) *ᵥ p) = star (D *ᵥ w) ⬝ᵥ (D *ᵥ p) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  have hwf : ∀ z, euclideanField w z = (ω z : ℂ) • euclideanField p z := fun z ↦ by
    ext i
    simp [euclideanField, hw]
  have hb : ∀ y μ, ω y * ‖euclideanField (D *ᵥ p) (y, μ)‖ ^ 2 ≤
      2 * RCLike.re (inner ℂ (euclideanField (D *ᵥ w) (y, μ)) (euclideanField (D *ᵥ p) (y, μ))) +
        q * a ^ 2 * (ω (y + e μ) * ‖euclideanField p (y + e μ)‖ ^ 2) := by
    intro y μ
    set P' := euclideanField p (y + e μ) with hP'
    set T := (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) P' with hT
    set G := euclideanField (D *ᵥ p) (y, μ) with hG
    have hGe : G = T - euclideanField p y := by
      rw [hG, hD, euclideanField_covariantDiffMatrix_mulVec]
    have hDw : euclideanField (D *ᵥ w) (y, μ) =
        ((ω y : ℝ) : ℂ) • G + ((ω (y + e μ) - ω y : ℝ) : ℂ) • T := by
      rw [hD, euclideanField_covariantDiffMatrix_mulVec, hwf, hwf, map_smul, hGe, hT]
      push_cast
      module
    have hre : RCLike.re (inner ℂ (euclideanField (D *ᵥ w) (y, μ)) G) =
        ω y * ‖G‖ ^ 2 + (ω (y + e μ) - ω y) * RCLike.re (inner ℂ T G) := by
      rw [hDw, inner_add_left, inner_smul_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp only [Complex.conj_ofReal, map_add, RCLike.re_to_complex, Complex.re_ofReal_mul]
      norm_cast
    have hTn : ‖T‖ = ‖P'‖ := by rw [hT, Unitary.norm_map]
    have hcs : |(ω (y + e μ) - ω y) * RCLike.re (inner ℂ T G)| ≤ a * ω y * (‖P'‖ * ‖G‖) := by
      rw [abs_mul]
      refine mul_le_mul (hωa y μ) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hωa y μ))
      rw [← hTn]
      exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsq := mul_nonneg (hω0 y) (sq_nonneg (‖G‖ - a * ‖P'‖))
    have hq := mul_le_mul_of_nonneg_right (hωq y μ) (mul_nonneg (sq_nonneg a) (sq_nonneg ‖P'‖))
    rw [hre]
    have habs := neg_abs_le ((ω (y + e μ) - ω y) * RCLike.re (inner ℂ T G))
    nlinarith
  have hsum : ∑ b : X × ι, ω (b.1 + e b.2) * ‖euclideanField p (b.1 + e b.2)‖ ^ 2 =
      Fintype.card ι * ∑ y, ω y * ‖euclideanField p y‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    have h1 : ∀ μ : ι, ∑ y, ω (y + e μ) * ‖euclideanField p (y + e μ)‖ ^ 2 =
        ∑ y, ω y * ‖euclideanField p y‖ ^ 2 := fun μ ↦
      Equiv.sum_comp (Equiv.addRight (e μ)) (fun y ↦ ω y * ‖euclideanField p y‖ ^ 2)
    rw [sum_congr rfl fun μ _ ↦ h1 μ, sum_const, card_univ, nsmul_eq_mul]
  rw [hadj, star_dotProduct_eq_sum_inner, map_sum, mul_sum]
  calc ∑ b : X × ι, ω b.1 * ‖euclideanField (D *ᵥ p) b‖ ^ 2
      ≤ ∑ b : X × ι, (2 * RCLike.re (inner ℂ (euclideanField (D *ᵥ w) b)
          (euclideanField (D *ᵥ p) b)) +
          q * a ^ 2 * (ω (b.1 + e b.2) * ‖euclideanField p (b.1 + e b.2)‖ ^ 2)) :=
        sum_le_sum fun b _ ↦ hb b.1 b.2
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum]
        ring

/-- **The derivative of a weighted norm along a matrix heat semigroup**: for `p_t = exp (-t K) v`
and a weight exponent `σ` with derivative `σ'` at `t`, `d/dt ∑_y e^{σ(t) r(y)} ‖p_t(y)‖²` equals
`σ' ∑_y r(y) e^{σ(t) r(y)} ‖p_t(y)‖² - 2 Re ⟨e^{σ(t) r} p_t, K p_t⟩`. -/
theorem hasDerivAt_sum_exp_mul_norm_sq_exp_neg_smul_mulVec {Y : Type*} [Fintype Y] [DecidableEq Y]
    (K : Matrix (Y × κ) (Y × κ) ℂ) (v : Y × κ → ℂ) (r : Y → ℝ) {σ : ℝ → ℝ} {σ' t : ℝ}
    (hσ : HasDerivAt σ σ' t) :
    HasDerivAt (fun s ↦ ∑ y, Real.exp (σ s * r y) *
        ‖euclideanField (NormedSpace.exp ((-s) • K) *ᵥ v) y‖ ^ 2)
      (σ' * ∑ y, r y * Real.exp (σ t * r y) *
          ‖euclideanField (NormedSpace.exp ((-t) • K) *ᵥ v) y‖ ^ 2 -
        2 * RCLike.re (star (fun z : Y × κ ↦ (Real.exp (σ t * r z.1) : ℂ) *
          (NormedSpace.exp ((-t) • K) *ᵥ v) z) ⬝ᵥ
            (K *ᵥ (NormedSpace.exp ((-t) • K) *ᵥ v)))) t := by
  set p : ℝ → Y × κ → ℂ := fun s ↦ NormedSpace.exp ((-s) • K) *ᵥ v with hp
  have hnorm : ∀ (w : Y × κ → ℂ) (y : Y), ‖euclideanField w y‖ ^ 2 = ∑ i, ‖w (y, i)‖ ^ 2 :=
    fun w y ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hfun : (fun s ↦ ∑ y, Real.exp (σ s * r y) * ‖euclideanField (p s) y‖ ^ 2) =
      fun s ↦ ∑ z : Y × κ, Real.exp (σ s * r z.1) * ‖p s z‖ ^ 2 := by
    funext s
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun y _ ↦ by rw [hnorm, mul_sum]
  have hz : ∀ z : Y × κ, HasDerivAt (fun s ↦ Real.exp (σ s * r z.1) * ‖p s z‖ ^ 2)
      (Real.exp (σ t * r z.1) * (σ' * r z.1) * ‖p t z‖ ^ 2 +
        Real.exp (σ t * r z.1) * (2 * inner ℝ (p t z) ((-(K *ᵥ p t)) z))) t := fun z ↦
    ((hσ.mul_const (r z.1)).exp).mul (hasDerivAt_exp_neg_smul_mulVec_apply K v t z).norm_sq
  have hs := HasDerivAt.fun_sum (u := univ) fun z _ ↦ hz z
  rw [← hfun] at hs
  convert hs using 1
  rw [sum_add_distrib, sub_eq_add_neg]
  congr 1
  · rw [mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hnorm, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  · rw [dotProduct, map_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [hp]
    rw [Complex.inner, Pi.neg_apply]
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.conj_re, Complex.conj_im, Complex.neg_im]
    ring

/-- **The Dirichlet heat semigroup preserves the support**: if `v` vanishes off `S × κ`, so does
`exp (-t P H P) v` (`P = diag 1_S`), for every matrix `H` and every `t`: off `S` each entry has
derivative zero. -/
theorem exp_neg_smul_dirichlet_mulVec_apply_eq_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    (H : Matrix (Y × κ) (Y × κ) ℂ) (S : Finset Y) (v : Y × κ → ℂ) (hv : ∀ z, z.1 ∉ S → v z = 0)
    (t : ℝ) (z : Y × κ) (hz : z.1 ∉ S) :
    (NormedSpace.exp ((-t) • (diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) * H *
        diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ v) z = 0 := by
  set K := diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) * H *
    diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) with hK
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((-s) • K) *ᵥ v) z) 0 s := by
    intro s
    have h := hasDerivAt_exp_neg_smul_mulVec_apply K v s z
    have h0 : -((K *ᵥ (NormedSpace.exp ((-s) • K) *ᵥ v)) z) = 0 := by
      rw [neg_eq_zero, hK, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
      simp [hz]
    rwa [h0] at h
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  rw [hc, neg_zero, zero_smul, NormedSpace.exp_zero, one_mulVec]
  exact hv z hz

/-- **The weighted energy differential inequality of the Dirichlet covariant heat semigroup**: for
`v` supported in `S`, `p_t = exp (-t P Dᴴ D P) v`, a function `r ≥ 0` with
`|r(y + e_μ) - r(y)| ≤ 1` and a weight exponent with `σ' ≤ 0` and `0 ≤ σ(t) ≤ 1`, the weighted norm
`F(t) = ∑_y e^{σ(t) r(y)} ‖p_t(y)‖²` has a derivative `F'` at `t` with
`F' + ∑_b e^{σ(t) r(b₋)} ‖(D p_t)(b)‖² ≤ 4 e^{σ(t)} d σ(t)² F(t)` (the static inequality
`sum_mul_norm_sq_covariantDiffMatrix_mulVec_le` at `ω = e^{σ r}`, `a = 2 σ`, `q = e^{σ}`). For
every unitary gauge field `U` and every `S`. -/
theorem hasDerivAt_sum_exp_mul_norm_sq_dirichlet_covariantHeat_add_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset X) (v : X × κ → ℂ)
    (hv : ∀ z, z.1 ∉ S → v z = 0) (r : X → ℝ) (hr0 : ∀ y, 0 ≤ r y)
    (hr : ∀ y μ, |r (y + e μ) - r y| ≤ 1) {σ : ℝ → ℝ} {σ' t : ℝ} (hσ : HasDerivAt σ σ' t)
    (hσ' : σ' ≤ 0) (hσ0 : 0 ≤ σ t) (hσ1 : σ t ≤ 1) :
    ∃ F' : ℝ, HasDerivAt (fun s ↦ ∑ y, Real.exp (σ s * r y) *
        ‖euclideanField (NormedSpace.exp ((-s) •
          (diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
            ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
              covariantDiffMatrix e (fun _ _ ↦ True) U) *
            diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ v) y‖ ^ 2) F' t ∧
      F' + ∑ b : X × ι, Real.exp (σ t * r b.1) *
        ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ (NormedSpace.exp ((-t) •
          (diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
            ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
              covariantDiffMatrix e (fun _ _ ↦ True) U) *
            diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ v)) b‖ ^ 2 ≤
      4 * Real.exp (σ t) * Fintype.card ι * σ t ^ 2 * ∑ y, Real.exp (σ t * r y) *
        ‖euclideanField (NormedSpace.exp ((-t) •
          (diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
            ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
              covariantDiffMatrix e (fun _ _ ↦ True) U) *
            diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ v) y‖ ^ 2 := by
  set P : Matrix (X × κ) (X × κ) ℂ := diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0)
    with hP
  set D := covariantDiffMatrix e (fun _ _ ↦ True) U with hD
  set K := P * (Dᴴ * D) * P with hK
  have hdv := hasDerivAt_sum_exp_mul_norm_sq_exp_neg_smul_mulVec K v r hσ
  refine ⟨_, hdv, ?_⟩
  set p := NormedSpace.exp ((-t) • K) *ᵥ v with hp
  have hps : ∀ z, z.1 ∉ S → p z = 0 := fun z hz ↦
    exp_neg_smul_dirichlet_mulVec_apply_eq_zero (Dᴴ * D) S v hv t z hz
  have hPp : P *ᵥ p = p := by
    funext z
    rw [hP, mulVec_diagonal]
    by_cases hz : z.1 ∈ S
    · simp [hz]
    · simp [hz, hps z hz]
  have hred : star (fun z : X × κ ↦ (Real.exp (σ t * r z.1) : ℂ) * p z) ⬝ᵥ (K *ᵥ p) =
      star (fun z : X × κ ↦ (Real.exp (σ t * r z.1) : ℂ) * p z) ⬝ᵥ ((Dᴴ * D) *ᵥ p) := by
    rw [hK, ← mulVec_mulVec, hPp, ← mulVec_mulVec, dotProduct, dotProduct]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [hP, mulVec_diagonal]
    by_cases hz : z.1 ∈ S
    · simp [hz]
    · simp [hz, hps z hz]
  have hωa : ∀ y μ, |Real.exp (σ t * r (y + e μ)) - Real.exp (σ t * r y)| ≤
      2 * σ t * Real.exp (σ t * r y) := by
    intro y μ
    have h1 : Real.exp (σ t * r (y + e μ)) - Real.exp (σ t * r y) =
        Real.exp (σ t * r y) * (Real.exp (σ t * (r (y + e μ) - r y)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hδ := hr y μ
    have h2 : |σ t * (r (y + e μ) - r y)| ≤ σ t := by
      rw [abs_mul, abs_of_nonneg hσ0]
      exact mul_le_of_le_one_right hσ0 hδ
    have h3 := Real.abs_exp_sub_one_le (h2.trans hσ1)
    calc Real.exp (σ t * r y) * |Real.exp (σ t * (r (y + e μ) - r y)) - 1|
        ≤ Real.exp (σ t * r y) * (2 * σ t) :=
          mul_le_mul_of_nonneg_left (h3.trans (by linarith)) (Real.exp_pos _).le
      _ = 2 * σ t * Real.exp (σ t * r y) := by ring
  have hωq : ∀ y μ, Real.exp (σ t * r y) ≤ Real.exp (σ t) * Real.exp (σ t * r (y + e μ)) := by
    intro y μ
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := (abs_le.1 (hr y μ)).1
    nlinarith
  have hstat := sum_mul_norm_sq_covariantDiffMatrix_mulVec_le e U
    (fun y ↦ Real.exp (σ t * r y)) (a := 2 * σ t) (q := Real.exp (σ t))
    (fun y ↦ (Real.exp_pos _).le) hωa hωq p
  beta_reduce at hstat
  have hσterm : σ' * ∑ y, r y * Real.exp (σ t * r y) * ‖euclideanField p y‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hσ' (sum_nonneg fun y _ ↦ by have := hr0 y; positivity)
  rw [hred]
  have hc : Real.exp (σ t) * Fintype.card ι * (2 * σ t) ^ 2 *
      ∑ y, Real.exp (σ t * r y) * ‖euclideanField p y‖ ^ 2 =
      4 * Real.exp (σ t) * Fintype.card ι * σ t ^ 2 *
        ∑ y, Real.exp (σ t * r y) * ‖euclideanField p y‖ ^ 2 := by ring
  linarith

/-- **The time-weighted integrated energy**: with `σ(t) = (4 √(t + 1))⁻¹`, `v` supported in `S`
and `r` as in `hasDerivAt_sum_exp_mul_norm_sq_dirichlet_covariantHeat_add_le`, if
`√(t + 1)^m F(t) ≤ A` for `t ∈ [0, T]`, then
`∫_0^T √(t + 1)^{m + 1} ∑_b e^{σ(t) r(b₋)} ‖(D p_t)(b)‖² dt ≤ A + (m + 1 + 2 d) A √(T + 1)`:
`G(t) = √(t + 1)^{m + 1} F(t) - (m + 1 + 2 d) A √(t + 1)` has `G' ≤ -√(t + 1)^{m + 1} E(t)` on
`[0, T]` (`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le`). -/
theorem integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset X) (v : X × κ → ℂ)
    (hv : ∀ z, z.1 ∉ S → v z = 0) (r : X → ℝ) (hr0 : ∀ y, 0 ≤ r y)
    (hr : ∀ y μ, |r (y + e μ) - r y| ≤ 1) {T A : ℝ} (hT : 0 ≤ T) (m : ℕ)
    (hF : ∀ t ∈ Set.Icc 0 T, √(t + 1) ^ m * ∑ y, Real.exp ((4 * √(t + 1))⁻¹ * r y) *
        ‖euclideanField (NormedSpace.exp ((-t) •
          (diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
            ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
              covariantDiffMatrix e (fun _ _ ↦ True) U) *
            diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ v) y‖ ^ 2 ≤ A) :
    ∫ t in (0 : ℝ)..T, √(t + 1) ^ (m + 1) * ∑ b : X × ι,
        Real.exp ((4 * √(t + 1))⁻¹ * r b.1) *
        ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ (NormedSpace.exp ((-t) •
          (diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
            ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
              covariantDiffMatrix e (fun _ _ ↦ True) U) *
            diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ v)) b‖ ^ 2 ≤
      A + (m + 1 + 2 * Fintype.card ι) * A * √(T + 1) := by
  set P : Matrix (X × κ) (X × κ) ℂ := diagonal (fun p : X × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0)
    with hP
  set D := covariantDiffMatrix e (fun _ _ ↦ True) U with hD
  set K := P * (Dᴴ * D) * P with hK
  set F : ℝ → ℝ := fun s ↦ ∑ y, Real.exp ((4 * √(s + 1))⁻¹ * r y) *
    ‖euclideanField (NormedSpace.exp ((-s) • K) *ᵥ v) y‖ ^ 2 with hFdef
  set E : ℝ → ℝ := fun s ↦ ∑ b : X × ι, Real.exp ((4 * √(s + 1))⁻¹ * r b.1) *
    ‖euclideanField (D *ᵥ (NormedSpace.exp ((-s) • K) *ᵥ v)) b‖ ^ 2 with hEdef
  set Kc : ℝ := (m + 1 + 2 * Fintype.card ι) * A with hKc
  set G : ℝ → ℝ := fun s ↦ √(s + 1) ^ (m + 1) * F s - Kc * √(s + 1) with hGdef
  have hA0 : 0 ≤ A := by
    refine le_trans ?_ (hF 0 ⟨le_rfl, hT⟩)
    exact mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ by positivity)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hKc0 : 0 ≤ Kc := mul_nonneg (by positivity) hA0
  have hq : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s : ℝ ↦ √(s + 1)) (1 / (2 * √(t + 1))) t := by
    intro t ht
    exact ((hasDerivAt_id' t).add_const 1).sqrt (by linarith)
  have hGd : ∀ t ∈ Set.Icc 0 T, HasDerivAt G (deriv G t) t ∧
      deriv G t ≤ -(√(t + 1) ^ (m + 1) * E t) := by
    intro t htT
    have ht : 0 ≤ t := htT.1
    have hQ1 : 1 ≤ √(t + 1) := Real.one_le_sqrt.2 (by linarith)
    have hQ0 : 0 < √(t + 1) := by linarith
    have hσd := ((hq t ht).const_mul 4).inv (mul_pos (by norm_num) hQ0).ne'
    have hσ' : -(4 * (1 / (2 * √(t + 1)))) / (4 * √(t + 1)) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (by have : 0 < 1 / (2 * √(t + 1)) := by positivity
            linarith)
        (sq_nonneg _)
    have hσ0 : 0 ≤ (4 * √(t + 1))⁻¹ := by positivity
    have hσ1 : (4 * √(t + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    obtain ⟨F', hF'd, hF'le⟩ := hasDerivAt_sum_exp_mul_norm_sq_dirichlet_covariantHeat_add_le e U S
      v hv r hr0 hr hσd hσ' hσ0 hσ1
    have hGd' : HasDerivAt G (↑(m + 1) * √(t + 1) ^ (m + 1 - 1) * (1 / (2 * √(t + 1))) * F t +
        √(t + 1) ^ (m + 1) * F' - Kc * (1 / (2 * √(t + 1)))) t :=
      (((hq t ht).pow (m + 1)).mul hF'd).sub ((hq t ht).const_mul Kc)
    refine ⟨by rw [hGd'.deriv]; exact hGd', ?_⟩
    rw [hGd'.deriv, Nat.add_sub_cancel]
    have hFt : 0 ≤ F t := sum_nonneg fun y _ ↦ by positivity
    have hFA : √(t + 1) ^ m * F t ≤ A := hF t htT
    have hexp : Real.exp (4 * √(t + 1))⁻¹ ≤ 3 :=
      (Real.exp_le_exp.2 hσ1).trans ((Real.exp_one_lt_d9.le).trans (by norm_num))
    have hcQ : √(t + 1) * (4 * Real.exp (4 * √(t + 1))⁻¹ * Fintype.card ι *
        (4 * √(t + 1))⁻¹ ^ 2) ≤ 2 * Fintype.card ι * (1 / (2 * √(t + 1))) := by
      have h1 : √(t + 1) * (4 * Real.exp (4 * √(t + 1))⁻¹ * Fintype.card ι *
          (4 * √(t + 1))⁻¹ ^ 2) =
          Real.exp (4 * √(t + 1))⁻¹ * Fintype.card ι * ((√(t + 1))⁻¹ / 4) := by
        field_simp
      have h2 : 2 * (Fintype.card ι : ℝ) * (1 / (2 * √(t + 1))) =
          Fintype.card ι * (√(t + 1))⁻¹ := by
        field_simp
      rw [h1, h2]
      have h4 : 0 ≤ (Fintype.card ι : ℝ) * (√(t + 1))⁻¹ := by positivity
      nlinarith
    have hF'' : F' + E t ≤ 4 * Real.exp ((4 * √(t + 1))⁻¹) * Fintype.card ι *
        ((4 * √(t + 1))⁻¹) ^ 2 * F t := hF'le
    have hm0 : 0 ≤ √(t + 1) ^ m := by positivity
    have h1 : √(t + 1) ^ m * √(t + 1) * F' ≤ √(t + 1) ^ m * √(t + 1) *
        (4 * Real.exp (4 * √(t + 1))⁻¹ * Fintype.card ι * (4 * √(t + 1))⁻¹ ^ 2 * F t - E t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : √(t + 1) ^ m * F t * (√(t + 1) * (4 * Real.exp (4 * √(t + 1))⁻¹ *
        Fintype.card ι * (4 * √(t + 1))⁻¹ ^ 2)) ≤
        √(t + 1) ^ m * F t * (2 * Fintype.card ι * (1 / (2 * √(t + 1)))) :=
      mul_le_mul_of_nonneg_left hcQ (mul_nonneg hm0 hFt)
    have h3 : 0 ≤ ((m : ℝ) + 1 + 2 * Fintype.card ι) * (1 / (2 * √(t + 1))) := by positivity
    have h4 := mul_le_mul_of_nonneg_left (sub_nonpos.2 hFA) h3
    rw [pow_succ]
    push_cast
    rw [hKc]
    nlinarith
  have hGc : ContinuousOn G (Set.Icc 0 T) := fun t ht ↦
    (hGd t ht).1.continuousAt.continuousWithinAt
  have hpc : ∀ z, Continuous fun s : ℝ ↦ (NormedSpace.exp ((-s) • K) *ᵥ v) z := fun z ↦
    continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_exp_neg_smul_mulVec_apply K v s z).continuousAt
  have hDc : ∀ b, Continuous fun s : ℝ ↦
      euclideanField (D *ᵥ (NormedSpace.exp ((-s) • K) *ᵥ v)) b := by
    intro b
    have h1 : Continuous fun s : ℝ ↦ D *ᵥ (NormedSpace.exp ((-s) • K) *ᵥ v) :=
      Continuous.matrix_mulVec continuous_const (continuous_pi hpc)
    exact (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℂ)).comp
      (continuous_pi fun i ↦ (continuous_apply (b, i)).comp h1)
  have hqc : ContinuousOn (fun s : ℝ ↦ √(s + 1)) (Set.Icc 0 T) :=
    (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
  have hσc : ContinuousOn (fun s : ℝ ↦ (4 * √(s + 1))⁻¹) (Set.Icc 0 T) :=
    (continuousOn_const.mul hqc).inv₀ fun s hs ↦ by
      have : 0 < √(s + 1) := Real.sqrt_pos.2 (by linarith [hs.1])
      exact (mul_pos (by norm_num) this).ne'
  have hEc : ContinuousOn (fun s ↦ -(√(s + 1) ^ (m + 1) * E s)) (Set.Icc 0 T) := by
    refine ((hqc.pow _).mul (continuousOn_finsetSum _ fun b _ ↦ ?_)).neg
    exact (Real.continuous_exp.comp_continuousOn (hσc.mul continuousOn_const)).mul
      ((hDc b).norm.pow 2).continuousOn
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT hGc
    (fun t ht ↦ (hGd t ⟨ht.1.le, ht.2.le⟩).1.hasDerivWithinAt) hEc.integrableOn_Icc
    (fun t ht ↦ (hGd t ⟨ht.1.le, ht.2.le⟩).2)
  rw [intervalIntegral.integral_neg] at key
  have h01 : √((0 : ℝ) + 1) = 1 := by rw [zero_add, Real.sqrt_one]
  have hF0 : F 0 ≤ A := by
    have h := hF 0 ⟨le_rfl, hT⟩
    have h1 : √((0 : ℝ) + 1) ^ m = 1 := by rw [h01, one_pow]
    rw [h1, one_mul] at h
    exact h
  have hG0 : G 0 ≤ A - Kc := by
    change √((0 : ℝ) + 1) ^ (m + 1) * F 0 - Kc * √((0 : ℝ) + 1) ≤ A - Kc
    rw [h01, one_pow, one_mul, mul_one]
    linarith
  have hGT : -(Kc * √(T + 1)) ≤ G T := by
    simp only [hGdef]
    have : 0 ≤ √(T + 1) ^ (m + 1) * F T :=
      mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ by positivity)
    linarith
  have hgoal : ∫ t in (0 : ℝ)..T, √(t + 1) ^ (m + 1) * E t ≤ A + Kc * √(T + 1) := by
    linarith
  simpa only [hEdef, hKc, mul_assoc] using hgoal

/-- **The weighted `L²` bound at the time-dependent weight**: for `0 ≤ t ≤ n²`, `x ∈ S` and a
colour vector `c`,
`√(t + 1)^d ∑_y e^{|y - x| / (4 √(t + 1))} ‖(exp (-t P Dᴴ D P) δ_x c)(y)‖² ≤ 30^d ‖c‖²`
(`sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le` at `s = (4 √(t + 1))⁻¹`:
`t (e^s + e^{-s} - 2) ≤ 1`, so each direction contributes at most `5 · 2 e ≤ 30`). For every
unitary gauge field `U` and every `S`. -/
theorem sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le
    [DecidableEq ι] {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {t : ℝ} (ht : 0 ≤ t) (htn : t ≤ (n : ℝ) ^ 2) {x : ι → ZMod n}
    (hx : x ∈ S) (c : κ → ℂ) :
    √(t + 1) ^ Fintype.card ι * ∑ y, Real.exp ((4 * √(t + 1))⁻¹ * torusDist x y) *
      ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ^ 2 ≤
      30 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
  have hQ0 : 0 < √(t + 1) := Real.sqrt_pos.2 (by linarith)
  set σ : ℝ := (4 * √(t + 1))⁻¹ with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have h := sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le U S ht htn hx c hσ0
  have hσ2 : σ ^ 2 = (16 * (t + 1))⁻¹ := by
    rw [hσ, inv_pow, mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have hcosh : Real.exp σ + Real.exp (-σ) - 2 ≤ 2 * σ ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq σ
    rw [Real.cosh_eq] at h1
    have h2 : |σ ^ 2 / 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), hσ2]
      have : (1 : ℝ) ≤ 16 * (t + 1) := by linarith
      have h3 : (16 * (t + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    have h3 := Real.abs_exp_sub_one_le h2
    rw [abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)] at h3
    have h4 := (abs_le.1 h3).2
    linarith
  have htσ : t * (Real.exp σ + Real.exp (-σ) - 2) ≤ 1 := by
    have h1 : t * (2 * σ ^ 2) ≤ 1 := by
      rw [hσ2]
      have h16 : 0 < 16 * (t + 1) := by linarith
      rw [← div_eq_mul_inv, mul_div_assoc', div_le_one h16]
      linarith
    nlinarith
  have hmom : 2 * Real.exp (t * (Real.exp σ + Real.exp (-σ) - 2)) ≤ 6 := by
    have := (Real.exp_le_exp.2 htσ).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3))
    linarith
  have hpow : √(t + 1) ^ Fintype.card ι * ((5 * (√(t + 1))⁻¹) ^ Fintype.card ι *
      (2 * Real.exp (t * (Real.exp σ + Real.exp (-σ) - 2))) ^ Fintype.card ι) ≤
      30 ^ Fintype.card ι := by
    rw [← mul_assoc, ← mul_pow, show √(t + 1) * (5 * (√(t + 1))⁻¹) = 5 by field_simp, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc _ ≤ √(t + 1) ^ Fintype.card ι * ((5 * (√(t + 1))⁻¹) ^ Fintype.card ι *
        (2 * Real.exp (t * (Real.exp σ + Real.exp (-σ) - 2))) ^ Fintype.card ι *
          ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = √(t + 1) ^ Fintype.card ι * ((5 * (√(t + 1))⁻¹) ^ Fintype.card ι *
        (2 * Real.exp (t * (Real.exp σ + Real.exp (-σ) - 2))) ^ Fintype.card ι) *
          ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

/-- **The time-weighted integrated energy of the covariant Dirichlet heat kernel on the torus**:
for `0 ≤ T ≤ n²`, `x ∈ S` and `σ(t) = (4 √(t + 1))⁻¹`,
`∫_0^T √(t + 1)^{d + 1} ∑_b e^{σ(t) |b₋ - x|} ‖(D exp (-t P Dᴴ D P) δ_x c)(b)‖² dt ≤
30^d ‖c‖² (1 + (3 d + 1) √(T + 1))`
(`integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_le` at `m = d` with the bound
`sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le`). For every
unitary gauge field `U` and every `S`. -/
theorem integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le
    [DecidableEq ι] {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n}
    (hx : x ∈ S) (c : κ → ℂ) :
    ∫ t in (0 : ℝ)..T, √(t + 1) ^ (Fintype.card ι + 1) * ∑ b : (ι → ZMod n) × ι,
        Real.exp ((4 * √(t + 1))⁻¹ * torusDist x b.1) *
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
          (NormedSpace.exp ((-t) •
            (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
              ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
                covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
              diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
            fun p ↦ if p.1 = x then c p.2 else 0)) b‖ ^ 2 ≤
      30 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 *
        (1 + (3 * Fintype.card ι + 1) * √(T + 1)) := by
  have hr : ∀ (y : ι → ZMod n) (μ : ι),
      |torusDist x (y + Pi.single μ 1) - torusDist x y| ≤ 1 := by
    intro y μ
    have h1 := torusDist_add_single_le y μ
    have h2 := torusDist_triangle x y (y + Pi.single μ 1)
    have h3 := torusDist_triangle x (y + Pi.single μ 1) y
    rw [torusDist_comm (y + Pi.single μ 1) y] at h3
    rw [abs_le]
    constructor <;> linarith
  have hv : ∀ z : (ι → ZMod n) × κ, z.1 ∉ S → (if z.1 = x then c z.2 else 0) = 0 := by
    intro z hz
    have hzx : z.1 ≠ x := fun h ↦ hz (by rw [h]; exact hx)
    simp [hzx]
  have h := integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_le
    (Pi.single · 1 : ι → ι → ZMod n) U S (fun p ↦ if p.1 = x then c p.2 else 0) hv
    (torusDist x) (fun y ↦ sum_nonneg fun ν _ ↦ Nat.cast_nonneg _) hr hT (Fintype.card ι)
    (A := 30 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) fun t ht ↦
      sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le U S ht.1
        (ht.2.trans hTn) hx c
  refine h.trans_eq ?_
  ring

/-- On the torus, `∑_y e^{-α |y - x|} ≤ (4 / α)^d` for `0 < α ≤ 1/2`: the instance `c = 1`,
`R = α⁻¹` of `Abelian.sum_exp_neg_div_mul_torusDist_le` (stated under a linear order of `ι`; one is
transported from `Fintype.equivFin` inside the proof). -/
theorem sum_exp_neg_mul_torusDist_le_four_div_pow [DecidableEq ι] {n : ℕ} [NeZero n]
    (x : ι → ZMod n) {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) :
    ∑ y, Real.exp (-(α * torusDist x y)) ≤ (4 / α) ^ Fintype.card ι := by
  have h := @Abelian.sum_exp_neg_div_mul_torusDist_le ι _
    (LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective) n _ x 1 α⁻¹ one_pos
    ((one_le_inv₀ hα).2 (by linarith))
  rw [one_div, inv_inv] at h
  convert h using 3
  rw [← mul_pow]
  congr 1
  ring

/-- **A weighted arithmetic-geometric mean inequality for finite sums**: for `θ > 0` and positive
weights `ω`, `∑ g ≤ θ / 2 ∑ ω⁻¹ + (2 θ)⁻¹ ∑ ω g²` (each term from `(ω g - θ)² ≥ 0`). -/
theorem sum_le_mul_sum_inv_add_inv_mul_sum_mul_sq {B : Type*} (s : Finset B) (g ω : B → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hω : ∀ b ∈ s, 0 < ω b) :
    ∑ b ∈ s, g b ≤ θ / 2 * ∑ b ∈ s, (ω b)⁻¹ + (2 * θ)⁻¹ * ∑ b ∈ s, ω b * g b ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b hb ↦ ?_
  have hω0 := hω b hb
  have h2 : θ / 2 * (ω b)⁻¹ + (2 * θ)⁻¹ * (ω b * g b ^ 2) - g b =
      (ω b * g b - θ) ^ 2 / (2 * θ * ω b) := by
    field_simp
    ring
  have h3 : 0 ≤ (ω b * g b - θ) ^ 2 / (2 * θ * ω b) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- For matrices `M` and `K`, a vector `v` and an index `b`, the fibre vector
`(M exp (-t K) v)(b)` depends continuously on `t`. -/
theorem continuous_euclideanField_mulVec_exp_neg_smul_mulVec {Y B : Type*} [Fintype Y]
    [DecidableEq Y] (M : Matrix (B × κ) (Y × κ) ℂ) (K : Matrix (Y × κ) (Y × κ) ℂ) (v : Y × κ → ℂ)
    (b : B) : Continuous fun s : ℝ ↦ euclideanField (M *ᵥ (NormedSpace.exp ((-s) • K) *ᵥ v)) b := by
  have hpc : ∀ z, Continuous fun s : ℝ ↦ (NormedSpace.exp ((-s) • K) *ᵥ v) z := fun z ↦
    continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_exp_neg_smul_mulVec_apply K v s z).continuousAt
  have h1 : Continuous fun s : ℝ ↦ M *ᵥ (NormedSpace.exp ((-s) • K) *ᵥ v) :=
    Continuous.matrix_mulVec continuous_const (continuous_pi hpc)
  exact (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℂ)).comp
    (continuous_pi fun i ↦ (continuous_apply (b, i)).comp h1)

/-- `t ↦ (t + 1)^{-1/2}` is interval integrable on `[0, T]`. -/
theorem intervalIntegrable_inv_sqrt_add_one {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ (√(t + 1))⁻¹) MeasureTheory.volume 0 T := by
  have hqc : ContinuousOn (fun s : ℝ ↦ √(s + 1)) (Set.Icc 0 T) :=
    (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
  exact (hqc.inv₀ fun t ht ↦
    (Real.sqrt_pos.2 (by linarith [ht.1])).ne').intervalIntegrable_of_Icc hT

/-- `∫_0^T (t + 1)^{-1/2} dt = 2 √(T + 1) - 2` for `T ≥ 0` (`Real.integral_inv_sqrt` shifted by
one). -/
theorem integral_inv_sqrt_add_one {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (√(t + 1))⁻¹ = 2 * √(T + 1) - 2 := by
  rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ ↦ (√x)⁻¹) 1, zero_add,
    ← intervalIntegral.integral_interval_sub_left
      (Real.intervalIntegrable_inv_sqrt (by linarith : (0 : ℝ) ≤ T + 1))
      (Real.intervalIntegrable_inv_sqrt zero_le_one),
    Real.integral_inv_sqrt (by linarith : (0 : ℝ) ≤ T + 1), Real.integral_inv_sqrt zero_le_one,
    Real.sqrt_one, mul_one]

/-- If `g ≤ c₁ (t + 1)^{-1/2} + c₂ e` on `[0, T]`, with `g` and `e` continuous there and
`c₂ ≥ 0`, and `∫_0^T e ≤ M`, then `∫_0^T g ≤ c₁ (2 √(T + 1) - 2) + c₂ M`. -/
theorem intervalIntegral_le_of_le_mul_inv_sqrt_add_mul {g e : ℝ → ℝ} {T c₁ c₂ M : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Set.Icc 0 T)) (he : ContinuousOn e (Set.Icc 0 T)) (hc₂ : 0 ≤ c₂)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ c₁ * (√(t + 1))⁻¹ + c₂ * e t)
    (hM : ∫ t in (0 : ℝ)..T, e t ≤ M) :
    ∫ t in (0 : ℝ)..T, g t ≤ c₁ * (2 * √(T + 1) - 2) + c₂ * M := by
  have hi := intervalIntegrable_inv_sqrt_add_one hT
  have hei : IntervalIntegrable e MeasureTheory.volume 0 T := he.intervalIntegrable_of_Icc hT
  calc ∫ t in (0 : ℝ)..T, g t
      ≤ ∫ t in (0 : ℝ)..T, (c₁ * (√(t + 1))⁻¹ + c₂ * e t) :=
        intervalIntegral.integral_mono_on hT (hg.intervalIntegrable_of_Icc hT)
          ((hi.const_mul c₁).add (hei.const_mul c₂)) hge
    _ = c₁ * (2 * √(T + 1) - 2) + c₂ * ∫ t in (0 : ℝ)..T, e t := by
        rw [intervalIntegral.integral_add (hi.const_mul c₁) (hei.const_mul c₂),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_inv_sqrt_add_one hT]
    _ ≤ c₁ * (2 * √(T + 1) - 2) + c₂ * M := add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hc₂)

/-- **The pointwise splitting of a bond sum**: on the torus, for `t ≥ 0`, `N > 0` and any real
`g` on the bonds, with `σ(t) = (4 √(t + 1))⁻¹`,
`∑_b g(b) ≤ N d 16^d / 2 · (t + 1)^{-1/2} + (2 N)⁻¹ √(t + 1)^{d + 1} ∑_b e^{σ(t) |b₋ - x|} g(b)²`
(`sum_le_mul_sum_inv_add_inv_mul_sum_mul_sq` at `θ = N √(t + 1)^{-(d + 1)}` and the volume bound
`∑_b e^{-σ(t) |b₋ - x|} ≤ d (16 √(t + 1))^d`, `sum_exp_neg_mul_torusDist_le_four_div_pow`). -/
theorem sum_le_mul_inv_sqrt_add_inv_mul_sqrt_pow_mul_sum_exp_mul_sq [DecidableEq ι] {n : ℕ}
    [NeZero n] (x : ι → ZMod n) (g : (ι → ZMod n) × ι → ℝ) {t N : ℝ} (ht : 0 ≤ t) (hN : 0 < N) :
    ∑ b, g b ≤ N * Fintype.card ι * 16 ^ Fintype.card ι / 2 * (√(t + 1))⁻¹ +
      (2 * N)⁻¹ * (√(t + 1) ^ (Fintype.card ι + 1) *
        ∑ b, Real.exp ((4 * √(t + 1))⁻¹ * torusDist x b.1) * g b ^ 2) := by
  have hq1 : 1 ≤ √(t + 1) := Real.one_le_sqrt.2 (by linarith)
  have hq0 : 0 < √(t + 1) := by linarith
  have hq0' : √(t + 1) ≠ 0 := hq0.ne'
  have hσ0 : 0 < (4 * √(t + 1))⁻¹ := by positivity
  have hσ2 : (4 * √(t + 1))⁻¹ ≤ 1 / 2 := by
    rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hθ : 0 < N / √(t + 1) ^ (Fintype.card ι + 1) := by positivity
  have h := sum_le_mul_sum_inv_add_inv_mul_sum_mul_sq univ g
    (fun b ↦ Real.exp ((4 * √(t + 1))⁻¹ * torusDist x b.1)) hθ (fun b _ ↦ Real.exp_pos _)
  have hV : ∑ b : (ι → ZMod n) × ι, (Real.exp ((4 * √(t + 1))⁻¹ * torusDist x b.1))⁻¹ ≤
      Fintype.card ι * (16 * √(t + 1)) ^ Fintype.card ι := by
    have h1 : ∑ b : (ι → ZMod n) × ι, (Real.exp ((4 * √(t + 1))⁻¹ * torusDist x b.1))⁻¹ =
        Fintype.card ι * ∑ y, Real.exp (-((4 * √(t + 1))⁻¹ * torusDist x y)) := by
      simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Real.exp_neg]
      rw [mul_sum]
    have h2 := sum_exp_neg_mul_torusDist_le_four_div_pow x hσ0 hσ2
    have h3 : 4 / (4 * √(t + 1))⁻¹ = 16 * √(t + 1) := by rw [div_inv_eq_mul]; ring
    rw [h3] at h2
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have e1 : N / √(t + 1) ^ (Fintype.card ι + 1) / 2 *
      (Fintype.card ι * (16 * √(t + 1)) ^ Fintype.card ι) =
      N * Fintype.card ι * 16 ^ Fintype.card ι / 2 * (√(t + 1))⁻¹ := by
    rw [mul_pow, pow_succ]
    field_simp
  have e2 : (2 * (N / √(t + 1) ^ (Fintype.card ι + 1)))⁻¹ =
      (2 * N)⁻¹ * √(t + 1) ^ (Fintype.card ι + 1) := by
    rw [mul_inv, inv_div, mul_inv]
    ring
  calc ∑ b, g b ≤ _ := h
    _ ≤ N / √(t + 1) ^ (Fintype.card ι + 1) / 2 *
          (Fintype.card ι * (16 * √(t + 1)) ^ Fintype.card ι) +
        (2 * (N / √(t + 1) ^ (Fintype.card ι + 1)))⁻¹ *
          ∑ b, Real.exp ((4 * √(t + 1))⁻¹ * torusDist x b.1) * g b ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hV (by positivity)) le_rfl
    _ = _ := by
      rw [e1, e2]
      ring

/-- **The time-integrated bond `ℓ¹` norm of the covariant heat gradient**: for `0 ≤ T ≤ n²`,
`x ∈ S` and a colour vector `c`,
`∫_0^T ∑_b ‖(D exp (-t P Dᴴ D P) δ_x c)(b)‖ dt ≤ (3 d + 1) 30^d √(T + 1) ‖c‖`, for every unitary
gauge field `U` and every Dirichlet set `S` (the pointwise splitting
`sum_le_mul_inv_sqrt_add_inv_mul_sqrt_pow_mul_sum_exp_mul_sq` at `N = ‖c‖`, integrated against
`integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le`). The bound is on the
time integral only; no pointwise-in-time bound of the heat gradient is asserted. -/
theorem integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le
    [DecidableEq ι] {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n}
    (hx : x ∈ S) (c : κ → ℂ) :
    ∫ t in (0 : ℝ)..T, ∑ b : (ι → ZMod n) × ι,
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
          (NormedSpace.exp ((-t) •
            (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
              ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
                covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
              diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
            fun p ↦ if p.1 = x then c p.2 else 0)) b‖ ≤
      (3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1) * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
  rcases (norm_nonneg (WithLp.toLp 2 c : 𝔼)).eq_or_lt with hN | hN
  · have hc : c = 0 := (WithLp.toLp_eq_zero 2).1 (norm_eq_zero.1 hN.symm)
    have hv0 : (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) = 0 := by
      funext p
      simp [hc]
    rw [hv0]
    have he0 : ∀ b : (ι → ZMod n) × ι,
        ‖euclideanField (0 : ((ι → ZMod n) × ι) × κ → ℂ) b‖ = 0 := fun b ↦ by
      rw [show euclideanField (0 : ((ι → ZMod n) × ι) × κ → ℂ) b = 0 from rfl, norm_zero]
    simp only [mulVec_zero, he0, sum_const_zero, intervalIntegral.integral_zero]
    exact (mul_eq_zero_of_right _ hN.symm).symm.le
  · have hs1 : 1 ≤ √(T + 1) := Real.one_le_sqrt.2 (by linarith)
    refine le_trans (intervalIntegral_le_of_le_mul_inv_sqrt_add_mul hT ?_ ?_
      (inv_nonneg.2 (mul_nonneg zero_le_two hN.le))
      (fun t ht ↦ sum_le_mul_inv_sqrt_add_inv_mul_sqrt_pow_mul_sum_exp_mul_sq x _ ht.1 hN)
      (integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le U S hT hTn hx c)) ?_
    · refine Continuous.continuousOn (continuous_finsetSum _ fun b _ ↦ ?_)
      exact (continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm
    · have hqc : ContinuousOn (fun s : ℝ ↦ √(s + 1)) (Set.Icc 0 T) :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
      have hσc : ContinuousOn (fun s : ℝ ↦ (4 * √(s + 1))⁻¹) (Set.Icc 0 T) :=
        (continuousOn_const.mul hqc).inv₀ fun s hs ↦
          (mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith [hs.1]))).ne'
      refine (hqc.pow _).mul (continuousOn_finsetSum _ fun b _ ↦ ?_)
      exact (Real.continuous_exp.comp_continuousOn (hσc.mul continuousOn_const)).mul
        ((continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm.pow 2).continuousOn
    · have h16 : (16 : ℝ) ^ Fintype.card ι ≤ 30 ^ Fintype.card ι :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have ha : (0 : ℝ) < 30 ^ Fintype.card ι := by positivity
      have hb : (0 : ℝ) ≤ 16 ^ Fintype.card ι := by positivity
      have hD : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      generalize hNd : ‖(WithLp.toLp 2 c : 𝔼)‖ = N at hN ⊢
      generalize hsd : √(T + 1) = s at hs1 ⊢
      generalize haD : (30 : ℝ) ^ Fintype.card ι = a at h16 ha ⊢
      generalize hbD : (16 : ℝ) ^ Fintype.card ι = b16 at h16 hb ⊢
      generalize hDD : ((Fintype.card ι : ℕ) : ℝ) = D at hD ⊢
      have hN0 : N ≠ 0 := hN.ne'
      have e2 : (2 * N)⁻¹ * (a * N ^ 2 * (1 + (3 * D + 1) * s)) =
          a * N * (1 + (3 * D + 1) * s) / 2 := by
        rw [mul_inv]
        field_simp
      have i1 : N * D * b16 / 2 * (2 * s - 2) ≤ N * D * a * s := by
        have h1 : N * D * b16 / 2 * (2 * s - 2) = N * D * (b16 * (s - 1)) := by ring
        have h2 : b16 * (s - 1) ≤ a * s :=
          calc b16 * (s - 1) ≤ b16 * s := mul_le_mul_of_nonneg_left (by linarith) hb
            _ ≤ a * s := mul_le_mul_of_nonneg_right h16 (by linarith)
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hN.le hD)
        rw [h1]
        linarith
      have i2 : 1 + (3 * D + 1) * s ≤ (3 * D + 2) * s := by linarith
      have i3 := mul_le_mul_of_nonneg_left i2 (mul_nonneg ha.le hN.le)
      have h4 : 0 ≤ a * N * s * D := mul_nonneg (mul_nonneg (mul_nonneg ha.le hN.le)
        (by linarith)) hD
      rw [e2]
      linarith

/-- **The time-integrated bond `ℓ¹` norm of the covariant heat gradient up to time `R²`**: for
`1 ≤ R ≤ n`, `x ∈ S` and a colour vector `c`,
`∫_0^{R²} ∑_b ‖(D exp (-t P Dᴴ D P) δ_x c)(b)‖ dt ≤ 2 (3 d + 1) 30^d R ‖c‖`, for every unitary
gauge field `U` and every Dirichlet set `S`
(`integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le` with `√(R² + 1) ≤ 2 R`). -/
theorem integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le_mul
    [DecidableEq ι] {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {R : ℝ} (hR : 1 ≤ R) (hRn : R ≤ n) {x : ι → ZMod n}
    (hx : x ∈ S) (c : κ → ℂ) :
    ∫ t in (0 : ℝ)..R ^ 2, ∑ b : (ι → ZMod n) × ι,
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
          (NormedSpace.exp ((-t) •
            (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
              ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
                covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
              diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
            fun p ↦ if p.1 = x then c p.2 else 0)) b‖ ≤
      2 * (3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * R * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
  have h := integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le U S (sq_nonneg R)
    (pow_le_pow_left₀ (by linarith) hRn 2) hx c
  have hs : √(R ^ 2 + 1) ≤ 2 * R := by
    rw [show 2 * R = √((2 * R) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hK : 0 ≤ (3 * (Fintype.card ι : ℝ) + 1) * 30 ^ Fintype.card ι := by positivity
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK)
    (norm_nonneg (WithLp.toLp 2 c : 𝔼))
  refine h.trans ?_
  linarith

/-- **A tail bound by an exponential weight**: for `f ≥ 0`, `σ, ρ ≥ 0` and `k : ℕ`,
`(σ ρ)^k ∑_{r(y) ≥ ρ} f(y) ≤ k! ∑_y e^{σ r(y)} f(y)` (on the tail
`(σ ρ)^k / k! ≤ e^{σ ρ} ≤ e^{σ r(y)}`, `Real.pow_div_factorial_le_exp`). -/
theorem pow_mul_sum_filter_le_factorial_mul_sum_exp_mul {Y : Type*} [Fintype Y] (r f : Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (k : ℕ) :
    (σ * ρ) ^ k * ∑ y ∈ univ.filter (fun y ↦ ρ ≤ r y), f y ≤
      k.factorial * ∑ y, Real.exp (σ * r y) * f y := by
  rw [mul_sum, mul_sum]
  refine (sum_le_sum fun y hy ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ ↦ ?_)
  · have hy' : ρ ≤ r y := (mem_filter.1 hy).2
    have h1 : (σ * ρ) ^ k / k.factorial ≤ Real.exp (σ * ρ) :=
      Real.pow_div_factorial_le_exp _ (mul_nonneg hσ hρ) k
    have h2 : Real.exp (σ * ρ) ≤ Real.exp (σ * r y) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy' hσ)
    have h4 : (0 : ℝ) < k.factorial := Nat.cast_pos.2 k.factorial_pos
    have h5 : (σ * ρ) ^ k ≤ k.factorial * Real.exp (σ * r y) := by
      have := (div_le_iff₀ h4).1 (h1.trans h2)
      linarith
    calc (σ * ρ) ^ k * f y ≤ (k.factorial * Real.exp (σ * r y)) * f y :=
          mul_le_mul_of_nonneg_right h5 (hf y)
      _ = k.factorial * (Real.exp (σ * r y) * f y) := by ring
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (hf y))

/-- **The off-diagonal `L²` bound of the covariant Dirichlet heat kernel**: for `0 ≤ t ≤ n²`,
`x ∈ S`, `ρ ≥ 0` and a colour vector `c`,
`ρ^d ∑_{|y - x| ≥ ρ} ‖(exp (-t P Dᴴ D P) δ_x c)(y)‖² ≤ d! 120^d ‖c‖²`, uniformly in `t`, for every
unitary gauge field `U` and every `S` (`pow_mul_sum_filter_le_factorial_mul_sum_exp_mul` at
`σ = (4 √(t + 1))⁻¹` with `sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le`). Integrated
over `[0, R²]` at `ρ = R / 8` it gives a bound of order `R^{2 - d/2} ‖c‖` for the `L²` norm of the
kernel off the ball (not stated separately). -/
theorem pow_mul_sum_filter_norm_sq_covariantHeat_single_le [DecidableEq ι] {n : ℕ} [NeZero n]
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset (ι → ZMod n)) {t : ℝ}
    (ht : 0 ≤ t) (htn : t ≤ (n : ℝ) ^ 2) {x : ι → ZMod n} (hx : x ∈ S) (c : κ → ℂ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ρ ^ Fintype.card ι * ∑ y ∈ univ.filter (fun y ↦ ρ ≤ torusDist x y),
      ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ^ 2 ≤
      (Fintype.card ι).factorial * 120 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
  have hq0 : 0 < √(t + 1) := Real.sqrt_pos.2 (by linarith)
  have key : ∀ Sf Se : ℝ, ((4 * √(t + 1))⁻¹ * ρ) ^ Fintype.card ι * Sf ≤
      (Fintype.card ι).factorial * Se →
      √(t + 1) ^ Fintype.card ι * Se ≤ 30 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 →
      ρ ^ Fintype.card ι * Sf ≤
        (Fintype.card ι).factorial * 120 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
    intro Sf Se h1 h2
    have h4q : ρ ^ Fintype.card ι =
        (4 * √(t + 1)) ^ Fintype.card ι * ((4 * √(t + 1))⁻¹ * ρ) ^ Fintype.card ι := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ (mul_pos four_pos hq0).ne', one_mul]
    have h120 : (120 : ℝ) ^ Fintype.card ι = 4 ^ Fintype.card ι * 30 ^ Fintype.card ι := by
      rw [← mul_pow]
      norm_num
    calc ρ ^ Fintype.card ι * Sf = (4 * √(t + 1)) ^ Fintype.card ι *
          (((4 * √(t + 1))⁻¹ * ρ) ^ Fintype.card ι * Sf) := by rw [h4q]; ring
      _ ≤ (4 * √(t + 1)) ^ Fintype.card ι * ((Fintype.card ι).factorial * Se) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 ^ Fintype.card ι * (Fintype.card ι).factorial * (√(t + 1) ^ Fintype.card ι * Se) := by
          rw [mul_pow]
          ring
      _ ≤ 4 ^ Fintype.card ι * (Fintype.card ι).factorial *
          (30 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
          rw [h120]
          ring
  exact key _ _ (pow_mul_sum_filter_le_factorial_mul_sum_exp_mul (torusDist x) _
    (fun y ↦ sq_nonneg _) (by positivity) hρ (Fintype.card ι))
    (sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le U S ht htn hx c)

/-- If `τ ≤ A B` with `A, B ≥ 0`, then `√τ ≤ μ / 2 · A + (2 μ)⁻¹ B` for every `μ > 0`. -/
theorem sqrt_le_mul_add_inv_mul_of_le_mul {A B μ τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 < μ)
    (hτ : τ ≤ A * B) : √τ ≤ μ / 2 * A + (2 * μ)⁻¹ * B := by
  have hmν : μ / 2 * (2 * μ)⁻¹ = 1 / 4 := by
    have h : μ / 2 * (2 * μ)⁻¹ = μ * μ⁻¹ / 4 := by ring
    rw [h, mul_inv_cancel₀ hμ.ne']
  have h3 : μ / 2 * A * ((2 * μ)⁻¹ * B) = A * B / 4 := by
    have h : μ / 2 * A * ((2 * μ)⁻¹ * B) = μ / 2 * (2 * μ)⁻¹ * (A * B) := by ring
    rw [h, hmν]
    ring
  have hW : 0 ≤ μ / 2 * A + (2 * μ)⁻¹ * B :=
    add_nonneg (mul_nonneg (div_pos hμ two_pos).le hA)
      (mul_nonneg (inv_pos.2 (mul_pos two_pos hμ)).le hB)
  have hsq : τ ≤ (μ / 2 * A + (2 * μ)⁻¹ * B) ^ 2 := by
    nlinarith [sq_nonneg (μ / 2 * A - (2 * μ)⁻¹ * B)]
  calc √τ ≤ √((μ / 2 * A + (2 * μ)⁻¹ * B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = μ / 2 * A + (2 * μ)⁻¹ * B := Real.sqrt_sq hW

/-- If `0 ≤ X ≤ μ a + b / μ` for every `μ > 0`, with `a > 0` and `b ≥ 0`, then `X² ≤ 4 a b`
(take `μ = X / (2 a)`). -/
theorem sq_le_four_mul_mul_of_forall_le_mul_add_div {X a b : ℝ} (hX : 0 ≤ X) (ha : 0 < a)
    (hb : 0 ≤ b) (h : ∀ μ : ℝ, 0 < μ → X ≤ μ * a + b / μ) : X ^ 2 ≤ 4 * a * b := by
  rcases hX.eq_or_lt with h0 | hpos
  · rw [← h0]
    nlinarith [mul_nonneg ha.le hb]
  · have h1 := h (X / (2 * a)) (div_pos hpos (mul_pos two_pos ha))
    have e1 : X / (2 * a) * a = X / 2 := by
      have e : X / (2 * a) * a = X * (a * a⁻¹) / 2 := by ring
      rw [e, mul_inv_cancel₀ ha.ne', mul_one]
    have e2 : b / (X / (2 * a)) = 2 * a * b / X := by
      rw [div_div_eq_mul_div]
      ring
    rw [e1, e2] at h1
    have h3 : X / 2 ≤ 2 * a * b / X := by linarith
    rw [le_div_iff₀ hpos] at h3
    nlinarith

/-- **An integrated tail bound from a weighted energy**: if on `[0, T]` the continuous `g`
satisfies `((4 √(t + 1))⁻¹ ρ)^m g(t) ≤ m! e(t)` with `e ≥ 0`, `√(t + 1)^{m + 1} e(t)` is continuous
there and `∫_0^T √(t + 1)^{m + 1} e ≤ M`, then `ρ^m (∫_0^T √(g(t)) dt)² ≤ 2 m! 4^m √(T + 1) M`
(for each `μ > 0`, `√g ≤ μ / 2 · m! 4^m ρ^{-m} (t + 1)^{-1/2} + (2 μ)⁻¹ √(t + 1)^{m + 1} e` by
`sqrt_le_mul_add_inv_mul_of_le_mul`; integrate with
`intervalIntegral_le_of_le_mul_inv_sqrt_add_mul` and optimise in `μ` by
`sq_le_four_mul_mul_of_forall_le_mul_add_div`). -/
theorem pow_mul_sq_integral_sqrt_le_of_pow_mul_le {g e : ℝ → ℝ} {T ρ M : ℝ} {m : ℕ} (hT : 0 ≤ T)
    (hρ : 0 < ρ) (hg : ContinuousOn g (Set.Icc 0 T))
    (he : ContinuousOn (fun t ↦ √(t + 1) ^ (m + 1) * e t) (Set.Icc 0 T))
    (he0 : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ e t)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) T, ((4 * √(t + 1))⁻¹ * ρ) ^ m * g t ≤ m.factorial * e t)
    (hM : ∫ t in (0 : ℝ)..T, √(t + 1) ^ (m + 1) * e t ≤ M) :
    ρ ^ m * (∫ t in (0 : ℝ)..T, √(g t)) ^ 2 ≤ 2 * m.factorial * 4 ^ m * √(T + 1) * M := by
  have hs1 : 1 ≤ √(T + 1) := Real.one_le_sqrt.2 (by linarith)
  have hρm : 0 < ρ ^ m := pow_pos hρ m
  have hK : 0 < m.factorial * 4 ^ m / ρ ^ m := by positivity
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤
      m.factorial * 4 ^ m / ρ ^ m * (√(t + 1))⁻¹ * (√(t + 1) ^ (m + 1) * e t) := by
    intro t ht
    have hq : 0 < √(t + 1) := Real.sqrt_pos.2 (by linarith [ht.1])
    have h4q : ρ ^ m = (4 * √(t + 1)) ^ m * ((4 * √(t + 1))⁻¹ * ρ) ^ m := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ (mul_pos four_pos hq).ne', one_mul]
    have hρg : ρ ^ m * g t ≤ m.factorial * 4 ^ m * (√(t + 1) ^ m * e t) :=
      calc ρ ^ m * g t = (4 * √(t + 1)) ^ m * (((4 * √(t + 1))⁻¹ * ρ) ^ m * g t) := by
            rw [h4q]
            ring
        _ ≤ (4 * √(t + 1)) ^ m * (m.factorial * e t) :=
            mul_le_mul_of_nonneg_left (hge t ht) (by positivity)
        _ = m.factorial * 4 ^ m * (√(t + 1) ^ m * e t) := by
            rw [mul_pow]
            ring
    have hqq : (√(t + 1))⁻¹ * √(t + 1) ^ (m + 1) = √(t + 1) ^ m :=
      calc (√(t + 1))⁻¹ * √(t + 1) ^ (m + 1) = √(t + 1) ^ m * (√(t + 1) * (√(t + 1))⁻¹) := by
            ring
        _ = √(t + 1) ^ m := by rw [mul_inv_cancel₀ hq.ne', mul_one]
    have hR : m.factorial * 4 ^ m / ρ ^ m * (√(t + 1))⁻¹ * (√(t + 1) ^ (m + 1) * e t) =
        m.factorial * 4 ^ m * (√(t + 1) ^ m * e t) / ρ ^ m :=
      calc _ = m.factorial * 4 ^ m / ρ ^ m * ((√(t + 1))⁻¹ * √(t + 1) ^ (m + 1)) * e t := by
            ring
        _ = _ := by
            rw [hqq]
            ring
    rw [hR, le_div_iff₀ hρm]
    linarith
  have key : ∀ μ : ℝ, 0 < μ → ∫ t in (0 : ℝ)..T, √(g t) ≤
      μ * (m.factorial * 4 ^ m / ρ ^ m * √(T + 1)) + M / 2 / μ := by
    intro μ hμ
    have h : ∫ t in (0 : ℝ)..T, √(g t) ≤
        μ * (m.factorial * 4 ^ m / ρ ^ m) / 2 * (2 * √(T + 1) - 2) + (2 * μ)⁻¹ * M :=
      intervalIntegral_le_of_le_mul_inv_sqrt_add_mul hT (Real.continuous_sqrt.comp_continuousOn hg)
        he (inv_pos.2 (mul_pos two_pos hμ)).le (fun t ht ↦ by
          have hq : 0 < √(t + 1) := Real.sqrt_pos.2 (by linarith [ht.1])
          have hA : 0 ≤ m.factorial * 4 ^ m / ρ ^ m * (√(t + 1))⁻¹ :=
            mul_nonneg hK.le (inv_pos.2 hq).le
          have hB : 0 ≤ √(t + 1) ^ (m + 1) * e t := mul_nonneg (by positivity) (he0 t ht)
          exact (sqrt_le_mul_add_inv_mul_of_le_mul hA hB hμ (hpt t ht)).trans_eq (by ring)) hM
    have h5 : μ * (m.factorial * 4 ^ m / ρ ^ m) / 2 * (2 * √(T + 1) - 2) ≤
        μ * (m.factorial * 4 ^ m / ρ ^ m * √(T + 1)) := by
      nlinarith [mul_pos hμ hK]
    have h6 : (2 * μ)⁻¹ * M = M / 2 / μ := by ring
    linarith
  have hM0 : 0 ≤ M := (intervalIntegral.integral_nonneg hT fun t ht ↦
    mul_nonneg (by positivity) (he0 t ht)).trans hM
  have hX0 : 0 ≤ ∫ t in (0 : ℝ)..T, √(g t) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ Real.sqrt_nonneg _
  have hZ := sq_le_four_mul_mul_of_forall_le_mul_add_div hX0 (mul_pos hK (by linarith))
    (div_nonneg hM0 zero_le_two) key
  have hinv : ρ ^ m * (ρ ^ m)⁻¹ = 1 := mul_inv_cancel₀ hρm.ne'
  calc ρ ^ m * (∫ t in (0 : ℝ)..T, √(g t)) ^ 2
      ≤ ρ ^ m * (4 * (m.factorial * 4 ^ m / ρ ^ m * √(T + 1)) * (M / 2)) :=
        mul_le_mul_of_nonneg_left hZ hρm.le
    _ = 2 * m.factorial * 4 ^ m * √(T + 1) * M * (ρ ^ m * (ρ ^ m)⁻¹) := by ring
    _ = 2 * m.factorial * 4 ^ m * √(T + 1) * M := by rw [hinv, mul_one]

/-- **The off-diagonal integrated `L²` bound of the covariant heat gradient**: for
`0 ≤ T ≤ n²`, `x ∈ S`, `ρ > 0` and a colour vector `c`,
`ρ^d (∫_0^T (∑_{|b₋ - x| ≥ ρ} ‖(D exp (-t P Dᴴ D P) δ_x c)(b)‖²)^{1/2} dt)² ≤
2 (3 d + 2) d! 120^d (T + 1) ‖c‖²`, for every unitary gauge field `U` and every `S`
(`pow_mul_sq_integral_sqrt_le_of_pow_mul_le` with
`integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le`). At `T = R²`, `ρ = R / 8`
it gives a bound of order `R^{1 - d/2} ‖c‖` for the time integral of the `L²` norm of the heat
gradient off the ball (not stated separately). -/
theorem pow_mul_sq_integral_sqrt_sum_filter_norm_sq_covariantDiff_heat_single_le
    [DecidableEq ι] {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n}
    (hx : x ∈ S) (c : κ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ Fintype.card ι * (∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter
        (fun b : (ι → ZMod n) × ι ↦ ρ ≤ torusDist x b.1),
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
          (NormedSpace.exp ((-t) •
            (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
              ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
                covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
              diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
            fun p ↦ if p.1 = x then c p.2 else 0)) b‖ ^ 2)) ^ 2 ≤
      2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^ Fintype.card ι *
        (T + 1) * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
  refine le_trans (pow_mul_sq_integral_sqrt_le_of_pow_mul_le hT hρ ?_ ?_
    (fun t _ ↦ sum_nonneg fun b _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (fun t _ ↦ pow_mul_sum_filter_le_factorial_mul_sum_exp_mul
      (fun b : (ι → ZMod n) × ι ↦ torusDist x b.1) _ (fun b ↦ sq_nonneg _) (by positivity) hρ.le
      (Fintype.card ι))
    (integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le U S hT hTn hx c)) ?_
  · refine Continuous.continuousOn (continuous_finsetSum _ fun b _ ↦ ?_)
    exact (continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm.pow 2
  · have hqc : ContinuousOn (fun s : ℝ ↦ √(s + 1)) (Set.Icc 0 T) :=
      (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
    have hσc : ContinuousOn (fun s : ℝ ↦ (4 * √(s + 1))⁻¹) (Set.Icc 0 T) :=
      (continuousOn_const.mul hqc).inv₀ fun s hs ↦
        (mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith [hs.1]))).ne'
    refine (hqc.pow _).mul (continuousOn_finsetSum _ fun b _ ↦ ?_)
    exact (Real.continuous_exp.comp_continuousOn (hσc.mul continuousOn_const)).mul
      ((continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm.pow 2).continuousOn
  · have hs1 : 1 ≤ √(T + 1) := Real.one_le_sqrt.2 (by linarith)
    have hss : √(T + 1) * √(T + 1) = T + 1 := Real.mul_self_sqrt (by linarith)
    have h120 : (120 : ℝ) ^ Fintype.card ι = 4 ^ Fintype.card ι * 30 ^ Fintype.card ι := by
      rw [← mul_pow]
      norm_num
    rw [h120]
    generalize √(T + 1) = s at hs1 hss ⊢
    rw [← hss]
    have hD : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hP : 0 ≤ 2 * ((Fintype.card ι).factorial : ℝ) * 4 ^ Fintype.card ι * s *
        (30 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    have i1 : 1 + (3 * (Fintype.card ι : ℝ) + 1) * s ≤ (3 * (Fintype.card ι : ℝ) + 2) * s := by
      linarith
    have i2 := mul_le_mul_of_nonneg_left i1 hP
    linarith

/-- **The `L²` decay of the covariant Dirichlet heat kernel**: for `0 ≤ t ≤ n²`, `x ∈ S` and a
colour vector `c`, `√(t + 1)^d ∑_y ‖(exp (-t P Dᴴ D P) δ_x c)(y)‖² ≤ 10^d ‖c‖²`
(`sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le` at `s = 0`). For every
unitary gauge field `U` and every `S`. -/
theorem sqrt_pow_mul_sum_norm_sq_covariantHeat_single_le [DecidableEq ι] {n : ℕ} [NeZero n]
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset (ι → ZMod n)) {t : ℝ}
    (ht : 0 ≤ t) (htn : t ≤ (n : ℝ) ^ 2) {x : ι → ZMod n} (hx : x ∈ S) (c : κ → ℂ) :
    √(t + 1) ^ Fintype.card ι * ∑ y, ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ^ 2 ≤
      10 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
  have hq0 : 0 < √(t + 1) := Real.sqrt_pos.2 (by linarith)
  have h := sum_exp_mul_norm_sq_exp_neg_dirichlet_covariantLaplacian_single_le U S ht htn hx c
    (s := 0) le_rfl
  have e1 : ∀ y : ι → ZMod n, Real.exp (0 * torusDist x y) = 1 := fun y ↦ by
    rw [zero_mul, Real.exp_zero]
  have e2 : 2 * Real.exp (t * (Real.exp 0 + Real.exp (-0) - 2)) = 2 := by
    rw [neg_zero, Real.exp_zero]
    norm_num
  simp only [e1, one_mul, e2] at h
  have hpow : √(t + 1) ^ Fintype.card ι *
      ((5 * (√(t + 1))⁻¹) ^ Fintype.card ι * 2 ^ Fintype.card ι) ≤ 10 ^ Fintype.card ι := by
    rw [← mul_assoc, ← mul_pow, show √(t + 1) * (5 * (√(t + 1))⁻¹) = 5 by field_simp, ← mul_pow]
    norm_num
  calc _ ≤ √(t + 1) ^ Fintype.card ι * ((5 * (√(t + 1))⁻¹) ^ Fintype.card ι *
        2 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = √(t + 1) ^ Fintype.card ι * ((5 * (√(t + 1))⁻¹) ^ Fintype.card ι *
        2 ^ Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by ring
    _ ≤ 10 ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (by positivity)

/-- **The `ℓ¹` mass of the covariant Dirichlet heat kernel is at most `‖c‖`**: for `t ≥ 0` and
`x ∈ S`, `∑_y ‖(exp (-t P Dᴴ D P) δ_x c)(y)‖ ≤ ‖c‖` (the domination
`norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le` and `∑_z K_t(z) = 1`,
`sum_torusHeatKernel`). For every unitary gauge field `U` and every `S`. -/
theorem sum_norm_covariantHeat_single_le [DecidableEq ι] {n : ℕ} [NeZero n]
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset (ι → ZMod n)) {t : ℝ}
    (ht : 0 ≤ t) {x : ι → ZMod n} (hx : x ∈ S) (c : κ → ℂ) :
    ∑ y, ‖euclideanField (NormedSpace.exp ((-t) •
        (diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
            covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun p : (ι → ZMod n) × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))) *ᵥ
          fun p ↦ if p.1 = x then c p.2 else 0) y‖ ≤ ‖(WithLp.toLp 2 c : 𝔼)‖ := by
  have hK : ∑ y : ι → ZMod n, torusHeatKernel n t (x - y) = 1 :=
    (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ rfl).trans (sum_torusHeatKernel t)
  calc _ ≤ ∑ y, torusHeatKernel n t (x - y) * ‖(WithLp.toLp 2 c : 𝔼)‖ :=
        sum_le_sum fun y _ ↦
          norm_euclideanField_exp_neg_smul_dirichlet_covariantLaplacian_single_le U S ht hx c y
    _ = ‖(WithLp.toLp 2 c : 𝔼)‖ := by rw [← sum_mul, hK, one_mul]

/-- **The paired Duhamel formula of a Hermitian heat semigroup**: for a Hermitian matrix `K` and
vectors `w`, `q`, `⟨w, q⟩ = ⟨exp (-T K) w, q⟩ + ∫_0^T ⟨exp (-t K) w, K q⟩ dt`, with
`⟨a, b⟩ = star a ⬝ᵥ b` (the derivative of `t ↦ ⟨exp (-t K) w, q⟩` is `-⟨exp (-t K) w, K q⟩`). -/
theorem star_dotProduct_eq_add_integral_exp_neg_smul {Z : Type*} [Fintype Z] [DecidableEq Z]
    {K : Matrix Z Z ℂ} (hK : K.IsHermitian) (w q : Z → ℂ) (T : ℝ) :
    star w ⬝ᵥ q = star (NormedSpace.exp ((-T) • K) *ᵥ w) ⬝ᵥ q +
      ∫ t in (0 : ℝ)..T, star (NormedSpace.exp ((-t) • K) *ᵥ w) ⬝ᵥ (K *ᵥ q) := by
  have hd : ∀ (q' : Z → ℂ) (t : ℝ), HasDerivAt
      (fun s : ℝ ↦ star (NormedSpace.exp ((-s) • K) *ᵥ w) ⬝ᵥ q')
      (-(star (NormedSpace.exp ((-t) • K) *ᵥ w) ⬝ᵥ (K *ᵥ q'))) t := by
    intro q' t
    have hz : ∀ z, HasDerivAt (fun s : ℝ ↦ star ((NormedSpace.exp ((-s) • K) *ᵥ w) z) * q' z)
        (star (-((K *ᵥ (NormedSpace.exp ((-t) • K) *ᵥ w)) z)) * q' z) t := fun z ↦
      (hasDerivAt_exp_neg_smul_mulVec_apply K w t z).star.mul_const (q' z)
    have hs := HasDerivAt.fun_sum (u := univ) fun z _ ↦ hz z
    have e1 : (fun s : ℝ ↦ star (NormedSpace.exp ((-s) • K) *ᵥ w) ⬝ᵥ q') =
        fun s ↦ ∑ z ∈ univ, star ((NormedSpace.exp ((-s) • K) *ᵥ w) z) * q' z := rfl
    have h1 : star (NormedSpace.exp ((-t) • K) *ᵥ w) ⬝ᵥ (K *ᵥ q') =
        star (K *ᵥ (NormedSpace.exp ((-t) • K) *ᵥ w)) ⬝ᵥ q' := by
      rw [Matrix.star_mulVec K, ← dotProduct_mulVec, hK.eq]
    have e2 : -(star (NormedSpace.exp ((-t) • K) *ᵥ w) ⬝ᵥ (K *ᵥ q')) =
        ∑ z ∈ univ, star (-((K *ᵥ (NormedSpace.exp ((-t) • K) *ᵥ w)) z)) * q' z := by
      rw [h1]
      simp only [dotProduct, Pi.star_apply, star_neg, neg_mul, sum_neg_distrib]
    rw [e1, e2]
    exact hs
  have hψ : Continuous fun t : ℝ ↦ star (NormedSpace.exp ((-t) • K) *ᵥ w) ⬝ᵥ (K *ᵥ q) :=
    continuous_iff_continuousAt.2 fun t ↦ (hd (K *ᵥ q) t).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd q t)
    (hψ.neg.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_neg] at hF
  have h0 : star (NormedSpace.exp ((-(0 : ℝ)) • K) *ᵥ w) ⬝ᵥ q = star w ⬝ᵥ q := by
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, one_mulVec]
  rw [h0] at hF
  linear_combination hF

/-- The Dirichlet compression `P Dᴴ D P`, `P = diag 1_S`, of `Dᴴ D` is Hermitian. -/
theorem isHermitian_dirichlet_conjTranspose_mul_self {Y B : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype B] (D : Matrix B (Y × κ) ℂ) (S : Finset Y) :
    (diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) * (Dᴴ * D) *
      diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0)).IsHermitian := by
  have hP : (diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))ᴴ =
      diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext p
    simp only [Pi.star_apply]
    split_ifs <;> simp
  have h := isHermitian_mul_mul_conjTranspose
    (diagonal (fun p : Y × κ ↦ if p.1 ∈ S then (1 : ℂ) else 0))
    (isHermitian_conjTranspose_mul_self D)
  rwa [hP] at h

omit [Fintype ι] in
/-- **The product rule of the covariant difference**: for a real function `χ` on the sites,
`(D (χ u))(y, μ) = χ(y) (D u)(y, μ) + (χ(y + e_μ) - χ(y)) U(y, μ) u(y + e_μ)`. -/
theorem euclideanField_covariantDiffMatrix_mulVec_mul (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (χ : X → ℝ) (u : X × κ → ℂ) (y : X) (μ : ι) :
    euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * u z) (y, μ) =
      (χ y : ℂ) • euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) (y, μ) +
        ((χ (y + e μ) - χ y : ℝ) : ℂ) • (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField u (y + e μ)) := by
  have hwf : ∀ z, euclideanField (fun z : X × κ ↦ (χ z.1 : ℂ) * u z) z =
      (χ z : ℂ) • euclideanField u z := fun z ↦ by
    ext i
    simp [euclideanField]
  rw [euclideanField_covariantDiffMatrix_mulVec, euclideanField_covariantDiffMatrix_mulVec, hwf,
    hwf, map_smul]
  push_cast
  module

/-- For fields `p`, `q` supported in `S`, `⟨p, P Dᴴ D P q⟩ = ⟨D p, D q⟩`, `P = diag 1_S`. -/
theorem star_dotProduct_dirichlet_mulVec_eq {Y B : Type*} [Fintype Y] [DecidableEq Y] [Fintype B]
    (D : Matrix B (Y × κ) ℂ) (S : Finset Y) (p q : Y × κ → ℂ) (hp : ∀ z, z.1 ∉ S → p z = 0)
    (hq : ∀ z, z.1 ∉ S → q z = 0) :
    star p ⬝ᵥ ((diagonal (fun z : Y × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) * (Dᴴ * D) *
      diagonal (fun z : Y × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ q) =
      star (D *ᵥ p) ⬝ᵥ (D *ᵥ q) := by
  have hPq : diagonal (fun z : Y × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *ᵥ q = q := by
    funext z
    rw [mulVec_diagonal]
    by_cases hz : z.1 ∈ S
    · simp [hz]
    · simp [hz, hq z hz]
  have hPp : star p ᵥ* diagonal (fun z : Y × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) = star p := by
    funext z
    rw [vecMul_diagonal]
    by_cases hz : z.1 ∈ S
    · simp [hz]
    · simp [hz, hp z hz]
  rw [← mulVec_mulVec, hPq, ← mulVec_mulVec, dotProduct_mulVec, hPp, ← mulVec_mulVec,
    dotProduct_mulVec, star_mulVec]

/-- **The localized pairing identity**: for `p` supported in `S`, a real cutoff `χ`, and a field
`u` with `(Dᴴ D u)(y) = (Dᴴ J)(y) + f(y)` at the sites `y ∈ S` with `χ(y) ≠ 0`,
`⟨D p, D (χ u)⟩ = ∑_b χ(b₋) ⟨(D p)_b, J_b⟩ + ∑_b (δ_b χ) ⟨U_b p(b₊), J_b⟩ + ∑_y χ(y) ⟨p(y), f(y)⟩
- ∑_b (δ_b χ) ⟨U_b p(b₊), (D u)_b⟩ + ∑_b (δ_b χ) ⟨(D p)_b, U_b u(b₊)⟩`, with
`δ_b χ = χ(b₊) - χ(b₋)`, `b₋ = y`, `b₊ = y + e_μ` for `b = (y, μ)`: only the cutoff is differenced,
never the source `J`. For every unitary gauge field `U`. -/
theorem star_dotProduct_covariantDiffMatrix_mulVec_mul_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset X) (χ : X → ℝ)
    (p u : X × κ → ℂ) (J : (X × ι) × κ → ℂ) (f : X → 𝔼) (hp : ∀ z, z.1 ∉ S → p z = 0)
    (h : ∀ y ∈ S, χ y ≠ 0 → euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y) :
    star (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) ⬝ᵥ
        (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * u z) =
      ∑ b : X × ι, (χ b.1 : ℂ) *
          inner ℂ (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
            (euclideanField J b) +
        ∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) *
          inner ℂ ((U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField p (b.1 + e b.2)))
            (euclideanField J b) +
        ∑ y, (χ y : ℂ) * inner ℂ (euclideanField p y) (f y) -
        ∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) *
          inner ℂ ((U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField p (b.1 + e b.2)))
            (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) b) +
        ∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) *
          inner ℂ (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
            ((U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField u (b.1 + e b.2))) := by
  have hwf : ∀ (v : X × κ → ℂ) (z : X), euclideanField (fun z : X × κ ↦ (χ z.1 : ℂ) * v z) z =
      (χ z : ℂ) • euclideanField v z := fun v z ↦ by
    ext i
    simp [euclideanField]
  have E1 : star (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) ⬝ᵥ
      (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * u z) =
      ∑ b : X × ι, (χ b.1 : ℂ) *
          inner ℂ (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
            (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) b) +
        ∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) *
          inner ℂ (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
            ((U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField u (b.1 + e b.2))) := by
    rw [star_dotProduct_eq_sum_inner, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    obtain ⟨y, μ⟩ := b
    dsimp only
    rw [euclideanField_covariantDiffMatrix_mulVec_mul, inner_add_right, inner_smul_right,
      inner_smul_right]
  have E2 : star (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ
      (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) =
      ∑ b : X × ι, (χ b.1 : ℂ) *
          inner ℂ (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
            (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) b) +
        ∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) *
          inner ℂ ((U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField p (b.1 + e b.2)))
            (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) b) := by
    rw [star_dotProduct_eq_sum_inner, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    obtain ⟨y, μ⟩ := b
    dsimp only
    rw [euclideanField_covariantDiffMatrix_mulVec_mul, inner_add_left, inner_smul_left,
      inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  have E3 : star (fun z : X × κ ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ
      (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ
        u) =
      star (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ
        (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  have E4 : star (fun z : X × κ ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ
      (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ
        u) =
      star (fun z : X × κ ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ
        ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) +
        ∑ y, (χ y : ℂ) * inner ℂ (euclideanField p y) (f y) := by
    rw [star_dotProduct_eq_sum_inner, star_dotProduct_eq_sum_inner, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hwf p y, inner_smul_left, inner_smul_left, Complex.conj_ofReal]
    by_cases hy : χ y = 0
    · simp [hy]
    · by_cases hS : y ∈ S
      · rw [h y hS hy, inner_add_right]
        ring
      · have hp0 : euclideanField p y = 0 := by
          ext i
          simp [euclideanField, hp (y, i) hS]
        simp [hp0]
  have E5 : star (fun z : X × κ ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ
      ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) =
      star (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ J := by
    rw [dotProduct_mulVec, star_mulVec]
  have E6 : star (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * p z) ⬝ᵥ J =
      ∑ b : X × ι, (χ b.1 : ℂ) *
          inner ℂ (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
            (euclideanField J b) +
        ∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) *
          inner ℂ ((U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField p (b.1 + e b.2)))
            (euclideanField J b) := by
    rw [star_dotProduct_eq_sum_inner, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    obtain ⟨y, μ⟩ := b
    dsimp only
    rw [euclideanField_covariantDiffMatrix_mulVec_mul, inner_add_left, inner_smul_left,
      inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  linear_combination E1 - E2 - E3 + E4 + E5 + E6

omit [DecidableEq κ] in
/-- `‖∑_b r_b ⟨x_b, y_b⟩‖ ≤ ∑_b |r_b| ‖x_b‖ ‖y_b‖` for real coefficients. -/
theorem norm_sum_ofReal_mul_inner_le {B : Type*} (s : Finset B) (r : B → ℝ) (x y : B → 𝔼) :
    ‖∑ b ∈ s, (r b : ℂ) * inner ℂ (x b) (y b)‖ ≤ ∑ b ∈ s, |r b| * (‖x b‖ * ‖y b‖) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)

/-- **The five terms of the localized pairing, bounded**: under the hypotheses of
`star_dotProduct_covariantDiffMatrix_mulVec_mul_eq`, with `|χ| ≤ 1`, `|δ_b χ| ≤ a`, `‖J_b‖ ≤ H` on
the bonds with an end where `χ ≠ 0` and `‖f‖ ≤ H'` where `χ ≠ 0`,
`‖⟨D p, D (χ u)⟩‖ ≤ H ∑_b ‖(D p)_b‖ + a H ∑_b ‖p(b₊)‖ + H' ∑_y ‖p(y)‖
+ a ∑_{δ_b χ ≠ 0} ‖p(b₊)‖ ‖(D u)_b‖ + a ∑_{δ_b χ ≠ 0} ‖(D p)_b‖ ‖u(b₊)‖`. -/
theorem norm_star_dotProduct_covariantDiffMatrix_mulVec_mul_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (S : Finset X) (χ : X → ℝ)
    (p u : X × κ → ℂ) (J : (X × ι) × κ → ℂ) (f : X → 𝔼) {a H H' : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hH' : 0 ≤ H') (hp : ∀ z, z.1 ∉ S → p z = 0)
    (h : ∀ y ∈ S, χ y ≠ 0 → euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hχ1 : ∀ y, |χ y| ≤ 1) (hχa : ∀ b : X × ι, |χ (b.1 + e b.2) - χ b.1| ≤ a)
    (hJ : ∀ b : X × ι, χ b.1 ≠ 0 ∨ χ (b.1 + e b.2) ≠ 0 → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, χ y ≠ 0 → ‖f y‖ ≤ H') :
    ‖star (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) ⬝ᵥ
        (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ fun z ↦ (χ z.1 : ℂ) * u z)‖ ≤
      H * ∑ b : X × ι, ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b‖ +
        a * H * ∑ b : X × ι, ‖euclideanField p (b.1 + e b.2)‖ + H' * ∑ y, ‖euclideanField p y‖ +
        a * ∑ b ∈ univ.filter (fun b : X × ι ↦ χ (b.1 + e b.2) ≠ χ b.1),
          ‖euclideanField p (b.1 + e b.2)‖ *
            ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u) b‖ +
        a * ∑ b ∈ univ.filter (fun b : X × ι ↦ χ (b.1 + e b.2) ≠ χ b.1),
          ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b‖ *
            ‖euclideanField u (b.1 + e b.2)‖ := by
  rw [star_dotProduct_covariantDiffMatrix_mulVec_mul_eq e U S χ p u J f hp h]
  have hT : ∀ (b : X × ι) (v : 𝔼), ‖(U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) v‖ = ‖v‖ := fun b v ↦
    Unitary.norm_map _ v
  have h1 : ‖∑ b : X × ι, (χ b.1 : ℂ) *
      inner ℂ (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
        (euclideanField J b)‖ ≤
      H * ∑ b : X × ι, ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b‖ := by
    refine (norm_sum_ofReal_mul_inner_le _ _ _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    by_cases hb : χ b.1 = 0
    · rw [hb, abs_zero, zero_mul]
      exact mul_nonneg hH (norm_nonneg _)
    · have hJb := hJ b (Or.inl hb)
      have hG := norm_nonneg (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b)
      calc |χ b.1| * (‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b‖ *
            ‖euclideanField J b‖)
          ≤ 1 * (‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b‖ * H) :=
            mul_le_mul (hχ1 _) (mul_le_mul_of_nonneg_left hJb hG)
              (mul_nonneg hG (norm_nonneg _)) zero_le_one
        _ = H * ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p) b‖ := by ring
  have h2 : ‖∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) *
      inner ℂ ((U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField p (b.1 + e b.2)))
        (euclideanField J b)‖ ≤
      a * H * ∑ b : X × ι, ‖euclideanField p (b.1 + e b.2)‖ := by
    refine (norm_sum_ofReal_mul_inner_le _ _ _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    rw [hT]
    by_cases hb : χ (b.1 + e b.2) - χ b.1 = 0
    · rw [hb, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg ha hH) (norm_nonneg _)
    · have hor : χ b.1 ≠ 0 ∨ χ (b.1 + e b.2) ≠ 0 := by
        rcases eq_or_ne (χ b.1) 0 with h0 | h0
        · refine Or.inr fun h1 ↦ hb ?_
          rw [h0, h1, sub_zero]
        · exact Or.inl h0
      have hJb := hJ b hor
      have hP := norm_nonneg (euclideanField p (b.1 + e b.2))
      calc |χ (b.1 + e b.2) - χ b.1| * (‖euclideanField p (b.1 + e b.2)‖ * ‖euclideanField J b‖)
          ≤ a * (‖euclideanField p (b.1 + e b.2)‖ * H) :=
            mul_le_mul (hχa b) (mul_le_mul_of_nonneg_left hJb hP)
              (mul_nonneg hP (norm_nonneg _)) ha
        _ = a * H * ‖euclideanField p (b.1 + e b.2)‖ := by ring
  have h3 : ‖∑ y, (χ y : ℂ) * inner ℂ (euclideanField p y) (f y)‖ ≤
      H' * ∑ y, ‖euclideanField p y‖ := by
    refine (norm_sum_ofReal_mul_inner_le _ _ _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hy : χ y = 0
    · rw [hy, abs_zero, zero_mul]
      exact mul_nonneg hH' (norm_nonneg _)
    · have hP := norm_nonneg (euclideanField p y)
      calc |χ y| * (‖euclideanField p y‖ * ‖f y‖) ≤ 1 * (‖euclideanField p y‖ * H') :=
            mul_le_mul (hχ1 y) (mul_le_mul_of_nonneg_left (hf y hy) hP)
              (mul_nonneg hP (norm_nonneg _)) zero_le_one
        _ = H' * ‖euclideanField p y‖ := by ring
  have h4 : ∀ (x y : X × ι → 𝔼), (∀ b, ‖x b‖ = ‖euclideanField p (b.1 + e b.2)‖) →
      ‖∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) * inner ℂ (x b) (y b)‖ ≤
      a * ∑ b ∈ univ.filter (fun b : X × ι ↦ χ (b.1 + e b.2) ≠ χ b.1),
        ‖euclideanField p (b.1 + e b.2)‖ * ‖y b‖ := by
    intro x y hx
    refine (norm_sum_ofReal_mul_inner_le _ _ _ _).trans ?_
    rw [← sum_filter_of_ne (p := fun b : X × ι ↦ χ (b.1 + e b.2) ≠ χ b.1) ?_, mul_sum]
    swap
    · intro b _ hb hc
      apply hb
      rw [hc, sub_self, abs_zero, zero_mul]
    refine sum_le_sum fun b _ ↦ ?_
    rw [hx b]
    exact mul_le_mul_of_nonneg_right (hχa b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h5 : ∀ (x y : X × ι → 𝔼), (∀ b, ‖y b‖ = ‖euclideanField u (b.1 + e b.2)‖) →
      ‖∑ b : X × ι, ((χ (b.1 + e b.2) - χ b.1 : ℝ) : ℂ) * inner ℂ (x b) (y b)‖ ≤
      a * ∑ b ∈ univ.filter (fun b : X × ι ↦ χ (b.1 + e b.2) ≠ χ b.1),
        ‖x b‖ * ‖euclideanField u (b.1 + e b.2)‖ := by
    intro x y hy
    refine (norm_sum_ofReal_mul_inner_le _ _ _ _).trans ?_
    rw [← sum_filter_of_ne (p := fun b : X × ι ↦ χ (b.1 + e b.2) ≠ χ b.1) ?_, mul_sum]
    swap
    · intro b _ hb hc
      apply hb
      rw [hc, sub_self, abs_zero, zero_mul]
    refine sum_le_sum fun b _ ↦ ?_
    rw [hy b]
    exact mul_le_mul_of_nonneg_right (hχa b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h4' := h4 (fun b ↦ (U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField p (b.1 + e b.2)))
    (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ u)) fun b ↦ hT b _
  have h5' := h5 (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ p))
    (fun b ↦ (U ⟨b.1, b.2⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField u (b.1 + e b.2))) fun b ↦ hT b _
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3))
      h4')) h5')

/-- Where the cutoff `torusCutoff W r x` changes along a bond, both ends are at distance at least
`r - W` from `x` (the cutoff is `1` on `|z - x| + W - 1 ≤ r`). -/
theorem sub_le_torusDist_of_torusCutoff_add_single_ne [DecidableEq ι] {n : ℕ} [NeZero n] {W r : ℕ}
    (hW : 0 < W) (x y : ι → ZMod n) (μ : ι)
    (h : torusCutoff W r x (y + Pi.single μ 1) ≠ torusCutoff W r x y) :
    (r : ℝ) - W ≤ torusDist x y ∧ (r : ℝ) - W ≤ torusDist x (y + Pi.single μ 1) := by
  have h1 := torusDist_add_single_le y μ
  have hA := torusDist_triangle x y (y + Pi.single μ 1)
  have hB := torusDist_triangle x (y + Pi.single μ 1) y
  rw [torusDist_comm (y + Pi.single μ 1) y] at hB
  have hW1 : ((W - 1 : ℕ) : ℝ) = W - 1 := by rw [Nat.cast_sub hW, Nat.cast_one]
  by_contra hc
  rw [not_and_or] at hc
  have hP : torusDist x y + ((W - 1 : ℕ) : ℝ) ≤ r ∧
      torusDist x (y + Pi.single μ 1) + ((W - 1 : ℕ) : ℝ) ≤ r := by
    rcases hc with hc | hc
    · have := not_le.1 hc
      constructor <;> linarith
    · have := not_le.1 hc
      constructor <;> linarith
  exact h (by rw [torusCutoff_eq_one hW hP.2, torusCutoff_eq_one hW hP.1])

/-- Summing a function of the head `b₊ = b₋ + e_μ` of the bonds whose head is at distance at least
`ρ` from `x` gives `d` times the sum over the sites at distance at least `ρ`. -/
theorem sum_ite_le_norm_sq_add_single_eq [DecidableEq ι] {n : ℕ} [NeZero n] (x : ι → ZMod n)
    (ρ : ℝ) (g : (ι → ZMod n) → ℝ) :
    ∑ b : (ι → ZMod n) × ι, (if ρ ≤ torusDist x (b.1 + Pi.single b.2 1) then
      g (b.1 + Pi.single b.2 1) else 0) =
      Fintype.card ι * ∑ y ∈ univ.filter (fun y ↦ ρ ≤ torusDist x y), g y := by
  rw [Fintype.sum_prod_type, sum_comm, sum_filter]
  have h1 : ∀ μ : ι, ∑ y : ι → ZMod n, (if ρ ≤ torusDist x (y + Pi.single μ 1) then
      g (y + Pi.single μ 1) else 0) =
      ∑ y : ι → ZMod n, if ρ ≤ torusDist x y then g y else 0 := fun μ ↦
    Equiv.sum_comp (Equiv.addRight (Pi.single μ 1)) (fun y ↦ if ρ ≤ torusDist x y then g y else 0)
  rw [sum_congr rfl fun μ _ ↦ h1 μ, sum_const, card_univ, nsmul_eq_mul]

/-- **The localized pairing on the torus at the cutoff `χ = torusCutoff W r x`**: for `p`, `u`
supported in `S`, `∑_y ‖p(y)‖ ≤ N` and `ρ^d ∑_{|y - x| ≥ ρ} ‖p(y)‖² ≤ M` with `ρ = r - W > 0`, and
`u` solving `(Dᴴ D u)(y) = (Dᴴ J)(y) + f(y)` on `S ∩ {χ ≠ 0}` with `‖J‖ ≤ H`, `‖f‖ ≤ H'` there,
`‖⟨p, P Dᴴ D P (χ u)⟩‖ ≤ H ∑_b ‖(D p)_b‖ + (d H / W + H') N
+ W⁻¹ √(d M / ρ^d) (∑_{|b₋ - x| ≥ ρ} ‖(D u)_b‖²)^{1/2}
+ W⁻¹ (∑_{|b₋ - x| ≥ ρ} ‖(D p)_b‖²)^{1/2} (∑_{|b₋ - x| ≥ ρ} ‖u(b₊)‖²)^{1/2}`
(`norm_star_dotProduct_covariantDiffMatrix_mulVec_mul_le`, Cauchy-Schwarz on the bonds where the
cutoff changes). For every unitary gauge field `U` and every `S`. -/
theorem norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le [DecidableEq ι] {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {W r : ℕ} (hW : 0 < W) (hWr : W < r) (x : ι → ZMod n)
    (p u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
    {H H' N M : ℝ} (hH : 0 ≤ H) (hH' : 0 ≤ H') (hp : ∀ z, z.1 ∉ S → p z = 0)
    (hu : ∀ z, z.1 ∉ S → u z = 0) (hN : ∑ y, ‖euclideanField p y‖ ≤ N)
    (hM : ((r : ℝ) - W) ^ Fintype.card ι *
      ∑ y ∈ univ.filter (fun y ↦ (r : ℝ) - W ≤ torusDist x y), ‖euclideanField p y‖ ^ 2 ≤ M)
    (heq : ∀ y ∈ S, torusCutoff W r x y ≠ 0 →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusCutoff W r x b.1 ≠ 0 ∨
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ 0 → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, torusCutoff W r x y ≠ 0 → ‖f y‖ ≤ H') :
    ‖star p ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
        ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
        diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ
        fun z ↦ (torusCutoff W r x z.1 : ℂ) * u z)‖ ≤
      H * ∑ b : (ι → ZMod n) × ι,
          ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ +
        (Fintype.card ι * H / W + H') * N +
        (W : ℝ)⁻¹ * (√(Fintype.card ι * M / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)) +
        (W : ℝ)⁻¹ *
          (√(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ ^ 2) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2)) := by
  have hq : ∀ z : (ι → ZMod n) × κ, z.1 ∉ S → (torusCutoff W r x z.1 : ℂ) * u z = 0 :=
    fun z hz ↦ by rw [hu z hz, mul_zero]
  have hρ : 0 < (r : ℝ) - W := sub_pos.2 (Nat.cast_lt.2 hWr)
  have hWi : (0 : ℝ) ≤ (W : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg W)
  rw [star_dotProduct_dirichlet_mulVec_eq _ S p _ hp hq]
  refine (norm_star_dotProduct_covariantDiffMatrix_mulVec_mul_le (Pi.single · 1) U S
    (torusCutoff W r x) p u J f hWi hH hH' hp heq
    (fun y ↦ (abs_of_nonneg (torusCutoff_nonneg W r x y)).trans_le (torusCutoff_le_one hW r x y))
    (fun b ↦ abs_torusCutoff_add_single_sub_le hW r x b.1 b.2) hJ hf).trans ?_
  have hA : ∀ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      (r : ℝ) - W ≤ torusDist x b.1 ∧ (r : ℝ) - W ≤ torusDist x (b.1 + Pi.single b.2 1) :=
    fun b hb ↦ sub_le_torusDist_of_torusCutoff_add_single_ne hW x b.1 b.2 (mem_filter.1 hb).2
  have hsub : univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1) ⊆
      univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1) :=
    fun b hb ↦ mem_filter.2 ⟨mem_univ _, (hA b hb).1⟩
  have hshift : ∑ b : (ι → ZMod n) × ι, ‖euclideanField p (b.1 + Pi.single b.2 1)‖ =
      Fintype.card ι * ∑ y, ‖euclideanField p y‖ := by
    rw [Fintype.sum_prod_type, sum_comm]
    have h1 : ∀ μ : ι, ∑ y : ι → ZMod n, ‖euclideanField p (y + Pi.single μ 1)‖ =
        ∑ y, ‖euclideanField p y‖ := fun μ ↦
      Equiv.sum_comp (Equiv.addRight (Pi.single μ 1)) (fun y ↦ ‖euclideanField p y‖)
    rw [sum_congr rfl fun μ _ ↦ h1 μ, sum_const, card_univ, nsmul_eq_mul]
  have hp2 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      ‖euclideanField p (b.1 + Pi.single b.2 1)‖ ^ 2 ≤
      Fintype.card ι * M / ((r : ℝ) - W) ^ Fintype.card ι := by
    have hρd : 0 < ((r : ℝ) - W) ^ Fintype.card ι := pow_pos hρ _
    have h1 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
        torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
        ‖euclideanField p (b.1 + Pi.single b.2 1)‖ ^ 2 ≤
        ∑ b : (ι → ZMod n) × ι, (if (r : ℝ) - W ≤ torusDist x (b.1 + Pi.single b.2 1) then
          ‖euclideanField p (b.1 + Pi.single b.2 1)‖ ^ 2 else 0) := by
      rw [sum_filter]
      refine sum_le_sum fun b _ ↦ ?_
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd (hA b (mem_filter.2 ⟨mem_univ _, h2⟩)).2 h3
      · positivity
      · exact le_rfl
    rw [sum_ite_le_norm_sq_add_single_eq x ((r : ℝ) - W)
      (fun y ↦ ‖euclideanField p y‖ ^ 2)] at h1
    rw [le_div_iff₀ hρd]
    have h2 := mul_le_mul_of_nonneg_left h1 hρd.le
    nlinarith [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hX4 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      ‖euclideanField p (b.1 + Pi.single b.2 1)‖ *
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ≤
      √(Fintype.card ι * M / ((r : ℝ) - W) ^ Fintype.card ι) *
        √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
          ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul (Real.sqrt_le_sqrt hp2)
      (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ by positivity))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hX5 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ *
        ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ≤
      √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
          ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ ^ 2) *
        √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
          ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul
      (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ by positivity))
      (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ by positivity))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left hX4 hWi
  have h5 := mul_le_mul_of_nonneg_left hX5 hWi
  have hX3 : (Fintype.card ι * H / W + H') * ∑ y, ‖euclideanField p y‖ ≤
      (Fintype.card ι * H / W + H') * N :=
    mul_le_mul_of_nonneg_left hN
      (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) (Nat.cast_nonneg _)) hH')
  rw [hshift]
  have e3 : (W : ℝ)⁻¹ * H * (Fintype.card ι * ∑ y, ‖euclideanField p y‖) +
      H' * ∑ y, ‖euclideanField p y‖ =
      (Fintype.card ι * H / W + H') * ∑ y, ‖euclideanField p y‖ := by ring
  linarith

/-- If `g ≤ a b₁ + C + k b₂` on `[0, T]` with `g`, `b₁`, `b₂` continuous there, then
`∫_0^T g ≤ a ∫_0^T b₁ + T C + k ∫_0^T b₂`. -/
theorem intervalIntegral_le_mul_add_add_mul {g b₁ b₂ : ℝ → ℝ} {T a C k : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Set.Icc 0 T)) (h₁ : ContinuousOn b₁ (Set.Icc 0 T))
    (h₂ : ContinuousOn b₂ (Set.Icc 0 T))
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ a * b₁ t + C + k * b₂ t) :
    ∫ t in (0 : ℝ)..T, g t ≤
      a * (∫ t in (0 : ℝ)..T, b₁ t) + T * C + k * ∫ t in (0 : ℝ)..T, b₂ t := by
  have i₁ : IntervalIntegrable b₁ MeasureTheory.volume 0 T := h₁.intervalIntegrable_of_Icc hT
  have i₂ : IntervalIntegrable b₂ MeasureTheory.volume 0 T := h₂.intervalIntegrable_of_Icc hT
  have iC : IntervalIntegrable (fun _ : ℝ ↦ C) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  calc ∫ t in (0 : ℝ)..T, g t ≤ ∫ t in (0 : ℝ)..T, (a * b₁ t + C + k * b₂ t) :=
        intervalIntegral.integral_mono_on hT (hg.intervalIntegrable_of_Icc hT)
          (((i₁.const_mul a).add iC).add (i₂.const_mul k)) hle
    _ = a * (∫ t in (0 : ℝ)..T, b₁ t) + T * C + k * ∫ t in (0 : ℝ)..T, b₂ t := by
        rw [intervalIntegral.integral_add ((i₁.const_mul a).add iC) (i₂.const_mul k),
          intervalIntegral.integral_add (i₁.const_mul a) iC, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero]
/-- **The initial term of the local estimate**: for `0 ≤ T ≤ n²`, `x ∈ S`, a colour vector `c`
and a field `u`, with `χ = torusCutoff W r x`,
`‖⟨exp (-T P Dᴴ D P) δ_x c, χ u⟩‖ ≤ (10^d / √(T + 1)^d)^{1/2} ‖c‖ (∑_{χ ≠ 0} ‖u‖²)^{1/2}`
(`sqrt_pow_mul_sum_norm_sq_covariantHeat_single_le`, Cauchy-Schwarz and `|χ| ≤ 1`). -/
theorem norm_star_dotProduct_covariantHeat_torusCutoff_mul_le [DecidableEq ι] {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {W r : ℕ} (hW : 0 < W) {T : ℝ}
    (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n} (hx : x ∈ S) (c : κ → ℂ)
    (u : (ι → ZMod n) × κ → ℂ) :
    ‖star (NormedSpace.exp ((-T) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ)
        else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) ⬝ᵥ (fun z : (ι → ZMod n) × κ ↦
              (torusCutoff W r x z.1 : ℂ) * u z)‖ ≤ √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card
              ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ * √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0),
              ‖euclideanField u y‖ ^ 2) := by
  have hN0 := norm_nonneg (WithLp.toLp 2 c : 𝔼)
  have hwq : ∀ y, euclideanField (fun z : (ι → ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) y =
      (torusCutoff W r x y : ℂ) • euclideanField u y :=
    fun y ↦ by
      ext i
      simp [euclideanField]
  have hqle : ∀ y, ‖euclideanField (fun z : (ι → ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) y‖
      ≤ ‖euclideanField u y‖ := fun y ↦ by
    rw [hwq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((abs_of_nonneg (torusCutoff_nonneg W r x y)).trans_le (torusCutoff_le_one hW r x y))
  have hP := sqrt_pow_mul_sum_norm_sq_covariantHeat_single_le U S hT hTn hx c
  have hq0 : 0 < √(T + 1) ^ Fintype.card ι := pow_pos (Real.sqrt_pos.2 (by linarith)) _
  have hpT : √(∑ y, ‖euclideanField (NormedSpace.exp ((-T) • (diagonal (fun z : (ι → ZMod n) × κ ↦
      if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) y‖ ^ 2) ≤ √(10 ^ Fintype.card ι / √(T +
              1) ^ Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
    have h1 : ∑ y, ‖euclideanField (NormedSpace.exp ((-T) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if
        z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) y‖ ^ 2 ≤ 10 ^ Fintype.card ι / √(T + 1) ^
              Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
      linarith
    calc _ ≤ √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) :=
        Real.sqrt_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN0]
  rw [star_dotProduct_eq_sum_inner]
  calc _ ≤ ∑ y, ‖euclideanField (NormedSpace.exp ((-T) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if
      z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) y‖ * ‖euclideanField (fun z : (ι → ZMod
              n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) y‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ norm_inner_le_norm _ _)
    _ = ∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0),
        ‖euclideanField (NormedSpace.exp ((-T) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S
            then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) y‖ * ‖euclideanField (fun z : (ι → ZMod
              n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) y‖ :=
        (sum_filter_of_ne (p := fun y ↦ torusCutoff W r x y ≠ 0) fun y _ h h0 ↦ h (by
          rw [hwq, h0, Complex.ofReal_zero, zero_smul, norm_zero, mul_zero])).symm
    _ ≤ √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0),
          ‖euclideanField (NormedSpace.exp ((-T) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S
              then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) y‖ ^ 2) *
        √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0),
          ‖euclideanField (fun z : (ι → ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) y‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ y, ‖euclideanField (NormedSpace.exp ((-T) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1
        ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) y‖ ^ 2) * √(∑ y ∈ univ.filter (fun y ↦
              torusCutoff W r x y ≠ 0), ‖euclideanField u y‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun y _ _ ↦ by positivity))
          (Real.sqrt_le_sqrt (sum_le_sum fun y _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hqle y) 2))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hpT (Real.sqrt_nonneg _)

/-- **The Duhamel integral of the local estimate**: under the hypotheses of
`norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le` on `u`, `J`, `f`, with
`p_t = exp (-t P Dᴴ D P) δ_x c`, `0 ≤ T ≤ n²` and `ρ = r - W > 0`,
`‖∫_0^T ⟨p_t, P Dᴴ D P (χ u)⟩ dt‖ ≤ H (3 d + 1) 30^d √(T + 1) ‖c‖
+ T ((d H / W + H') ‖c‖ + W⁻¹ (d d! 120^d / ρ^d)^{1/2} ‖c‖ ‖D u‖_{2, far})
+ W⁻¹ ‖u(·₊)‖_{2, far} (2 (3 d + 2) d! 120^d (T + 1) / ρ^d)^{1/2} ‖c‖`, "far" meaning the bonds with
`|b₋ - x| ≥ ρ` (the pointwise bound at each `t`, the time-integrated gradient bound
`integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le` and the off-diagonal bounds). -/
theorem norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le [DecidableEq ι] {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {W r : ℕ} (hW : 0 < W)
    (hWr : W < r) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n} (hx : x ∈ S)
    (c : κ → ℂ) (u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
        {H H' : ℝ} (hH : 0 ≤ H)
    (hH' : 0 ≤ H') (hu : ∀ z, z.1 ∉ S → u z = 0)
    (heq : ∀ y ∈ S, torusCutoff W r x y ≠ 0 →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusCutoff W r x b.1 ≠ 0 ∨
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ 0 → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, torusCutoff W r x y ≠ 0 → ‖f y‖ ≤ H') :
    ‖∫ t in (0 : ℝ)..T, star (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈
        S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦
              if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ (fun z : (ι →
              ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z))‖ ≤
      H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
        T * ((Fintype.card ι * H / W + H') * ‖(WithLp.toLp 2 c : 𝔼)‖ + (W : ℝ)⁻¹ * (√(Fintype.card ι
            * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^ Fintype.card ι)
            * ‖(WithLp.toLp 2 c : 𝔼)‖ *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) * (√(2 * (3 * Fintype.card ι + 2) *
            (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^
            Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖) := by
  have hρ : 0 < (r : ℝ) - W := sub_pos.2 (Nat.cast_lt.2 hWr)
  have hWi : (0 : ℝ) ≤ (W : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg W)
  have hN0 := norm_nonneg (WithLp.toLp 2 c : 𝔼)
  have hδ : ∀ z : (ι → ZMod n) × κ, z.1 ∉ S → (if z.1 = x then c z.2 else 0) = 0 :=
    fun z hz ↦ ite_eq_right_iff.2 fun h ↦ (hz (h ▸ hx)).elim
  have hcont : Continuous fun t : ℝ ↦ star (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n)
      × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦
              if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ (fun z : (ι →
              ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z)) := by
    have he : ∀ z, Continuous fun t : ℝ ↦ (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) ×
        κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) z := fun z ↦
      continuous_iff_continuousAt.2 fun t ↦
        (hasDerivAt_exp_neg_smul_mulVec_apply _ _ t z).continuousAt
    exact continuous_finsetSum _ fun z _ ↦ (he z).star.mul continuous_const
  have hb1 : ContinuousOn (fun t : ℝ ↦ ∑ b, ‖euclideanField (covariantDiffMatrix (Pi.single · 1)
      (fun _ _ ↦ True) U *ᵥ (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈
      S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖) (Set.Icc 0 T) :=
    (continuous_finsetSum _ fun b _ ↦
      (continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm).continuousOn
  have hb2 : ContinuousOn (fun t : ℝ ↦ √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
      torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
      (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)
      *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2)) (Set.Icc 0 T) :=
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun b _ ↦
      (continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm.pow 2)).continuousOn
  have hsM : √(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι * ‖(WithLp.toLp 2
      c : 𝔼)‖ ^ 2) / ((r : ℝ) - W) ^ Fintype.card ι) =
      √(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^
          Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
    rw [show (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι *
        ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) / ((r : ℝ) - W) ^ Fintype.card ι =
      Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^
          Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN0]
  have hQ : ∫ t in (0 : ℝ)..T, ‖star (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦
      if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦
              if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ (fun z : (ι →
              ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z))‖ ≤
      H * (∫ t in (0 : ℝ)..T, ∑ b, ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦
          True) U *ᵥ (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then
          (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖) +
        T * ((Fintype.card ι * H / W + H') * ‖(WithLp.toLp 2 c : 𝔼)‖ + (W : ℝ)⁻¹ * (√(Fintype.card ι
            * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^ Fintype.card ι)
            * ‖(WithLp.toLp 2 c : 𝔼)‖ *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) * ∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter
            (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1), ‖euclideanField
            (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ (NormedSpace.exp ((-t) •
            (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2) := by
    refine intervalIntegral_le_mul_add_add_mul hT hcont.norm.continuousOn hb1 hb2 fun t ht ↦ ?_
    have hpt := norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le U S hW hWr x
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) u J f
      hH hH' (fun z hz ↦ exp_neg_smul_dirichlet_mulVec_apply_eq_zero _ S _ hδ t z hz) hu
      (sum_norm_covariantHeat_single_le U S ht.1 hx c)
      (pow_mul_sum_filter_norm_sq_covariantHeat_single_le U S ht.1 (ht.2.trans hTn) hx c hρ.le)
      heq hJ hf
    rw [hsM] at hpt
    refine hpt.trans_eq ?_
    ring
  have h58 := integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le U S hT hTn hx c
  have h59 := pow_mul_sq_integral_sqrt_sum_filter_norm_sq_covariantDiff_heat_single_le U S hT hTn hx
    c hρ
  have hI2 : ∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
      torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
      (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)
      *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2) ≤ √(2 * (3 * Fintype.card ι + 2)
              * (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^
              Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
        torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2) :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ Real.sqrt_nonneg _
    have hρd : 0 < ((r : ℝ) - W) ^ Fintype.card ι := pow_pos hρ _
    have h1 : (∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
        torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2)) ^ 2 ≤
        2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) /
            ((r : ℝ) - W) ^ Fintype.card ι *
          ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρd]
      linarith
    calc _ = |∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
        torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2)| := (abs_of_nonneg h0).symm
      _ ≤ √(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T +
          1) /
          ((r : ℝ) - W) ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) := Real.abs_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN0]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans (hQ.trans ?_)
  have hk : 0 ≤ (W : ℝ)⁻¹ * √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist
      x b.1), ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) := mul_nonneg hWi (Real.sqrt_nonneg _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h58 hH) le_rfl)
    (mul_le_mul_of_nonneg_left hI2 hk)

/-- **The local estimate of a covariant Dirichlet equation with a rough source**: on the torus,
let `χ = torusCutoff W r x` with `0 < W < r`, `x ∈ S`, and let `u` be supported in `S` with
`(Dᴴ D u)(y) = (Dᴴ J)(y) + f(y)` at the sites `y ∈ S` where `χ(y) ≠ 0`, `‖J_b‖ ≤ H` on the bonds
with an end where `χ ≠ 0`, and `‖f‖ ≤ H'` where `χ ≠ 0`. Then for `0 ≤ T ≤ n²`, with `ρ = r - W`,
`‖u(x)‖ ≤ (10^d / √(T + 1)^d)^{1/2} ‖u‖_{2, χ ≠ 0} + H (3 d + 1) 30^d √(T + 1) + T (d H / W + H')
+ T W⁻¹ (d d! 120^d / ρ^d)^{1/2} ‖D u‖_{2, far}
+ W⁻¹ (2 (3 d + 2) d! 120^d (T + 1) / ρ^d)^{1/2} ‖u(·₊)‖_{2, far}`, "far" meaning the bonds with
`|b₋ - x| ≥ ρ`, for every unitary gauge field `U` and every Dirichlet set `S` (pair the Duhamel
formula `star_dotProduct_eq_add_integral_exp_neg_smul` of `P Dᴴ D P` with `δ_x u(x)` and `χ u`;
`χ(x) = 1`). No derivative, Hölder norm or curl of `J` enters. The two `far` norms run over the
whole outer tail `|b₋ - x| ≥ ρ`, with no upper radius: they are not norms on a ball around `x`. At
`T = R²` with `W` AND `r - W` of order `R / d` (e.g. `r = 3 W`; at `W = N`, `r = N + 1`, `ρ = 1`
and those powers are lost) the coefficients have the powers `R^{-d/2}`, `R^{1 - d/2}`, `R`, `R²`;
that reading is not stated separately. The bound in ball norms is
`norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball` (through the annulus form
`norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus`). -/
theorem norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_local [DecidableEq ι] {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {W r : ℕ} (hW : 0 < W)
    (hWr : W < r) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n} (hx : x ∈ S)
    (u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) {H H' : ℝ}
        (hH : 0 ≤ H)
    (hH' : 0 ≤ H') (hu : ∀ z, z.1 ∉ S → u z = 0)
    (heq : ∀ y ∈ S, torusCutoff W r x y ≠ 0 →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusCutoff W r x b.1 ≠ 0 ∨
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ 0 → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, torusCutoff W r x y ≠ 0 → ‖f y‖ ≤ H') :
    ‖euclideanField u x‖ ≤
      √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card ι) * √(∑ y ∈ univ.filter (fun y ↦ torusCutoff
          W r x y ≠ 0), ‖euclideanField u y‖ ^ 2) +
        H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1)) + T * (Fintype.card ι * H /
            W + H') +
        T * ((W : ℝ)⁻¹ * (√(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) /
            ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * (√(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^
            Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
              ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2)) := by
  obtain ⟨c, hc⟩ : ∃ c : κ → ℂ, c = fun i ↦ u (x, i) := ⟨_, rfl⟩
  have hcN : ‖(WithLp.toLp 2 c : 𝔼)‖ = ‖euclideanField u x‖ := by
    rw [hc]
    rfl
  rw [← hcN]
  have hWi : (0 : ℝ) ≤ (W : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg W)
  have hN0 := norm_nonneg (WithLp.toLp 2 c : 𝔼)
  have hχx : torusCutoff W r x x = 1 := torusCutoff_eq_one hW (by
    rw [torusDist_self, zero_add]
    exact_mod_cast (Nat.sub_le W 1).trans hWr.le)
  have hK := isHermitian_dirichlet_conjTranspose_mul_self (covariantDiffMatrix (Pi.single · 1) (fun
      _ _ ↦ True) U) S
  have hDu := star_dotProduct_eq_add_integral_exp_neg_smul hK (fun p : (ι → ZMod n) × κ ↦ if p.1 = x
      then c p.2 else 0) (fun z : (ι → ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) T
  have hL : ‖star (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) ⬝ᵥ (fun z : (ι → ZMod n)
      × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z)‖ = ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
    rw [star_dotProduct_eq_sum_inner, sum_eq_single x]
    · have h1 : euclideanField (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) x =
        (WithLp.toLp 2 c : 𝔼) := by
        ext i
        simp [euclideanField]
      have h2 : euclideanField (fun z : (ι → ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) x =
          (WithLp.toLp 2 c : 𝔼) := by
        ext i
        simp [euclideanField, hχx, hc]
      rw [h1, h2, inner_self_eq_norm_sq_to_K]
      simp
    · intro y _ hy
      have h3 : euclideanField (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) y = 0 := by
        ext i
        simp [euclideanField, hy]
      rw [h3, inner_zero_left]
    · intro h
      exact absurd (mem_univ x) h
  have hT1 := norm_star_dotProduct_covariantHeat_torusCutoff_mul_le U S (r := r) hW hT hTn hx c u
  have hint := norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le U S hW hWr hT hTn hx
    c u J f hH hH' hu heq hJ hf
  have hmain : ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 ≤ √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card ι) *
      ‖(WithLp.toLp 2 c : 𝔼)‖ * √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0),
      ‖euclideanField u y‖ ^ 2) +
      (H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
        T * ((Fintype.card ι * H / W + H') * ‖(WithLp.toLp 2 c : 𝔼)‖ + (W : ℝ)⁻¹ * (√(Fintype.card ι
            * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^ Fintype.card ι)
            * ‖(WithLp.toLp 2 c : 𝔼)‖ *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) * (√(2 * (3 * Fintype.card ι + 2) *
            (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^
            Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖)) := by
    rw [← hL, hDu]
    exact (norm_add_le _ _).trans (add_le_add hT1 hint)
  have hΦ : 0 ≤ √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card ι) * √(∑ y ∈ univ.filter (fun y ↦
      torusCutoff W r x y ≠ 0), ‖euclideanField u y‖ ^ 2) +
        H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1)) + T * (Fintype.card ι * H /
            W + H') +
        T * ((W : ℝ)⁻¹ * (√(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) /
            ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * (√(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^
            Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
              ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2)) :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hH (by positivity)))
      (mul_nonneg hT (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hH)
        (Nat.cast_nonneg _)) hH')))
      (mul_nonneg hT (mul_nonneg hWi (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
      (mul_nonneg hWi (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hfin : ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 ≤ ‖(WithLp.toLp 2 c : 𝔼)‖ * (√(10 ^ Fintype.card ι / √(T +
      1) ^ Fintype.card ι) * √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0), ‖euclideanField
      u y‖ ^ 2) +
        H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1)) + T * (Fintype.card ι * H /
            W + H') +
        T * ((W : ℝ)⁻¹ * (√(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) /
            ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * (√(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^
            Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
              ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2))) := hmain.trans_eq (by ring)
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hΦ
  · refine le_of_mul_le_mul_left ?_ hpos
    rw [← sq]
    exact hfin

/-- Both ends of a bond with an end where `torusCutoff W r x` is nonzero lie at distance at most
`#ι (r + W - 1) + 1` from `x` (`torusDist_le_of_torusCutoff_ne_zero` and one unit step). -/
theorem torusDist_le_add_one_of_torusCutoff_ne_zero_or [DecidableEq ι] {n : ℕ} [NeZero n]
    {W r : ℕ} (x y : ι → ZMod n) (μ : ι)
    (h : torusCutoff W r x y ≠ 0 ∨ torusCutoff W r x (y + Pi.single μ 1) ≠ 0) :
    torusDist x y ≤ Fintype.card ι * ((r + (W - 1) : ℕ) : ℝ) + 1 ∧
      torusDist x (y + Pi.single μ 1) ≤ Fintype.card ι * ((r + (W - 1) : ℕ) : ℝ) + 1 := by
  have h1 := torusDist_add_single_le y μ
  have hA := torusDist_triangle x y (y + Pi.single μ 1)
  have hB := torusDist_triangle x (y + Pi.single μ 1) y
  rw [torusDist_comm (y + Pi.single μ 1) y] at hB
  rcases h with h | h
  · have h2 := torusDist_le_of_torusCutoff_ne_zero h
    constructor <;> linarith
  · have h2 := torusDist_le_of_torusCutoff_ne_zero h
    constructor <;> linarith

/-- **The localized pairing on the torus, solution factors on the annulus**: under the hypotheses
of `norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le`, for every finite set `B` of bonds
that contains every bond where the cutoff `χ = torusCutoff W r x` changes,
`‖⟨p, P Dᴴ D P (χ u)⟩‖ ≤ H ∑_b ‖(D p)_b‖ + (d H / W + H') N
+ W⁻¹ √(d M / ρ^d) (∑_{b ∈ B} ‖(D u)_b‖²)^{1/2}
+ W⁻¹ (∑_{|b₋ - x| ≥ ρ} ‖(D p)_b‖²)^{1/2} (∑_{b ∈ B} ‖u(b₊)‖²)^{1/2}`, `ρ = r - W`: only the
heat-kernel factors are enlarged to the outer tail; the two factors of `u` keep the bonds where the
cutoff changes (Cauchy-Schwarz on those bonds). The outer tail `{|b₋ - x| ≥ ρ}` is such a set
(`sub_le_torusDist_of_torusCutoff_add_single_ne`); that case is stated and proved separately as
`norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le`. -/
theorem norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le_annulus [DecidableEq ι] {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {W r : ℕ} (hW : 0 < W) (hWr : W < r) (x : ι → ZMod n)
    (p u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
    (B : Finset ((ι → ZMod n) × ι))
    (hB : ∀ b : (ι → ZMod n) × ι,
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1 → b ∈ B)
    {H H' N M : ℝ} (hH : 0 ≤ H) (hH' : 0 ≤ H') (hp : ∀ z, z.1 ∉ S → p z = 0)
    (hu : ∀ z, z.1 ∉ S → u z = 0) (hN : ∑ y, ‖euclideanField p y‖ ≤ N)
    (hM : ((r : ℝ) - W) ^ Fintype.card ι *
      ∑ y ∈ univ.filter (fun y ↦ (r : ℝ) - W ≤ torusDist x y), ‖euclideanField p y‖ ^ 2 ≤ M)
    (heq : ∀ y ∈ S, torusCutoff W r x y ≠ 0 →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusCutoff W r x b.1 ≠ 0 ∨
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ 0 → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, torusCutoff W r x y ≠ 0 → ‖f y‖ ≤ H') :
    ‖star p ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
        ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *
        diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ
        fun z ↦ (torusCutoff W r x z.1 : ℂ) * u z)‖ ≤
      H * ∑ b : (ι → ZMod n) × ι,
          ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ +
        (Fintype.card ι * H / W + H') * N +
        (W : ℝ)⁻¹ * (√(Fintype.card ι * M / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ B,
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)) +
        (W : ℝ)⁻¹ *
          (√(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ ^ 2) *
          √(∑ b ∈ B,
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2)) := by
  have hq : ∀ z : (ι → ZMod n) × κ, z.1 ∉ S → (torusCutoff W r x z.1 : ℂ) * u z = 0 :=
    fun z hz ↦ by rw [hu z hz, mul_zero]
  have hρ : 0 < (r : ℝ) - W := sub_pos.2 (Nat.cast_lt.2 hWr)
  have hWi : (0 : ℝ) ≤ (W : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg W)
  rw [star_dotProduct_dirichlet_mulVec_eq _ S p _ hp hq]
  refine (norm_star_dotProduct_covariantDiffMatrix_mulVec_mul_le (Pi.single · 1) U S
    (torusCutoff W r x) p u J f hWi hH hH' hp heq
    (fun y ↦ (abs_of_nonneg (torusCutoff_nonneg W r x y)).trans_le (torusCutoff_le_one hW r x y))
    (fun b ↦ abs_torusCutoff_add_single_sub_le hW r x b.1 b.2) hJ hf).trans ?_
  have hA : ∀ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      (r : ℝ) - W ≤ torusDist x b.1 ∧ (r : ℝ) - W ≤ torusDist x (b.1 + Pi.single b.2 1) :=
    fun b hb ↦ sub_le_torusDist_of_torusCutoff_add_single_ne hW x b.1 b.2 (mem_filter.1 hb).2
  have hsub : univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1) ⊆
      univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1) :=
    fun b hb ↦ mem_filter.2 ⟨mem_univ _, (hA b hb).1⟩
  have hsubB : univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1) ⊆ B :=
    fun b hb ↦ hB b (mem_filter.1 hb).2
  have hshift : ∑ b : (ι → ZMod n) × ι, ‖euclideanField p (b.1 + Pi.single b.2 1)‖ =
      Fintype.card ι * ∑ y, ‖euclideanField p y‖ := by
    rw [Fintype.sum_prod_type, sum_comm]
    have h1 : ∀ μ : ι, ∑ y : ι → ZMod n, ‖euclideanField p (y + Pi.single μ 1)‖ =
        ∑ y, ‖euclideanField p y‖ := fun μ ↦
      Equiv.sum_comp (Equiv.addRight (Pi.single μ 1)) (fun y ↦ ‖euclideanField p y‖)
    rw [sum_congr rfl fun μ _ ↦ h1 μ, sum_const, card_univ, nsmul_eq_mul]
  have hp2 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      ‖euclideanField p (b.1 + Pi.single b.2 1)‖ ^ 2 ≤
      Fintype.card ι * M / ((r : ℝ) - W) ^ Fintype.card ι := by
    have hρd : 0 < ((r : ℝ) - W) ^ Fintype.card ι := pow_pos hρ _
    have h1 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
        torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
        ‖euclideanField p (b.1 + Pi.single b.2 1)‖ ^ 2 ≤
        ∑ b : (ι → ZMod n) × ι, (if (r : ℝ) - W ≤ torusDist x (b.1 + Pi.single b.2 1) then
          ‖euclideanField p (b.1 + Pi.single b.2 1)‖ ^ 2 else 0) := by
      rw [sum_filter]
      refine sum_le_sum fun b _ ↦ ?_
      split_ifs with h2 h3
      · exact le_rfl
      · exact absurd (hA b (mem_filter.2 ⟨mem_univ _, h2⟩)).2 h3
      · positivity
      · exact le_rfl
    rw [sum_ite_le_norm_sq_add_single_eq x ((r : ℝ) - W)
      (fun y ↦ ‖euclideanField p y‖ ^ 2)] at h1
    rw [le_div_iff₀ hρd]
    have h2 := mul_le_mul_of_nonneg_left h1 hρd.le
    nlinarith [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hX4 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      ‖euclideanField p (b.1 + Pi.single b.2 1)‖ *
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ≤
      √(Fintype.card ι * M / ((r : ℝ) - W) ^ Fintype.card ι) *
        √(∑ b ∈ B,
          ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul (Real.sqrt_le_sqrt hp2)
      (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsubB fun b _ _ ↦ by positivity))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hX5 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1),
      ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ *
        ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ≤
      √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1),
          ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ p) b‖ ^ 2) *
        √(∑ b ∈ B,
          ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul
      (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ by positivity))
      (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsubB fun b _ _ ↦ by positivity))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left hX4 hWi
  have h5 := mul_le_mul_of_nonneg_left hX5 hWi
  have hX3 : (Fintype.card ι * H / W + H') * ∑ y, ‖euclideanField p y‖ ≤
      (Fintype.card ι * H / W + H') * N :=
    mul_le_mul_of_nonneg_left hN
      (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hH) (Nat.cast_nonneg _)) hH')
  rw [hshift]
  have e3 : (W : ℝ)⁻¹ * H * (Fintype.card ι * ∑ y, ‖euclideanField p y‖) +
      H' * ∑ y, ‖euclideanField p y‖ =
      (Fintype.card ι * H / W + H') * ∑ y, ‖euclideanField p y‖ := by ring
  linarith

/-- **The Duhamel integral of the local estimate, solution factors on the annulus**: under the
hypotheses of `norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le`, for every finite set
`B` of bonds containing every bond where `torusCutoff W r x` changes, the same bound holds with
`‖D u‖_{2, far}` and `‖u(·₊)‖_{2, far}` replaced by the sums over `B`
(`norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le_annulus` at each time). -/
theorem norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le_annulus [DecidableEq ι]
    {n : ℕ} [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {W r : ℕ} (hW : 0 < W)
    (hWr : W < r) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n} (hx : x ∈ S)
    (c : κ → ℂ) (u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
    (B : Finset ((ι → ZMod n) × ι))
    (hB : ∀ b : (ι → ZMod n) × ι,
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1 → b ∈ B)
        {H H' : ℝ} (hH : 0 ≤ H)
    (hH' : 0 ≤ H') (hu : ∀ z, z.1 ∉ S → u z = 0)
    (heq : ∀ y ∈ S, torusCutoff W r x y ≠ 0 →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusCutoff W r x b.1 ≠ 0 ∨
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ 0 → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, torusCutoff W r x y ≠ 0 → ‖f y‖ ≤ H') :
    ‖∫ t in (0 : ℝ)..T, star (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈
        S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦
              if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ (fun z : (ι →
              ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z))‖ ≤
      H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
        T * ((Fintype.card ι * H / W + H') * ‖(WithLp.toLp 2 c : 𝔼)‖ + (W : ℝ)⁻¹ * (√(Fintype.card ι
            * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^ Fintype.card ι)
            * ‖(WithLp.toLp 2 c : 𝔼)‖ *
          √(∑ b ∈ B,
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * √(∑ b ∈ B,
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) * (√(2 * (3 * Fintype.card ι + 2) *
            (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^
            Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖) := by
  have hρ : 0 < (r : ℝ) - W := sub_pos.2 (Nat.cast_lt.2 hWr)
  have hWi : (0 : ℝ) ≤ (W : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg W)
  have hN0 := norm_nonneg (WithLp.toLp 2 c : 𝔼)
  have hδ : ∀ z : (ι → ZMod n) × κ, z.1 ∉ S → (if z.1 = x then c z.2 else 0) = 0 :=
    fun z hz ↦ ite_eq_right_iff.2 fun h ↦ (hz (h ▸ hx)).elim
  have hcont : Continuous fun t : ℝ ↦ star (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n)
      × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦
              if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ (fun z : (ι →
              ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z)) := by
    have he : ∀ z, Continuous fun t : ℝ ↦ (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) ×
        κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) z := fun z ↦
      continuous_iff_continuousAt.2 fun t ↦
        (hasDerivAt_exp_neg_smul_mulVec_apply _ _ t z).continuousAt
    exact continuous_finsetSum _ fun z _ ↦ (he z).star.mul continuous_const
  have hb1 : ContinuousOn (fun t : ℝ ↦ ∑ b, ‖euclideanField (covariantDiffMatrix (Pi.single · 1)
      (fun _ _ ↦ True) U *ᵥ (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈
      S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖) (Set.Icc 0 T) :=
    (continuous_finsetSum _ fun b _ ↦
      (continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm).continuousOn
  have hb2 : ContinuousOn (fun t : ℝ ↦ √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
      torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
      (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)
      *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2)) (Set.Icc 0 T) :=
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun b _ ↦
      (continuous_euclideanField_mulVec_exp_neg_smul_mulVec _ _ _ b).norm.pow 2)).continuousOn
  have hsM : √(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι * ‖(WithLp.toLp 2
      c : 𝔼)‖ ^ 2) / ((r : ℝ) - W) ^ Fintype.card ι) =
      √(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^
          Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
    rw [show (Fintype.card ι : ℝ) * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι *
        ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) / ((r : ℝ) - W) ^ Fintype.card ι =
      Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^
          Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN0]
  have hQ : ∫ t in (0 : ℝ)..T, ‖star (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦
      if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) ⬝ᵥ ((diagonal (fun z : (ι → ZMod n) × κ ↦
              if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)) *ᵥ (fun z : (ι →
              ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z))‖ ≤
      H * (∫ t in (0 : ℝ)..T, ∑ b, ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦
          True) U *ᵥ (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then
          (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖) +
        T * ((Fintype.card ι * H / W + H') * ‖(WithLp.toLp 2 c : 𝔼)‖ + (W : ℝ)⁻¹ * (√(Fintype.card ι
            * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^ Fintype.card ι)
            * ‖(WithLp.toLp 2 c : 𝔼)‖ *
          √(∑ b ∈ B,
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * √(∑ b ∈ B,
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) * ∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter
            (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤ torusDist x b.1), ‖euclideanField
            (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ (NormedSpace.exp ((-t) •
            (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2) := by
    refine intervalIntegral_le_mul_add_add_mul hT hcont.norm.continuousOn hb1 hb2 fun t ht ↦ ?_
    have hpt := norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le_annulus U S hW hWr x
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0)) u J f B hB
      hH hH' (fun z hz ↦ exp_neg_smul_dirichlet_mulVec_apply_eq_zero _ S _ hδ t z hz) hu
      (sum_norm_covariantHeat_single_le U S ht.1 hx c)
      (pow_mul_sum_filter_norm_sq_covariantHeat_single_le U S ht.1 (ht.2.trans hTn) hx c hρ.le)
      heq hJ hf
    rw [hsM] at hpt
    refine hpt.trans_eq ?_
    ring
  have h58 := integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le U S hT hTn hx c
  have h59 := pow_mul_sq_integral_sqrt_sum_filter_norm_sq_covariantDiff_heat_single_le U S hT hTn hx
    c hρ
  have hI2 : ∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
      torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
      (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0)
      *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2) ≤ √(2 * (3 * Fintype.card ι + 2)
              * (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^
              Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ := by
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
        torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2) :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ Real.sqrt_nonneg _
    have hρd : 0 < ((r : ℝ) - W) ^ Fintype.card ι := pow_pos hρ _
    have h1 : (∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
        torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2)) ^ 2 ≤
        2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) /
            ((r : ℝ) - W) ^ Fintype.card ι *
          ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρd]
      linarith
    calc _ = |∫ t in (0 : ℝ)..T, √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ (r : ℝ) - W ≤
        torusDist x b.1), ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ
        (NormedSpace.exp ((-t) • (diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else
        0) *
          ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix
              (Pi.single · 1) (fun _ _ ↦ True) U) *
          diagonal (fun z : (ι → ZMod n) × κ ↦ if z.1 ∈ S then (1 : ℂ) else 0))) *ᵥ (fun p : (ι →
              ZMod n) × κ ↦ if p.1 = x then c p.2 else 0))) b‖ ^ 2)| := (abs_of_nonneg h0).symm
      _ ≤ √(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T +
          1) /
          ((r : ℝ) - W) ^ Fintype.card ι * ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2) := Real.abs_le_sqrt h1
      _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hN0]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans (hQ.trans ?_)
  have hk : 0 ≤ (W : ℝ)⁻¹ * √(∑ b ∈ B, ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) :=
    mul_nonneg hWi (Real.sqrt_nonneg _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h58 hH) le_rfl)
    (mul_le_mul_of_nonneg_left hI2 hk)

/-- **The local estimate with solution norms on the annulus**: under the hypotheses of
`norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_local`, for every finite set `B` of bonds
containing every bond where `χ = torusCutoff W r x` changes,
`‖u(x)‖ ≤ (10^d / √(T + 1)^d)^{1/2} ‖u‖_{2, χ ≠ 0} + H (3 d + 1) 30^d √(T + 1) + T (d H / W + H')
+ T W⁻¹ (d d! 120^d / ρ^d)^{1/2} (∑_{b ∈ B} ‖(D u)_b‖²)^{1/2}
+ W⁻¹ (2 (3 d + 2) d! 120^d (T + 1) / ρ^d)^{1/2} (∑_{b ∈ B} ‖u(b₊)‖²)^{1/2}`, `ρ = r - W`, for every
unitary gauge field `U` and every Dirichlet set `S`. With `B` the bonds where `χ` changes, every
norm of `u` is read within distance `#ι (r + W - 1) + 1` of `x`
(`torusDist_le_add_one_of_torusCutoff_ne_zero_or`); the ball form is
`norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball`. -/
theorem norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus [DecidableEq ι] {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {W r : ℕ} (hW : 0 < W)
    (hWr : W < r) {T : ℝ} (hT : 0 ≤ T) (hTn : T ≤ (n : ℝ) ^ 2) {x : ι → ZMod n} (hx : x ∈ S)
    (u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
    (B : Finset ((ι → ZMod n) × ι))
    (hB : ∀ b : (ι → ZMod n) × ι,
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ torusCutoff W r x b.1 → b ∈ B) {H H' : ℝ}
        (hH : 0 ≤ H)
    (hH' : 0 ≤ H') (hu : ∀ z, z.1 ∉ S → u z = 0)
    (heq : ∀ y ∈ S, torusCutoff W r x y ≠ 0 →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusCutoff W r x b.1 ≠ 0 ∨
      torusCutoff W r x (b.1 + Pi.single b.2 1) ≠ 0 → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, torusCutoff W r x y ≠ 0 → ‖f y‖ ≤ H') :
    ‖euclideanField u x‖ ≤
      √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card ι) * √(∑ y ∈ univ.filter (fun y ↦ torusCutoff
          W r x y ≠ 0), ‖euclideanField u y‖ ^ 2) +
        H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1)) + T * (Fintype.card ι * H /
            W + H') +
        T * ((W : ℝ)⁻¹ * (√(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) /
            ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ B,
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * (√(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^
            Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ B,
              ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2)) := by
  obtain ⟨c, hc⟩ : ∃ c : κ → ℂ, c = fun i ↦ u (x, i) := ⟨_, rfl⟩
  have hcN : ‖(WithLp.toLp 2 c : 𝔼)‖ = ‖euclideanField u x‖ := by
    rw [hc]
    rfl
  rw [← hcN]
  have hWi : (0 : ℝ) ≤ (W : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg W)
  have hN0 := norm_nonneg (WithLp.toLp 2 c : 𝔼)
  have hχx : torusCutoff W r x x = 1 := torusCutoff_eq_one hW (by
    rw [torusDist_self, zero_add]
    exact_mod_cast (Nat.sub_le W 1).trans hWr.le)
  have hK := isHermitian_dirichlet_conjTranspose_mul_self (covariantDiffMatrix (Pi.single · 1) (fun
      _ _ ↦ True) U) S
  have hDu := star_dotProduct_eq_add_integral_exp_neg_smul hK (fun p : (ι → ZMod n) × κ ↦ if p.1 = x
      then c p.2 else 0) (fun z : (ι → ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) T
  have hL : ‖star (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) ⬝ᵥ (fun z : (ι → ZMod n)
      × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z)‖ = ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 := by
    rw [star_dotProduct_eq_sum_inner, sum_eq_single x]
    · have h1 : euclideanField (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) x =
        (WithLp.toLp 2 c : 𝔼) := by
        ext i
        simp [euclideanField]
      have h2 : euclideanField (fun z : (ι → ZMod n) × κ ↦ (torusCutoff W r x z.1 : ℂ) * u z) x =
          (WithLp.toLp 2 c : 𝔼) := by
        ext i
        simp [euclideanField, hχx, hc]
      rw [h1, h2, inner_self_eq_norm_sq_to_K]
      simp
    · intro y _ hy
      have h3 : euclideanField (fun p : (ι → ZMod n) × κ ↦ if p.1 = x then c p.2 else 0) y = 0 := by
        ext i
        simp [euclideanField, hy]
      rw [h3, inner_zero_left]
    · intro h
      exact absurd (mem_univ x) h
  have hT1 := norm_star_dotProduct_covariantHeat_torusCutoff_mul_le U S (r := r) hW hT hTn hx c u
  have hint := norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le_annulus U S hW hWr hT
    hTn hx c u J f B hB hH hH' hu heq hJ hf
  have hmain : ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 ≤ √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card ι) *
      ‖(WithLp.toLp 2 c : 𝔼)‖ * √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0),
      ‖euclideanField u y‖ ^ 2) +
      (H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
        T * ((Fintype.card ι * H / W + H') * ‖(WithLp.toLp 2 c : 𝔼)‖ + (W : ℝ)⁻¹ * (√(Fintype.card ι
            * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) / ((r : ℝ) - W) ^ Fintype.card ι)
            * ‖(WithLp.toLp 2 c : 𝔼)‖ *
          √(∑ b ∈ B,
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * √(∑ b ∈ B,
            ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) * (√(2 * (3 * Fintype.card ι + 2) *
            (Fintype.card ι).factorial * 120 ^ Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^
            Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖)) := by
    rw [← hL, hDu]
    exact (norm_add_le _ _).trans (add_le_add hT1 hint)
  have hΦ : 0 ≤ √(10 ^ Fintype.card ι / √(T + 1) ^ Fintype.card ι) * √(∑ y ∈ univ.filter (fun y ↦
      torusCutoff W r x y ≠ 0), ‖euclideanField u y‖ ^ 2) +
        H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1)) + T * (Fintype.card ι * H /
            W + H') +
        T * ((W : ℝ)⁻¹ * (√(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) /
            ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ B,
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * (√(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^
            Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ B,
              ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2)) :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hH (by positivity)))
      (mul_nonneg hT (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hH)
        (Nat.cast_nonneg _)) hH')))
      (mul_nonneg hT (mul_nonneg hWi (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
      (mul_nonneg hWi (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hfin : ‖(WithLp.toLp 2 c : 𝔼)‖ ^ 2 ≤ ‖(WithLp.toLp 2 c : 𝔼)‖ * (√(10 ^ Fintype.card ι / √(T +
      1) ^ Fintype.card ι) * √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W r x y ≠ 0), ‖euclideanField
      u y‖ ^ 2) +
        H * ((3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι * √(T + 1)) + T * (Fintype.card ι * H /
            W + H') +
        T * ((W : ℝ)⁻¹ * (√(Fintype.card ι * ((Fintype.card ι).factorial * 120 ^ Fintype.card ι) /
            ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ B,
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2)))
                +
        (W : ℝ)⁻¹ * (√(2 * (3 * Fintype.card ι + 2) * (Fintype.card ι).factorial * 120 ^
            Fintype.card ι * (T + 1) / ((r : ℝ) - W) ^ Fintype.card ι) *
          √(∑ b ∈ B,
              ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2))) := hmain.trans_eq (by ring)
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hΦ
  · refine le_of_mul_le_mul_left ?_ hpos
    rw [← sq]
    exact hfin

/-- **The coefficients of the annulus bound at the ball scale**: let `R ≥ 1`, `W > 0` with
`R ≤ 16 d W`. If `X` is at most the right side of
`norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus` at `T = R²`, `r = 3 W`, with
norms `a₀ ≤ a`, `g₀ ≤ g` and `v₀ ≤ √d a`, then
`X ≤ A a / √(R^d) + 16 d √(d d! (960 d)^d) R g / √(R^d) + (2 (3 d + 1) 30^d + 16 d²) R H + R² H'`
with `A = √((16 d)^d) + √(10^d) + 16 d √d √(4 (3 d + 2) d! (960 d)^d)` (real arithmetic only:
`√(R² + 1) ≤ 2 R`, `r - W = 2 W ≥ R / (8 d)` and `R / W ≤ 16 d`). -/
theorem le_ball_bound_of_le_annulus_bound {d W : ℕ} (hW : 0 < W)
    {R H H' X a a₀ g g₀ v₀ : ℝ} (hR : 1 ≤ R) (hRW : R ≤ 16 * d * W)
    (hH : 0 ≤ H) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (hg₀ : 0 ≤ g₀) (hg : g₀ ≤ g)
    (hv₀ : 0 ≤ v₀) (hv : v₀ ≤ √d * a)
    (hX : X ≤ √(10 ^ d / √(R ^ 2 + 1) ^ d) * a₀ + H * ((3 * d + 1) * 30 ^ d * √(R ^ 2 + 1)) +
      R ^ 2 * (d * H / W + H') +
      R ^ 2 * ((W : ℝ)⁻¹ * (√(d * (d.factorial * 120 ^ d) / (((3 * W : ℕ) : ℝ) - W) ^ d) * g₀)) +
      (W : ℝ)⁻¹ * (√(2 * (3 * d + 2) * d.factorial * 120 ^ d * (R ^ 2 + 1) /
        (((3 * W : ℕ) : ℝ) - W) ^ d) * v₀)) :
    X ≤ (√((16 * d) ^ d) + √(10 ^ d) +
          16 * d * √d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d)) * a / √(R ^ d) +
        16 * d * √(d * (d.factorial * (960 * d) ^ d)) * R * g / √(R ^ d) +
        (2 * (3 * d + 1) * 30 ^ d + 16 * d ^ 2) * R * H + R ^ 2 * H' := by
  have hR0 : 0 < R := by linarith
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hρ : ((3 * W : ℕ) : ℝ) - W = 2 * W := by push_cast; ring
  rw [hρ] at hX
  have hρ0 : (0 : ℝ) < 2 * W := by linarith
  have hRd : 0 < R ^ d := pow_pos hR0 d
  have hq : 0 < √(R ^ d) := Real.sqrt_pos.2 hRd
  have ha0 : 0 ≤ a := ha₀.trans ha
  have hRW' : R / W ≤ 16 * d := by
    rw [div_le_iff₀ hW0]
    linarith
  have key : (120 * R) ^ d ≤ (960 * d * (2 * W)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have hRq : R ≤ √(R ^ 2 + 1) := (Real.le_sqrt hR0.le (by positivity)).2 (by linarith)
  have t1 : √(10 ^ d / √(R ^ 2 + 1) ^ d) * a₀ ≤ √(10 ^ d) * a / √(R ^ d) := by
    have h1 : √(10 ^ d / √(R ^ 2 + 1) ^ d) ≤ √(10 ^ d) / √(R ^ d) := by
      rw [← Real.sqrt_div' _ hRd.le]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hRd
        (pow_le_pow_left₀ hR0.le hRq d))
    rw [mul_div_right_comm]
    exact mul_le_mul h1 ha ha₀ (div_nonneg (Real.sqrt_nonneg _) hq.le)
  have h2R : √(R ^ 2 + 1) ≤ 2 * R := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have t2 : H * ((3 * d + 1) * 30 ^ d * √(R ^ 2 + 1)) ≤ 2 * (3 * d + 1) * 30 ^ d * R * H := by
    calc H * ((3 * d + 1) * 30 ^ d * √(R ^ 2 + 1)) ≤ H * ((3 * d + 1) * 30 ^ d * (2 * R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2R (by positivity)) hH
      _ = 2 * (3 * d + 1) * 30 ^ d * R * H := by ring
  have t3 : R ^ 2 * (d * H / W + H') ≤ 16 * d ^ 2 * R * H + R ^ 2 * H' := by
    have e : R ^ 2 * (d * H / W + H') = R * d * H * (R / W) + R ^ 2 * H' := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [e]
    have h3 : R * d * H * (R / W) ≤ R * d * H * (16 * d) :=
      mul_le_mul_of_nonneg_left hRW' (mul_nonneg (mul_nonneg hR0.le (Nat.cast_nonneg d)) hH)
    linarith
  have hs4 : √(d * (d.factorial * 120 ^ d) / (2 * W) ^ d) ≤
      √(d * (d.factorial * (960 * d) ^ d)) / √(R ^ d) := by
    rw [← Real.sqrt_div' _ hRd.le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (pow_pos hρ0 d) hRd]
    calc (d : ℝ) * (d.factorial * 120 ^ d) * R ^ d = d * d.factorial * (120 * R) ^ d := by
          rw [mul_pow]
          ring
      _ ≤ d * d.factorial * (960 * d * (2 * W)) ^ d :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = d * (d.factorial * (960 * d) ^ d) * (2 * W) ^ d := by
          rw [mul_pow (960 * (d : ℝ)) (2 * (W : ℝ)) d]
          ring
  have hRW2 : R ^ 2 * (W : ℝ)⁻¹ ≤ 16 * d * R := by
    calc R ^ 2 * (W : ℝ)⁻¹ = R * (R / W) := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ R * (16 * d) := mul_le_mul_of_nonneg_left hRW' hR0.le
      _ = 16 * d * R := by ring
  have hc4 : (0 : ℝ) ≤ 16 * d * R := mul_nonneg (by positivity) hR0.le
  have t4 : R ^ 2 * ((W : ℝ)⁻¹ * (√(d * (d.factorial * 120 ^ d) / (2 * W) ^ d) * g₀)) ≤
      16 * d * √(d * (d.factorial * (960 * d) ^ d)) * R * g / √(R ^ d) := by
    calc R ^ 2 * ((W : ℝ)⁻¹ * (√(d * (d.factorial * 120 ^ d) / (2 * W) ^ d) * g₀)) =
          R ^ 2 * (W : ℝ)⁻¹ * √(d * (d.factorial * 120 ^ d) / (2 * W) ^ d) * g₀ := by ring
      _ ≤ 16 * d * R * (√(d * (d.factorial * (960 * d) ^ d)) / √(R ^ d)) * g :=
          mul_le_mul (mul_le_mul hRW2 hs4 (Real.sqrt_nonneg _) hc4) hg hg₀
            (mul_nonneg hc4 (div_nonneg (Real.sqrt_nonneg _) hq.le))
      _ = 16 * d * √(d * (d.factorial * (960 * d) ^ d)) * R * g / √(R ^ d) := by ring
  have hs5 : √(2 * (3 * d + 2) * d.factorial * 120 ^ d * (R ^ 2 + 1) / (2 * W) ^ d) ≤
      √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * R / √(R ^ d) := by
    have e : √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * R / √(R ^ d) =
        √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d * R ^ 2 / R ^ d) := by
      rw [Real.sqrt_div' _ hRd.le, Real.sqrt_mul' _ (sq_nonneg R), Real.sqrt_sq hR0.le]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (pow_pos hρ0 d) hRd]
    have hR2 : R ^ 2 + 1 ≤ 2 * R ^ 2 := by nlinarith
    have hA : (0 : ℝ) ≤ 2 * (3 * d + 2) * d.factorial * 120 ^ d := by positivity
    calc 2 * (3 * d + 2) * d.factorial * 120 ^ d * (R ^ 2 + 1) * R ^ d ≤
          2 * (3 * d + 2) * d.factorial * 120 ^ d * (2 * R ^ 2) * R ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 hA) hRd.le
      _ = 4 * (3 * d + 2) * d.factorial * R ^ 2 * (120 * R) ^ d := by
          rw [mul_pow]
          ring
      _ ≤ 4 * (3 * d + 2) * d.factorial * R ^ 2 * (960 * d * (2 * W)) ^ d :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 * (3 * d + 2) * d.factorial * (960 * d) ^ d * R ^ 2 * (2 * W) ^ d := by
          rw [mul_pow (960 * (d : ℝ)) (2 * (W : ℝ)) d]
          ring
  have hRW5 : (W : ℝ)⁻¹ * R ≤ 16 * d := by
    rw [← div_eq_inv_mul]
    exact hRW'
  have hc5 : 0 ≤ √d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * a / √(R ^ d) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ha0) hq.le
  have t5 : (W : ℝ)⁻¹ * (√(2 * (3 * d + 2) * d.factorial * 120 ^ d * (R ^ 2 + 1) / (2 * W) ^ d) *
      v₀) ≤ 16 * d * √d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * a / √(R ^ d) := by
    calc (W : ℝ)⁻¹ * (√(2 * (3 * d + 2) * d.factorial * 120 ^ d * (R ^ 2 + 1) / (2 * W) ^ d) *
          v₀) ≤ (W : ℝ)⁻¹ * (√(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * R / √(R ^ d) *
            (√d * a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hs5 hv hv₀
            (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR0.le) hq.le)) (inv_nonneg.2 hW0.le)
      _ = (W : ℝ)⁻¹ * R * (√d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * a /
            √(R ^ d)) := by ring
      _ ≤ 16 * d * (√d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * a / √(R ^ d)) :=
          mul_le_mul_of_nonneg_right hRW5 hc5
      _ = 16 * d * √d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d) * a / √(R ^ d) := by
          ring
  have hsum := hX.trans (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5)
  have hextra : 0 ≤ √((16 * d) ^ d) * a / √(R ^ d) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha0) hq.le
  exact (hsum.trans (le_add_of_nonneg_left hextra)).trans_eq (by ring)

/-- **The ball form at small radius**: for `R ≥ 1` with `R^d ≤ (16 d)^d`, a bound `X ≤ a`
(with `a, g ≥ 0`, `H, H' ≥ 0`) gives the ball form of
`le_ball_bound_of_le_annulus_bound`, since `a ≤ √((16 d)^d) a / √(R^d)`. -/
theorem le_ball_bound_of_le_of_pow_le {d : ℕ} {R H H' X a g : ℝ} (hR : 1 ≤ R)
    (hRd : R ^ d ≤ (16 * d) ^ d) (hH : 0 ≤ H) (hH' : 0 ≤ H') (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hX : X ≤ a) :
    X ≤ (√((16 * d) ^ d) + √(10 ^ d) +
          16 * d * √d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d)) * a / √(R ^ d) +
        16 * d * √(d * (d.factorial * (960 * d) ^ d)) * R * g / √(R ^ d) +
        (2 * (3 * d + 1) * 30 ^ d + 16 * d ^ 2) * R * H + R ^ 2 * H' := by
  have hR0 : 0 < R := by linarith
  have hq : 0 < √(R ^ d) := Real.sqrt_pos.2 (pow_pos hR0 d)
  have h1 : a ≤ √((16 * d) ^ d) * a / √(R ^ d) := by
    rw [le_div_iff₀ hq, mul_comm a (√(R ^ d))]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRd) ha
  have h2 : 0 ≤ (√(10 ^ d) + 16 * d * √d * √(4 * (3 * d + 2) * d.factorial * (960 * d) ^ d)) *
        a / √(R ^ d) +
      16 * d * √(d * (d.factorial * (960 * d) ^ d)) * R * g / √(R ^ d) +
      (2 * (3 * d + 1) * 30 ^ d + 16 * d ^ 2) * R * H + R ^ 2 * H' :=
    add_nonneg (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by positivity) ha) hq.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hR0.le) hg) hq.le))
      (mul_nonneg (mul_nonneg (by positivity) hR0.le) hH)) (mul_nonneg (by positivity) hH')
  exact (hX.trans h1).trans ((le_add_of_nonneg_right h2).trans_eq (by ring))

/-- **The local estimate in ball norms**: on the torus `(ℤ/n)^ι`, `d = #ι`, let `1 ≤ R ≤ n`,
`x ∈ S`, and let `u` be supported in `S` with `(Dᴴ D u)(y) = (Dᴴ J)(y) + f(y)` at the sites
`y ∈ S` with `|y - x| ≤ R`, `‖J_b‖ ≤ H` on the bonds with tail `|b₋ - x| ≤ R` and `‖f‖ ≤ H'` on
`|y - x| ≤ R`. Then
`‖u(x)‖ ≤ A_d R^{-d/2} ‖u‖_{2, B_R} + B_d R^{1 - d/2} ‖D u‖_{2, B_R} + C_d R H + R² H'`, with
`‖u‖_{2, B_R}` over the sites `|y - x| ≤ R`, `‖D u‖_{2, B_R}` over the bonds with tail there,
`A_d = √((16 d)^d) + √(10^d) + 16 d √d √(4 (3 d + 2) d! (960 d)^d)`,
`B_d = 16 d √(d d! (960 d)^d)` and `C_d = 2 (3 d + 1) 30^d + 16 d²`, for every unitary gauge
field `U` and every Dirichlet set `S`. No derivative, Hölder norm or curl of `J` enters. For
`d ≥ 1` and `R ≥ 16 d` this is `norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus`
at `W = ⌊R / (8 d)⌋`, `r = 3 W`, `T = R²`, with `B` the bonds with both ends in the ball: every
bond where the cutoff changes or has a nonzero end lies there
(`torusDist_le_add_one_of_torusCutoff_ne_zero_or`, `d (4 W - 1) + 1 ≤ R`); then
`le_ball_bound_of_le_annulus_bound`. Otherwise `‖u(x)‖ ≤ ‖u‖_{2, B_R}` and `R^d ≤ (16 d)^d`
(`le_ball_bound_of_le_of_pow_le`). -/
theorem norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball [DecidableEq ι] {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (S : Finset (ι → ZMod n)) {R : ℝ} (hR : 1 ≤ R) (hRn : R ≤ n) {x : ι → ZMod n} (hx : x ∈ S)
    (u : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
    {H H' : ℝ} (hH : 0 ≤ H) (hH' : 0 ≤ H') (hu : ∀ z, z.1 ∉ S → u z = 0)
    (heq : ∀ y ∈ S, torusDist x y ≤ R →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hJ : ∀ b : (ι → ZMod n) × ι, torusDist x b.1 ≤ R → ‖euclideanField J b‖ ≤ H)
    (hf : ∀ y, torusDist x y ≤ R → ‖f y‖ ≤ H') :
    ‖euclideanField u x‖ ≤
      (√((16 * Fintype.card ι) ^ Fintype.card ι) + √(10 ^ Fintype.card ι) +
          16 * Fintype.card ι * √(Fintype.card ι) * √(4 * (3 * Fintype.card ι + 2) *
            (Fintype.card ι).factorial * (960 * Fintype.card ι) ^ Fintype.card ι)) *
          √(∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ R), ‖euclideanField u y‖ ^ 2) /
          √(R ^ Fintype.card ι) +
        16 * Fintype.card ι * √(Fintype.card ι * ((Fintype.card ι).factorial *
            (960 * Fintype.card ι) ^ Fintype.card ι)) * R *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ torusDist x b.1 ≤ R),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2) /
          √(R ^ Fintype.card ι) +
        (2 * (3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι + 16 * Fintype.card ι ^ 2) * R * H +
        R ^ 2 * H' := by
  have hR0 : 0 < R := by linarith
  have hx0 : ‖euclideanField u x‖ ≤
      √(∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ R), ‖euclideanField u y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (euclideanField u x))]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun y ↦ ‖euclideanField u y‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_filter.2 ⟨mem_univ x, by rw [torusDist_self]; exact hR0.le⟩))
  by_cases hl : 1 ≤ Fintype.card ι ∧ 16 * (Fintype.card ι : ℝ) ≤ R
  swap
  · have hsmall : R ^ Fintype.card ι ≤ (16 * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
      · rw [h0, pow_zero, pow_zero]
      · exact pow_le_pow_left₀ hR0.le (not_le.1 fun h ↦ hl ⟨hpos, h⟩).le _
    exact le_ball_bound_of_le_of_pow_le hR hsmall hH hH' (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hx0
  obtain ⟨hd, h16⟩ := hl
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ, W = ⌊R / (8 * (Fintype.card ι : ℝ))⌋₊ := ⟨_, rfl⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have h8 : (0 : ℝ) < 8 * Fintype.card ι := by linarith
  have hfl1 : (W : ℝ) ≤ R / (8 * Fintype.card ι) := by
    rw [hWdef]
    exact Nat.floor_le (div_nonneg hR0.le h8.le)
  have hfl2 : R / (8 * Fintype.card ι) < W + 1 := by
    rw [hWdef]
    exact Nat.lt_floor_add_one _
  have hW1 : 1 ≤ W := by
    rw [hWdef, Nat.one_le_floor_iff, le_div_iff₀ h8]
    linarith
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hWR : 8 * (Fintype.card ι : ℝ) * W ≤ R := by
    rw [le_div_iff₀ h8] at hfl1
    linarith
  have hRW : R ≤ 16 * (Fintype.card ι : ℝ) * W := by
    rw [div_lt_iff₀ h8] at hfl2
    linarith [mul_le_mul_of_nonneg_left hW1' h8.le]
  have hW : 0 < W := hW1
  have hrad : (Fintype.card ι : ℝ) * ((3 * W + (W - 1) : ℕ) : ℝ) + 1 ≤ R := by
    have h4 : ((3 * W + (W - 1) : ℕ) : ℝ) ≤ 4 * W :=
      calc ((3 * W + (W - 1) : ℕ) : ℝ) ≤ ((4 * W : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
        _ = 4 * W := by push_cast; ring
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι)
    linarith
  have hB : ∀ b : (ι → ZMod n) × ι,
      torusCutoff W (3 * W) x (b.1 + Pi.single b.2 1) ≠ torusCutoff W (3 * W) x b.1 →
      b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
        torusDist x b.1 ≤ R ∧ torusDist x (b.1 + Pi.single b.2 1) ≤ R) := by
    intro b hb
    have hor : torusCutoff W (3 * W) x b.1 ≠ 0 ∨
        torusCutoff W (3 * W) x (b.1 + Pi.single b.2 1) ≠ 0 := by
      rcases eq_or_ne (torusCutoff W (3 * W) x b.1) 0 with h0 | h0
      · exact Or.inr fun h1 ↦ hb (by rw [h0, h1])
      · exact Or.inl h0
    have h2 := torusDist_le_add_one_of_torusCutoff_ne_zero_or x b.1 b.2 hor
    exact mem_filter.2 ⟨mem_univ _, h2.1.trans hrad, h2.2.trans hrad⟩
  have heq' : ∀ y ∈ S, torusCutoff W (3 * W) x y ≠ 0 →
      euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ u) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y :=
    fun y hy hχ ↦ heq y hy ((torusDist_le_of_torusCutoff_ne_zero hχ).trans (by linarith))
  have hJ' : ∀ b : (ι → ZMod n) × ι, torusCutoff W (3 * W) x b.1 ≠ 0 ∨
      torusCutoff W (3 * W) x (b.1 + Pi.single b.2 1) ≠ 0 → ‖euclideanField J b‖ ≤ H :=
    fun b hb ↦ hJ b ((torusDist_le_add_one_of_torusCutoff_ne_zero_or x b.1 b.2 hb).1.trans hrad)
  have hf' : ∀ y, torusCutoff W (3 * W) x y ≠ 0 → ‖f y‖ ≤ H' :=
    fun y hχ ↦ hf y ((torusDist_le_of_torusCutoff_ne_zero hχ).trans (by linarith))
  have key := norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus U S hW
    (show W < 3 * W by omega) (sq_nonneg R) (pow_le_pow_left₀ hR0.le hRn 2) hx u J f _ hB hH hH'
    hu heq' hJ' hf'
  have ha0 : √(∑ y ∈ univ.filter (fun y ↦ torusCutoff W (3 * W) x y ≠ 0),
      ‖euclideanField u y‖ ^ 2) ≤
      √(∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ R), ‖euclideanField u y‖ ^ 2) :=
    Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (fun y hy ↦ mem_filter.2 ⟨mem_univ _,
      (torusDist_le_of_torusCutoff_ne_zero (mem_filter.1 hy).2).trans (by linarith)⟩)
      fun _ _ _ ↦ sq_nonneg _)
  have hg0 : √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
        torusDist x b.1 ≤ R ∧ torusDist x (b.1 + Pi.single b.2 1) ≤ R),
      ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2) ≤
      √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ torusDist x b.1 ≤ R),
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2) :=
    Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2.1⟩) fun _ _ _ ↦ sq_nonneg _)
  have hv0 : √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
        torusDist x b.1 ≤ R ∧ torusDist x (b.1 + Pi.single b.2 1) ≤ R),
      ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2) ≤
      √(Fintype.card ι) *
        √(∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ R), ‖euclideanField u y‖ ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
          torusDist x b.1 ≤ R ∧ torusDist x (b.1 + Pi.single b.2 1) ≤ R),
        ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2 ≤
        ∑ b : (ι → ZMod n) × ι, (if torusDist x (b.1 + Pi.single b.2 1) ≤ R then
          ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2 else 0) := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun b hb ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2.2⟩) fun _ _ _ ↦ sq_nonneg _
    have h2 : ∑ b : (ι → ZMod n) × ι, (if torusDist x (b.1 + Pi.single b.2 1) ≤ R then
          ‖euclideanField u (b.1 + Pi.single b.2 1)‖ ^ 2 else 0) =
        Fintype.card ι * ∑ y ∈ univ.filter (fun y ↦ torusDist x y ≤ R),
          ‖euclideanField u y‖ ^ 2 := by
      rw [Fintype.sum_prod_type, sum_comm, sum_filter]
      have h3 : ∀ μ : ι, ∑ y : ι → ZMod n, (if torusDist x (y + Pi.single μ 1) ≤ R then
          ‖euclideanField u (y + Pi.single μ 1)‖ ^ 2 else 0) =
          ∑ y : ι → ZMod n, if torusDist x y ≤ R then ‖euclideanField u y‖ ^ 2 else 0 :=
        fun μ ↦ Equiv.sum_comp (Equiv.addRight (Pi.single μ 1))
          (fun y ↦ if torusDist x y ≤ R then ‖euclideanField u y‖ ^ 2 else 0)
      rw [sum_congr rfl fun μ _ ↦ h3 μ, sum_const, card_univ, nsmul_eq_mul]
    exact h1.trans h2.le
  exact le_ball_bound_of_le_annulus_bound hW hR hRW hH (Real.sqrt_nonneg _) ha0
    (Real.sqrt_nonneg _) hg0 (Real.sqrt_nonneg _) hv0 key

/-- **A curved instance of `norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball`**, with
every premise discharged: on `(ℤ/n)^ι`, `n ≥ 2`, `ν₁ ≠ ν₂`, the shear field `U(y, ν₂) = V(y_{ν₁})`,
`U(y, μ) = 1` for `μ ≠ ν₂`, with `V(t) = 1` at `t = x₀_{ν₁}` and `V(t) = -1` otherwise, is curved:
its square holonomy at `x₀` in the plane `(ν₁, ν₂)` is `-1 ≠ 1` (the second conjunct). For any
Dirichlet set `S ∋ x₀` and any field `w`, the restriction `u` of `w` to `S` solves
`Dᴴ D u = Dᴴ J + f` with the rough source `J = D u` and `f = 0`; the premises hold with
`H = sup ‖D u‖`, `H' = 0`, at every `1 ≤ R ≤ n`.
Exercises: (iii) NON-DEGENERACY: the connection is curved (the holonomy conjunct is compiled in
the same example) and the premises hold jointly at this curved `U` for every `w`, `S ∋ x₀`, `R`.
Nothing is claimed about the right side against elementary bounds: e.g. at `w = δ_{x₀}` the term
`C_d R H` alone exceeds `‖u(x₀)‖`. -/
example [DecidableEq ι] [Nonempty κ] {n : ℕ} [NeZero n] (hn : 2 ≤ n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) (S : Finset (ι → ZMod n)) {x₀ : ι → ZMod n} (hx₀ : x₀ ∈ S) {R : ℝ}
    (hR : 1 ≤ R) (hRn : R ≤ n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι,
      U l = if l.dir = ν₂ then (if l.site ν₁ = x₀ ν₁ then 1 else -1) else 1)
    (w u : (ι → ZMod n) × κ → ℂ) (hu : u = fun z ↦ if z.1 ∈ S then w z else 0) :
    ‖euclideanField u x₀‖ ≤
      (√((16 * Fintype.card ι) ^ Fintype.card ι) + √(10 ^ Fintype.card ι) +
          16 * Fintype.card ι * √(Fintype.card ι) * √(4 * (3 * Fintype.card ι + 2) *
            (Fintype.card ι).factorial * (960 * Fintype.card ι) ^ Fintype.card ι)) *
          √(∑ y ∈ univ.filter (fun y ↦ torusDist x₀ y ≤ R), ‖euclideanField u y‖ ^ 2) /
          √(R ^ Fintype.card ι) +
        16 * Fintype.card ι * √(Fintype.card ι * ((Fintype.card ι).factorial *
            (960 * Fintype.card ι) ^ Fintype.card ι)) * R *
          √(∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦ torusDist x₀ b.1 ≤ R),
            ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) b‖ ^ 2) /
          √(R ^ Fintype.card ι) +
        (2 * (3 * Fintype.card ι + 1) * 30 ^ Fintype.card ι + 16 * Fintype.card ι ^ 2) * R *
          ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u)‖ +
        R ^ 2 * 0 ∧
      squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x₀ ν₁ ν₂ ≠ 1 := by
  have hm : (-1 : unitary (𝔼 →L[ℂ] 𝔼)) ≠ 1 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty κ›
    have hv := congrArg (fun g : unitary (𝔼 →L[ℂ] 𝔼) ↦
      ((g : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single i 1)) i) h
    simp [Unitary.coe_neg] at hv
    norm_num at hv
  have hcurv : squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x₀ ν₁ ν₂ ≠ 1 := by
    have : Fact (1 < n) := ⟨hn⟩
    have h1 : ¬(x₀ + Pi.single ν₁ (1 : ZMod n) : ι → ZMod n) ν₁ = x₀ ν₁ := by
      rw [Pi.add_apply, Pi.single_eq_same]
      simp
    have hsq : squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x₀ ν₁ ν₂ = -1 := by
      simp only [squareHolonomy, hU, hν, h1, ↓reduceIte, mul_one, one_mul, inv_one]
    rw [hsq]
    exact hm
  refine ⟨norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball U S hR hRn hx₀ u
    (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ u) 0 (norm_nonneg _) le_rfl
    (fun z hz ↦ by rw [hu]; simp [hz]) (fun y _ _ ↦ by rw [← mulVec_mulVec, Pi.zero_apply,
      add_zero]) (fun b _ ↦ norm_le_pi_norm _ b) (fun y _ ↦ by simp), hcurv⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.hasDerivAt_exp_neg_smul_mulVec_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hasDerivAt_exp_neg_smul_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sq_covariantDiffMatrix_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_sq_covariantDiffMatrix_mulVec_le

/-- info:
'LatticeGauge.Multiscale.hasDerivAt_sum_exp_mul_norm_sq_exp_neg_smul_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hasDerivAt_sum_exp_mul_norm_sq_exp_neg_smul_mulVec

/-- info:
'LatticeGauge.Multiscale.exp_neg_smul_dirichlet_mulVec_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exp_neg_smul_dirichlet_mulVec_apply_eq_zero

/-- info:
'LatticeGauge.Multiscale.hasDerivAt_sum_exp_mul_norm_sq_dirichlet_covariantHeat_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hasDerivAt_sum_exp_mul_norm_sq_dirichlet_covariantHeat_add_le

/-- info:
'LatticeGauge.Multiscale.integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_le

/-- info:
'LatticeGauge.Multiscale.sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_pow_mul_sum_exp_mul_norm_sq_covariantHeat_single_le

/-- info:
'LatticeGauge.Multiscale.integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.integral_sqrt_pow_mul_sum_exp_mul_norm_sq_covariantDiff_heat_single_le

/-- info:
'LatticeGauge.Multiscale.sum_exp_neg_mul_torusDist_le_four_div_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_exp_neg_mul_torusDist_le_four_div_pow

/-- info:
'LatticeGauge.Multiscale.sum_le_mul_sum_inv_add_inv_mul_sum_mul_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_le_mul_sum_inv_add_inv_mul_sum_mul_sq

/-- info:
'LatticeGauge.Multiscale.continuous_euclideanField_mulVec_exp_neg_smul_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.continuous_euclideanField_mulVec_exp_neg_smul_mulVec

/-- info:
'LatticeGauge.Multiscale.intervalIntegrable_inv_sqrt_add_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.intervalIntegrable_inv_sqrt_add_one

/-- info:
'LatticeGauge.Multiscale.integral_inv_sqrt_add_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.integral_inv_sqrt_add_one

/-- info:
'LatticeGauge.Multiscale.intervalIntegral_le_of_le_mul_inv_sqrt_add_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.intervalIntegral_le_of_le_mul_inv_sqrt_add_mul

/-- info:
'LatticeGauge.Multiscale.sum_le_mul_inv_sqrt_add_inv_mul_sqrt_pow_mul_sum_exp_mul_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_le_mul_inv_sqrt_add_inv_mul_sqrt_pow_mul_sum_exp_mul_sq

/-- info:
'LatticeGauge.Multiscale.integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le

/-- info:
'LatticeGauge.Multiscale.integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.integral_sum_norm_covariantDiff_exp_neg_dirichlet_single_le_mul

/-- info:
'LatticeGauge.Multiscale.pow_mul_sum_filter_le_factorial_mul_sum_exp_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pow_mul_sum_filter_le_factorial_mul_sum_exp_mul

/-- info:
'LatticeGauge.Multiscale.pow_mul_sum_filter_norm_sq_covariantHeat_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pow_mul_sum_filter_norm_sq_covariantHeat_single_le

/-- info:
'LatticeGauge.Multiscale.sqrt_le_mul_add_inv_mul_of_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_le_mul_add_inv_mul_of_le_mul

/-- info:
'LatticeGauge.Multiscale.sq_le_four_mul_mul_of_forall_le_mul_add_div'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sq_le_four_mul_mul_of_forall_le_mul_add_div

/-- info:
'LatticeGauge.Multiscale.pow_mul_sq_integral_sqrt_le_of_pow_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pow_mul_sq_integral_sqrt_le_of_pow_mul_le

/-- info:
'LatticeGauge.Multiscale.pow_mul_sq_integral_sqrt_sum_filter_norm_sq_covariantDiff_heat_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pow_mul_sq_integral_sqrt_sum_filter_norm_sq_covariantDiff_heat_single_le

/-- info:
'LatticeGauge.Multiscale.sqrt_pow_mul_sum_norm_sq_covariantHeat_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_pow_mul_sum_norm_sq_covariantHeat_single_le

/-- info:
'LatticeGauge.Multiscale.sum_norm_covariantHeat_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_covariantHeat_single_le

/-- info:
'LatticeGauge.Multiscale.star_dotProduct_eq_add_integral_exp_neg_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.star_dotProduct_eq_add_integral_exp_neg_smul

/-- info:
'LatticeGauge.Multiscale.isHermitian_dirichlet_conjTranspose_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isHermitian_dirichlet_conjTranspose_mul_self

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_mulVec_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_mulVec_mul

/-- info:
'LatticeGauge.Multiscale.star_dotProduct_dirichlet_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.star_dotProduct_dirichlet_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.star_dotProduct_covariantDiffMatrix_mulVec_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.star_dotProduct_covariantDiffMatrix_mulVec_mul_eq

/-- info:
'LatticeGauge.Multiscale.norm_sum_ofReal_mul_inner_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_sum_ofReal_mul_inner_le

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_covariantDiffMatrix_mulVec_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_covariantDiffMatrix_mulVec_mul_le

/-- info:
'LatticeGauge.Multiscale.sub_le_torusDist_of_torusCutoff_add_single_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sub_le_torusDist_of_torusCutoff_add_single_ne

/-- info:
'LatticeGauge.Multiscale.sum_ite_le_norm_sq_add_single_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_ite_le_norm_sq_add_single_eq

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le

/-- info:
'LatticeGauge.Multiscale.intervalIntegral_le_mul_add_add_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.intervalIntegral_le_mul_add_add_mul

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_covariantHeat_torusCutoff_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_covariantHeat_torusCutoff_mul_le

/-- info:
'LatticeGauge.Multiscale.norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_local

/-- info:
'LatticeGauge.Multiscale.torusDist_le_add_one_of_torusCutoff_ne_zero_or'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDist_le_add_one_of_torusCutoff_ne_zero_or

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le_annulus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_dirichlet_mulVec_torusCutoff_mul_le_annulus

/-- info:
'LatticeGauge.Multiscale.norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le_annulus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_integral_star_dotProduct_covariantHeat_torusCutoff_mul_le_annulus

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_annulus

/-- info:
'LatticeGauge.Multiscale.le_ball_bound_of_le_annulus_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_ball_bound_of_le_annulus_bound

/-- info:
'LatticeGauge.Multiscale.le_ball_bound_of_le_of_pow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_ball_bound_of_le_of_pow_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_dirichlet_covariantLaplacian_eq_ball
