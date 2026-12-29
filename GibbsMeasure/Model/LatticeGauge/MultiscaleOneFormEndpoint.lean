/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormConjugation

/-!
# The exponential Hilbert endpoint estimates of the flat Green operator of the `1`-forms

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, let
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a` be the operator of the `1`-forms on
`BondOn univ κ` and `G = T⁻¹` its canonical inverse. From the lower bound (19.4)
`γ ‖S⁻¹ u‖² ≤ ⟨u, T u⟩`, the block bound (25.7) `𝒩_ν(S P S) ≤ p₀` of the projection term and the
form error of the conjugation (25.14), `G` and its first differences decay exponentially between
weighted Hilbert norms (rs17 (25.17)), with the printed constants.

* `Matrix.norm_star_dotProduct_inv_submatrix_le_of_scaled`,
  `Matrix.norm_star_dotProduct_mulVec_inv_submatrix_le_of_scaled`,
  `Matrix.norm_star_dotProduct_inv_submatrix_conjTranspose_le_of_scaled`,
  `Matrix.norm_star_dotProduct_mulVec_inv_submatrix_conjTranspose_le_of_scaled`: the four estimates
  for the restriction of a matrix along an injection, from the weighted Combes–Thomas lemmas of
  `CombesThomasWeighted` with `Γ = γ σ⁻²`, the conjugation cost `s = 1/4` and the derivative
  `b⁻¹ N`.
* `componentwise_mulVec`, `diagonal_mul_componentwise_mul_diagonal'`, `componentwise_sub`: matrices
  acting componentwise on the rows `(component, row)` of a `1`-form.
* `sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_four`: the commutator of the covariant difference
  with a weight moving by at most `ε / ℓ ≤ 1` across the bonds costs `4 d ε² ‖S⁻¹ v‖²`, at every
  gauge field.
* `sum_norm_torusDiff_component_sq_le`: `‖∇ u‖² ≤ b² ⟨u, T u⟩`, `b² = 1 + p₀/γ` (rs17 (25.15)).
* `sum_norm_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le`: the error term of rs17 (25.16),
  `‖(e^φ ∇ e^{-φ} - ∇) u‖² ≤ 4 d t² ‖S⁻¹ u‖²` (rs17 prints `d e² t²`).
* `re_sub_le_re_exp_conj_flatOneForm`, `sum_norm_smul_componentwise_torusDiff_mulVec_sq_le`,
  `sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le`: the three hypotheses of the
  abstract estimates for the flat operator.
* `norm_star_dotProduct_inv_multiscaleOneFormOperator_le`,
  `norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_le`,
  `norm_star_dotProduct_inv_multiscaleOneFormOperator_componentwise_le`,
  `norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_componentwise_le`: the
  reduction of the four estimates of rs17 (25.17) at one geometry to (19.4) and (25.7).
* `exists_norm_inv_multiscaleOneFormOperator_endpoint_le` (`MultiscaleColourFree`, after the
  Kronecker pairs): **rs17 (25.17)**, uniformly in the volume, the depth, the domains and the
  colour type, (19.4) and (25.7) discharged by the carrier.

**Source strength.** The constants are the printed ones (`2/γ`, `2 b_t/√γ`, `2 b_t²`,
`b_t = b + √d e t/√γ`); the proofs give `4/3` in place of `2` and `2 √d t` in place of `√d e t`.
The supports are read at the base sites: sources in `F`, outputs where `t · dist(·, F) ≥ D₀`; with
`D₀ = t D(E, F)` this is the printed `e^{-t₀ D(E, F)}`. The inequality (25.16) itself (the triangle
inequality of (25.15) and its error term) is not stated separately: (25.17) uses its two ingredients
through `Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted`.

## References

* rs17 `solution-r7.md`, §25.5, (25.15)–(25.17).
-/

@[expose] public section

open Finset Matrix RCLike
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Abstract

/-- `√(2 (1 + η²)) (1 - 1/4)⁻¹ ≤ 2 (1 + η)` for `η ≥ 0`. -/
theorem sqrt_two_mul_one_add_sq_le {η : ℝ} (hη : 0 ≤ η) :
    √(2 * (1 + η ^ 2)) * (1 - 1 / 4)⁻¹ ≤ 2 * (1 + η) := by
  have h : √(2 * (1 + η ^ 2)) ≤ 3 / 2 * (1 + η) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have e : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  rw [e]
  linarith

theorem _root_.Matrix.sqrt_sum_norm_sq_div_scaled_eq {m m' : Type*} [Fintype m'] {γ : ℝ}
    (hγ : 0 < γ) {σ : m → ℝ} (hσ : ∀ x, 0 < σ x) {e : m' → m} (v : m' → ℂ) :
    √(∑ i, ‖v i‖ ^ 2 / (γ / σ (e i) ^ 2)) = √(∑ i, σ (e i) ^ 2 * ‖v i‖ ^ 2) / √γ := by
  have h : ∑ i, ‖v i‖ ^ 2 / (γ / σ (e i) ^ 2) = (∑ i, σ (e i) ^ 2 * ‖v i‖ ^ 2) / γ := by
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    have := hσ (e i)
    field_simp
  rw [h, Real.sqrt_div (sum_nonneg fun i _ ↦ by positivity)]

theorem _root_.Matrix.submatrix_eq_smul_inv_smul_submatrix {m m' ρ : Type*} (N : Matrix ρ m ℂ)
    {b : ℝ} (hb : b ≠ 0) (e : m' → m) : N.submatrix id e = b • (b⁻¹ • N).submatrix id e := by
  ext r i
  simp only [Matrix.smul_apply, submatrix_apply, id, smul_smul, mul_inv_cancel₀ hb, one_smul]

/-- **Weighted Hilbert decay of a restricted inverse in scaled norms** (rs17 (25.17), first
estimate, abstract form): if `T ≥ γ σ⁻²` and conjugating `T` by `e^a` costs at most
`¼ ∑ γ σ⁻² ‖w‖²`, then for the restriction `T_e` along an injection `e`, `a ∘ e = 0` on the support
of `f` and `a ∘ e ≥ D₀` on that of `g`, `|⟨g, T_e⁻¹ f⟩| ≤ (2/γ) e^{-D₀} ‖σ g‖ ‖σ f‖`. -/
theorem _root_.Matrix.norm_star_dotProduct_inv_submatrix_le_of_scaled
    {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {e : m' → m}
    (he : Function.Injective e) {T : Matrix m m ℂ} {γ : ℝ} (hγ : 0 < γ) {σ : m → ℝ}
    (hσ : ∀ x, 0 < σ x) (hA : ∀ w, ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤ re (star w ⬝ᵥ (T *ᵥ w)))
    {a : m → ℝ}
    (hconj : ∀ w, re (star w ⬝ᵥ (T *ᵥ w)) - 1 / 4 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤
      re (star w ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : ℂ)) * T *
        diagonal (fun x ↦ (Real.exp (-a x) : ℂ))) *ᵥ w)))
    {D₀ : ℝ} {f g : m' → ℂ} (hf : ∀ i, f i ≠ 0 → a (e i) = 0) (hg : ∀ i, g i ≠ 0 → D₀ ≤ a (e i)) :
    ‖star g ⬝ᵥ ((T.submatrix e e)⁻¹ *ᵥ f)‖ ≤ 2 / γ * Real.exp (-D₀) *
      (√(∑ i, σ (e i) ^ 2 * ‖g i‖ ^ 2) * √(∑ i, σ (e i) ^ 2 * ‖f i‖ ^ 2)) := by
  have hΓB : ∀ i, 0 < γ / σ (e i) ^ 2 := fun i ↦ div_pos hγ (pow_pos (hσ _) 2)
  have hAB := sum_mul_norm_sq_le_re_submatrix he hA
  have hS := sqrt_sum_norm_sq_div_scaled_eq hγ hσ (e := e)
  have e43 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  have h := norm_star_dotProduct_inv_mulVec_le_of_weighted hΓB hAB (s := 1 / 4) (by norm_num)
    (re_submatrix_exp_conj he hconj) hf hg
  refine h.trans ?_
  rw [hS, hS, div_mul_div_comm, Real.mul_self_sqrt hγ.le, e43]
  set Sg := √(∑ i, σ (e i) ^ 2 * ‖g i‖ ^ 2)
  set Sf := √(∑ i, σ (e i) ^ 2 * ‖f i‖ ^ 2)
  have hX : 0 ≤ Real.exp (-D₀) * (Sg * Sf) / γ := by positivity
  calc 4 / 3 * Real.exp (-D₀) * (Sg * Sf / γ) = 4 / 3 * (Real.exp (-D₀) * (Sg * Sf) / γ) := by
        ring
    _ ≤ 2 * (Real.exp (-D₀) * (Sg * Sf) / γ) := by gcongr; norm_num
    _ = 2 / γ * Real.exp (-D₀) * (Sg * Sf) := by ring

/-- **Weighted Hilbert decay of the derivative of a restricted inverse in scaled norms** (rs17
(25.17), second estimate, abstract form): in addition let `‖b⁻¹ N w‖² ≤ ⟨w, T w⟩` and let the
commutator of `b⁻¹ N` with the weights `e^{a'}`, `e^{-a}` cost at most `η² ∑ γ σ⁻² ‖w‖²`; with
`b (1 + η) ≤ b_t`, `a' ≥ D₀` on the support of `J`:
`|⟨J, N T_e⁻¹ f⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖J‖ ‖σ f‖`. -/
theorem _root_.Matrix.norm_star_dotProduct_mulVec_inv_submatrix_le_of_scaled
    {m m' ρ : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype ρ]
    [DecidableEq ρ] {e : m' → m}
    (he : Function.Injective e) {T : Matrix m m ℂ} {γ : ℝ} (hγ : 0 < γ) {σ : m → ℝ}
    (hσ : ∀ x, 0 < σ x) (hA : ∀ w, ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤ re (star w ⬝ᵥ (T *ᵥ w)))
    {a : m → ℝ}
    (hconj : ∀ w, re (star w ⬝ᵥ (T *ᵥ w)) - 1 / 4 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤
      re (star w ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : ℂ)) * T *
        diagonal (fun x ↦ (Real.exp (-a x) : ℂ))) *ᵥ w)))
    {N : Matrix ρ m ℂ} {b : ℝ} (hb : 0 < b)
    (hN : ∀ w, ∑ r, ‖((b⁻¹ • N) *ᵥ w) r‖ ^ 2 ≤ re (star w ⬝ᵥ (T *ᵥ w))) {η : ℝ} (hη : 0 ≤ η)
    {a' : ρ → ℝ}
    (hcomm : ∀ w, ∑ r, ‖((diagonal (fun r ↦ (Real.exp (a' r) : ℂ)) * (b⁻¹ • N) *
      diagonal (fun x ↦ (Real.exp (-a x) : ℂ)) - b⁻¹ • N) *ᵥ w) r‖ ^ 2 ≤
        η ^ 2 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2)
    {bt : ℝ} (hbt : b * (1 + η) ≤ bt)
    {D₀ : ℝ} {f : m' → ℂ} {J : ρ → ℂ} (hf : ∀ i, f i ≠ 0 → a (e i) = 0)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ a' r) :
    ‖star J ⬝ᵥ (N.submatrix id e *ᵥ ((T.submatrix e e)⁻¹ *ᵥ f))‖ ≤
      2 * bt / √γ * Real.exp (-D₀) * (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, σ (e i) ^ 2 * ‖f i‖ ^ 2)) := by
  have hΓB : ∀ i, 0 < γ / σ (e i) ^ 2 := fun i ↦ div_pos hγ (pow_pos (hσ _) 2)
  have hAB := sum_mul_norm_sq_le_re_submatrix he hA
  have hS := sqrt_sum_norm_sq_div_scaled_eq hγ hσ (e := e)
  have e43 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  have hNB := sum_norm_submatrix_mulVec_sq_le he hN
  have hG := submatrix_eq_smul_inv_smul_submatrix N hb.ne' e
  have hK := sqrt_two_mul_one_add_sq_le hη
  rw [e43] at hK
  have h := norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted hΓB hAB hNB (s := 1 / 4)
    (η := η) (by norm_num) (by norm_num) (re_submatrix_exp_conj he hconj)
    (sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he hcomm) hf hJ
  rw [hG, smul_mulVec, dotProduct_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left h hb.le).trans ?_
  rw [hS, e43]
  set SJ := √(∑ r, ‖J r‖ ^ 2)
  set Sf := √(∑ i, σ (e i) ^ 2 * ‖f i‖ ^ 2)
  have hX : 0 ≤ Real.exp (-D₀) * (SJ * Sf) / √γ := by positivity
  calc b * (√(2 * (1 + η ^ 2)) * (4 / 3) * Real.exp (-D₀) * (SJ * (Sf / √γ)))
      = b * (√(2 * (1 + η ^ 2)) * (4 / 3)) * (Real.exp (-D₀) * (SJ * Sf) / √γ) := by ring
    _ ≤ b * (2 * (1 + η)) * (Real.exp (-D₀) * (SJ * Sf) / √γ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hb.le) hX
    _ ≤ 2 * bt * (Real.exp (-D₀) * (SJ * Sf) / √γ) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ = 2 * bt / √γ * Real.exp (-D₀) * (SJ * Sf) := by ring

/-- **Weighted Hilbert decay of a restricted inverse applied to `Nᴴ`** (rs17 (25.17), third
estimate, abstract form, by adjunction for Hermitian `T_e`): with `a ∘ e = 0` on the support of
`g` and `a' ≥ D₀` on that of `J`, `|⟨g, T_e⁻¹ Nᴴ J⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖σ g‖ ‖J‖`. -/
theorem _root_.Matrix.norm_star_dotProduct_inv_submatrix_conjTranspose_le_of_scaled
    {m m' ρ : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype ρ]
    [DecidableEq ρ] {e : m' → m}
    (he : Function.Injective e) {T : Matrix m m ℂ} {γ : ℝ} (hγ : 0 < γ) {σ : m → ℝ}
    (hσ : ∀ x, 0 < σ x) (hA : ∀ w, ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤ re (star w ⬝ᵥ (T *ᵥ w)))
    {a : m → ℝ}
    (hconj : ∀ w, re (star w ⬝ᵥ (T *ᵥ w)) - 1 / 4 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤
      re (star w ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : ℂ)) * T *
        diagonal (fun x ↦ (Real.exp (-a x) : ℂ))) *ᵥ w)))
    {N : Matrix ρ m ℂ} {b : ℝ} (hb : 0 < b)
    (hN : ∀ w, ∑ r, ‖((b⁻¹ • N) *ᵥ w) r‖ ^ 2 ≤ re (star w ⬝ᵥ (T *ᵥ w))) {η : ℝ} (hη : 0 ≤ η)
    {a' : ρ → ℝ}
    (hcomm : ∀ w, ∑ r, ‖((diagonal (fun r ↦ (Real.exp (a' r) : ℂ)) * (b⁻¹ • N) *
      diagonal (fun x ↦ (Real.exp (-a x) : ℂ)) - b⁻¹ • N) *ᵥ w) r‖ ^ 2 ≤
        η ^ 2 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2)
    {bt : ℝ} (hbt : b * (1 + η) ≤ bt)
    (hH : (T.submatrix e e).IsHermitian) {D₀ : ℝ} {g : m' → ℂ} {J : ρ → ℂ}
    (hg : ∀ i, g i ≠ 0 → a (e i) = 0) (hJ : ∀ r, J r ≠ 0 → D₀ ≤ a' r) :
    ‖star g ⬝ᵥ ((T.submatrix e e)⁻¹ *ᵥ ((N.submatrix id e)ᴴ *ᵥ J))‖ ≤
      2 * bt / √γ * Real.exp (-D₀) * (√(∑ i, σ (e i) ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  have hΓB : ∀ i, 0 < γ / σ (e i) ^ 2 := fun i ↦ div_pos hγ (pow_pos (hσ _) 2)
  have hAB := sum_mul_norm_sq_le_re_submatrix he hA
  have hS := sqrt_sum_norm_sq_div_scaled_eq hγ hσ (e := e)
  have e43 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  have hNB := sum_norm_submatrix_mulVec_sq_le he hN
  have hG := submatrix_eq_smul_inv_smul_submatrix N hb.ne' e
  have hK := sqrt_two_mul_one_add_sq_le hη
  rw [e43] at hK
  have h := norm_star_dotProduct_inv_mulVec_conjTranspose_mulVec_le_of_weighted hH hΓB hAB hNB
    (s := 1 / 4) (η := η) (by norm_num) (by norm_num) (re_submatrix_exp_conj he hconj)
    (sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he hcomm) hg hJ
  rw [hG, conjTranspose_smul, star_trivial b, smul_mulVec, mulVec_smul, dotProduct_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left h hb.le).trans ?_
  rw [hS, e43]
  set SJ := √(∑ r, ‖J r‖ ^ 2)
  set Sg := √(∑ i, σ (e i) ^ 2 * ‖g i‖ ^ 2)
  have hX : 0 ≤ Real.exp (-D₀) * (Sg * SJ) / √γ := by positivity
  calc b * (√(2 * (1 + η ^ 2)) * (4 / 3) * Real.exp (-D₀) * (Sg / √γ * SJ))
      = b * (√(2 * (1 + η ^ 2)) * (4 / 3)) * (Real.exp (-D₀) * (Sg * SJ) / √γ) := by ring
    _ ≤ b * (2 * (1 + η)) * (Real.exp (-D₀) * (Sg * SJ) / √γ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hb.le) hX
    _ ≤ 2 * bt * (Real.exp (-D₀) * (Sg * SJ) / √γ) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ = 2 * bt / √γ * Real.exp (-D₀) * (Sg * SJ) := by ring

/-- **Weighted Hilbert decay of `N T_e⁻¹ Nᴴ`** (rs17 (25.17), fourth estimate, abstract form):
with the opposite commutator also at most `η² ∑ γ σ⁻² ‖w‖²`, `a' = 0` on the support of `J₂` and
`a' ≥ D₀` on that of `J₁`, `|⟨J₁, N T_e⁻¹ Nᴴ J₂⟩| ≤ 2 b_t² e^{-D₀} ‖J₁‖ ‖J₂‖`. -/
theorem _root_.Matrix.norm_star_dotProduct_mulVec_inv_submatrix_conjTranspose_le_of_scaled
    {m m' ρ : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype ρ]
    [DecidableEq ρ] {e : m' → m}
    (he : Function.Injective e) {T : Matrix m m ℂ} {γ : ℝ} (hγ : 0 < γ) {σ : m → ℝ}
    (hσ : ∀ x, 0 < σ x) (hA : ∀ w, ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤ re (star w ⬝ᵥ (T *ᵥ w)))
    {a : m → ℝ}
    (hconj : ∀ w, re (star w ⬝ᵥ (T *ᵥ w)) - 1 / 4 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2 ≤
      re (star w ⬝ᵥ ((diagonal (fun x ↦ (Real.exp (a x) : ℂ)) * T *
        diagonal (fun x ↦ (Real.exp (-a x) : ℂ))) *ᵥ w)))
    {N : Matrix ρ m ℂ} {b : ℝ} (hb : 0 < b)
    (hN : ∀ w, ∑ r, ‖((b⁻¹ • N) *ᵥ w) r‖ ^ 2 ≤ re (star w ⬝ᵥ (T *ᵥ w))) {η : ℝ} (hη : 0 ≤ η)
    {a' : ρ → ℝ}
    (hcomm : ∀ w, ∑ r, ‖((diagonal (fun r ↦ (Real.exp (a' r) : ℂ)) * (b⁻¹ • N) *
      diagonal (fun x ↦ (Real.exp (-a x) : ℂ)) - b⁻¹ • N) *ᵥ w) r‖ ^ 2 ≤
        η ^ 2 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2)
    {bt : ℝ} (hbt : b * (1 + η) ≤ bt)
    {c : m → ℝ} {c' : ρ → ℝ} (hc : ∀ x, c x = -a x) (hc' : ∀ r, c' r = -a' r)
    (hcomm' : ∀ w, ∑ r, ‖((diagonal (fun r ↦ (Real.exp (c' r) : ℂ)) * (b⁻¹ • N) *
      diagonal (fun x ↦ (Real.exp (-c x) : ℂ)) - b⁻¹ • N) *ᵥ w) r‖ ^ 2 ≤
        η ^ 2 * ∑ x, γ / σ x ^ 2 * ‖w x‖ ^ 2)
    {D₀ : ℝ} {J₁ J₂ : ρ → ℂ} (hJ₂ : ∀ r, J₂ r ≠ 0 → a' r = 0) (hJ₁ : ∀ r, J₁ r ≠ 0 → D₀ ≤ a' r) :
    ‖star J₁ ⬝ᵥ (N.submatrix id e *ᵥ ((T.submatrix e e)⁻¹ *ᵥ ((N.submatrix id e)ᴴ *ᵥ J₂)))‖ ≤
      2 * bt ^ 2 * Real.exp (-D₀) * (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  have hΓB : ∀ i, 0 < γ / σ (e i) ^ 2 := fun i ↦ div_pos hγ (pow_pos (hσ _) 2)
  have hAB := sum_mul_norm_sq_le_re_submatrix he hA
  have hS := sqrt_sum_norm_sq_div_scaled_eq hγ hσ (e := e)
  have e43 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  have hNB := sum_norm_submatrix_mulVec_sq_le he hN
  have hG := submatrix_eq_smul_inv_smul_submatrix N hb.ne' e
  have hK := sqrt_two_mul_one_add_sq_le hη
  rw [e43] at hK
  have hcommB' := sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he hcomm'
  simp only [hc, hc', neg_neg] at hcommB'
  have h := norm_star_dotProduct_mulVec_inv_mulVec_conjTranspose_mulVec_le_of_weighted hΓB hAB
    hNB (s := 1 / 4) (by norm_num) (by norm_num) hη (re_submatrix_exp_conj he hconj)
    (sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he hcomm) hcommB' hJ₂ hJ₁
  rw [hG, conjTranspose_smul, star_trivial b, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul,
    dotProduct_smul, dotProduct_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hb.le) hb.le).trans ?_
  rw [e43]
  set S₁ := √(∑ r, ‖J₁ r‖ ^ 2)
  set S₂ := √(∑ r, ‖J₂ r‖ ^ 2)
  have hX : 0 ≤ Real.exp (-D₀) * (S₁ * S₂) := by positivity
  have hbη2 : (b * (1 + η)) ^ 2 ≤ bt ^ 2 := pow_le_pow_left₀ (by positivity) hbt 2
  calc b * (b * ((1 + η) ^ 2 * (4 / 3) * Real.exp (-D₀) * (S₁ * S₂)))
      = (b * (1 + η)) ^ 2 * (4 / 3) * (Real.exp (-D₀) * (S₁ * S₂)) := by ring
    _ ≤ bt ^ 2 * 2 * (Real.exp (-D₀) * (S₁ * S₂)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hbη2 (by norm_num) (by norm_num) (sq_nonneg _)) hX
    _ = 2 * bt ^ 2 * Real.exp (-D₀) * (S₁ * S₂) := by ring

end Abstract

section Componentwise

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [NeZero n] [DecidableEq κ] [DecidableEq X] in
/-- **A componentwise matrix on the rows** `(component, row)`: the row `(ν, r)` reads the
component `ν` of a `1`-form and applies the row `r` of `M`. -/
theorem componentwise_mulVec {ρ : Type*} (M : Matrix ρ (X × κ) ℂ) (w : (X × ι) × κ → ℂ) :
    (of fun (r : ι × ρ) (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then M r.2 (b.1.1, b.2) else 0) *ᵥ
      w = fun r ↦ (M *ᵥ fun y ↦ w ((y.1, r.1), y.2)) r.2 := by
  funext r
  simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [sum_ite_eq]
  simp

omit [NeZero n] in
/-- **Diagonal rescalings of a componentwise matrix** are componentwise. -/
theorem diagonal_mul_componentwise_mul_diagonal' {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (M : Matrix ρ (X × κ) ℂ) (f : ρ → ℂ) (g : X → ℂ) :
    diagonal (fun r : ι × ρ ↦ f r.2) *
        (of fun (r : ι × ρ) (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then M r.2 (b.1.1, b.2) else 0) *
        diagonal (fun b : (X × ι) × κ ↦ g b.1.1) =
      of fun (r : ι × ρ) (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then
        (diagonal f * M * diagonal (fun y : X × κ ↦ g y.1)) r.2 (b.1.1, b.2) else 0 := by
  ext r b
  simp only [diagonal_mul, mul_diagonal, of_apply]
  split_ifs <;> simp

omit [Fintype ι] [NeZero n] [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X] in
/-- The difference of two componentwise matrices is componentwise. -/
theorem componentwise_sub {ρ : Type*} (M M' : Matrix ρ (X × κ) ℂ) :
    ((of fun (r : ι × ρ) (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then M r.2 (b.1.1, b.2) else 0) -
      of fun (r : ι × ρ) (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then M' r.2 (b.1.1, b.2) else 0) =
      of fun (r : ι × ρ) (b : (X × ι) × κ) ↦ if r.1 = b.1.2 then (M - M') r.2 (b.1.1, b.2)
        else 0 := by
  ext r b
  simp only [Matrix.sub_apply, of_apply]
  split_ifs <;> simp

end Componentwise

section Endpoint

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- `|e^q - 1| ≤ 2 ε / ℓ` for `|q| ≤ ε / ℓ ≤ 1`. -/
theorem abs_exp_sub_one_le_two_mul_div {q ε ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hε1 : ε ≤ 1) (hq : |q| ≤ ε / ℓ) :
    |Real.exp q - 1| ≤ 2 * (ε / ℓ) := by
  have h1 : |q| ≤ 1 := hq.trans ((div_le_one (by linarith)).2 (hε1.trans hℓ))
  exact (Real.abs_exp_sub_one_le h1).trans (by linarith)

/-- **The commutator of the covariant difference with a slowly varying weight, sharp form**: if
the weight moves by at most `ε / ℓ(z + e_μ) ≤ 1` across every bond `(z, μ)`, then
`∑_b ‖((e^w D e^{-w} - D) v) b‖² ≤ 4 d ε² ∑_x ‖v x‖² / ℓ(x)²`, the weight of a bond read at its
initial site, at every gauge field. -/
theorem sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_four (hL : 1 ≤ L)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {w : (ι → ZMod n) → ℝ} {ε : ℝ} (hε1 : ε ≤ 1)
    (hbond : ∀ z μ, |w z - w (z + Pi.single μ 1)| ≤ ε / layerScale L k Ω (z + Pi.single μ 1))
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) *
        torusDiffMatrix U * diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ)) -
          torusDiffMatrix U) *ᵥ v) b‖ ^ 2 ≤
      4 * Fintype.card ι * ε ^ 2 *
        ∑ x : (ι → ZMod n) × κ, ‖v x‖ ^ 2 / layerScale L k Ω x.1 ^ 2 := by
  have hentry : ∀ x μ i, ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Real.exp (w b.1.1) : ℂ)) * torusDiffMatrix U *
        diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ)) -
          torusDiffMatrix U) *ᵥ v) ((x, μ), i) =
      ((Real.exp (w x - w (x + Pi.single μ 1)) - 1 : ℝ) : ℂ) *
        ((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField v (x + Pi.single μ 1))) i := fun x μ i ↦ by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal,
      covariantDiffMatrix_mulVec, covariantDiffMatrix_mulVec,
      euclideanField_diagonal_mulVec (fun y ↦ Real.exp (-w y)),
      euclideanField_diagonal_mulVec (fun y ↦ Real.exp (-w y))]
    simp only [ite_true, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have e1 : (Real.exp (w x) : ℂ) * Real.exp (-w (x + Pi.single μ 1)) =
        ((Real.exp (w x - w (x + Pi.single μ 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg]
    have e2 : (Real.exp (w x) : ℂ) * Real.exp (-w x) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one]
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination (((U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (euclideanField v (x + Pi.single μ 1))) i) * e1 - ((euclideanField v x) i) * e2
  have hℓ : ∀ x, 1 ≤ layerScale L k Ω x := fun x ↦ one_le_layerScale hL x
  -- the bond `(x, μ)` costs `4 ε² ‖v(x + e_μ)‖² / ℓ(x + e_μ)²`
  have hbondsum : ∀ x μ, ∑ i, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Real.exp (w b.1.1) : ℂ)) * torusDiffMatrix U *
        diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ)) -
          torusDiffMatrix U) *ᵥ v) ((x, μ), i)‖ ^ 2 ≤
      4 * ε ^ 2 * (‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 /
        layerScale L k Ω (x + Pi.single μ 1) ^ 2) := fun x μ ↦ by
    simp only [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    rw [← mul_sum, ← EuclideanSpace.norm_sq_eq, Unitary.norm_map]
    have h := abs_exp_sub_one_le_two_mul_div (hℓ (x + Pi.single μ 1)) hε1 (hbond x μ)
    have h0 : 0 ≤ |Real.exp (w x - w (x + Pi.single μ 1)) - 1| := abs_nonneg _
    have h2 := pow_le_pow_left₀ h0 h 2
    have hl := hℓ (x + Pi.single μ 1)
    calc |Real.exp (w x - w (x + Pi.single μ 1)) - 1| ^ 2 *
          ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2
        ≤ (2 * (ε / layerScale L k Ω (x + Pi.single μ 1))) ^ 2 *
          ‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by
          field_simp
          ring
  calc ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) *
        torusDiffMatrix U * diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ)) -
          torusDiffMatrix U) *ᵥ v) b‖ ^ 2
      = ∑ μ, ∑ x, ∑ i, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (w b.1.1) : ℂ)) * torusDiffMatrix U *
            diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ)) -
              torusDiffMatrix U) *ᵥ v) ((x, μ), i)‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    _ ≤ ∑ μ : ι, ∑ x, 4 * ε ^ 2 * (‖euclideanField v (x + Pi.single μ 1)‖ ^ 2 /
          layerScale L k Ω (x + Pi.single μ 1) ^ 2) :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hbondsum x μ
    _ = ∑ μ : ι, ∑ x, 4 * ε ^ 2 * (‖euclideanField v x‖ ^ 2 / layerScale L k Ω x ^ 2) :=
        sum_congr rfl fun μ _ ↦ Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _
          fun _ ↦ rfl
    _ = _ := by
        have e2 : ∑ p : (ι → ZMod n) × κ, ‖v p‖ ^ 2 / layerScale L k Ω p.1 ^ 2 =
            ∑ x, ‖euclideanField v x‖ ^ 2 / layerScale L k Ω x ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq, sum_div]
          rfl
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [e2]
        ring

/-- The flat curl. -/
local notation "𝒞" => covariantCurlMatrix (Pi.single · 1)
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat differences. -/
local notation "𝒟" => torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat differences read on the gauge functions of the torus. -/
local notation "𝒳" => Matrix.submatrix (torusDiffMatrix
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) id
    (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
      (ι → ZMod n) × κ)

/-- **The full componentwise gradient of a `1`-form is bounded by the energy** (rs17 (25.15)):
from `T = Δ₁ - P + M` (rs17 (25.10)), `M ≥ 0` and `⟨u, P u⟩ ≤ 𝒩_ν(S P S) ‖S⁻¹ u‖²` (25.7), with the
lower bound (19.4) `γ ‖S⁻¹ u‖² ≤ ⟨u, T u⟩`: `‖∇ u‖² ≤ b² ⟨u, T u⟩`, `b² = 1 + p₀/γ`. -/
theorem sum_norm_torusDiff_component_sq_le (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {a : ℝ} (ha : 0 ≤ a) (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) {γ : ℝ}
    (hT : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)))
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 ≤ ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 * (1 - R) *
        𝒳ᴴ * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      p₀)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ μ, ∑ r, ‖(𝒟 *ᵥ fun y : (ι → ZMod n) × κ ↦ w ((y.1, μ), y.2)) r‖ ^ 2 ≤
      (1 + p₀ / γ) * re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)) := by
  have hL : 0 < L := hgeom.one_le
  set N := ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 with hNdef
  have hN : 0 ≤ N := sum_nonneg fun b _ ↦ by positivity
  set Sd := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))
  set W := diagonal (fun b : LevelBond univ L k Ω × κ ↦
    ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))
  set Q := levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
  set Δ₁ := ((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒟 * 𝒟ᴴ
  set P := 𝒳 * (1 - R) * 𝒳ᴴ
  set T := ((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ + Qᴴ * W * Q
  have hdec : T = Δ₁ - P + Qᴴ * W * Q := by
    simp only [T, Δ₁, P]
    have h1 : 𝒳 * R * 𝒳ᴴ = 𝒳 * 𝒳ᴴ - 𝒳 * (1 - R) * 𝒳ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    rw [h1, submatrix_val_univ_mul_conjTranspose]
    abel
  -- the gradient is the form of `Δ₁`
  have hgrad : ∑ μ, ∑ r, ‖(𝒟 *ᵥ fun y : (ι → ZMod n) × κ ↦ w ((y.1, μ), y.2)) r‖ ^ 2 =
      re (star w ⬝ᵥ (Δ₁ *ᵥ w)) := by
    simp only [Δ₁]
    rw [half_curl_add_diff_one, star_dotProduct_componentwise_mulVec, map_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
      re_star_dotProduct_self]
  -- the line mass is nonnegative
  have hM : 0 ≤ re (star w ⬝ᵥ ((Qᴴ * W * Q) *ᵥ w)) :=
    ((posSemidef_diagonal_iff.2 fun r ↦ Complex.zero_le_real.2
      (by unfold levelBondWeight; exact div_nonneg ha (by positivity))).conjTranspose_mul_mul_same
        Q).re_dotProduct_nonneg w
  -- the projection term is at most `p₀ ‖S⁻¹ w‖²`
  have hp₀ : 0 ≤ p₀ := (NNReal.coe_nonneg _).trans hP
  have hPN : re (star w ⬝ᵥ (P *ᵥ w)) ≤ p₀ * N := by
    set x : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ w b / (layerScale L k Ω b.1.1 : ℂ) with hx
    have hℓ (b : ((ι → ZMod n) × ι) × κ) : (layerScale L k Ω b.1.1 : ℂ) ≠ 0 := by
      exact_mod_cast (layerScale_pos hL b.1.1).ne'
    have hw : w = fun b ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ) * x b := funext fun b ↦ by
      rw [hx, mul_div_cancel₀ _ (hℓ b)]
    have hxN : ∑ b, ‖x b‖ ^ 2 = N := sum_congr rfl fun b _ ↦ by
      rw [hx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (layerScale_pos hL _),
        div_pow]
    have hop : ‖Sd * P * Sd‖ ≤ p₀ := by
      refine (l2_opNorm_le_blockSchurNorm (Y := ι → ZMod n)
        (w := expWeight ν (layerDist 𝕋 (L : ℝ) k Ω)) (fun y y' ↦ one_le_expWeight hν
        (layerDist_nonneg (Nat.cast_nonneg L) y y'))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) (Sd * P * Sd)).trans
        (le_of_eq_of_le ?_ hP)
      simp only [Sd, P, Matrix.mul_assoc]
    calc re (star w ⬝ᵥ (P *ᵥ w)) ≤ ‖star w ⬝ᵥ (P *ᵥ w)‖ := re_le_norm _
      _ = ‖star x ⬝ᵥ ((Sd * P * Sd) *ᵥ x)‖ := by
          rw [hw]
          exact congrArg norm
            (star_dotProduct_mulVec_ofReal_mul P (fun b ↦ layerScale L k Ω b.1.1) x)
      _ ≤ ‖Sd * P * Sd‖ * ∑ b, ‖x b‖ ^ 2 := norm_star_dotProduct_mulVec_le_l2_opNorm _ _
      _ ≤ p₀ * N := by
          rw [hxN]
          exact mul_le_mul_of_nonneg_right hop hN
  have hlow := hT w
  have hTform : re (star w ⬝ᵥ (T *ᵥ w)) = re (star w ⬝ᵥ (Δ₁ *ᵥ w)) -
      re (star w ⬝ᵥ (P *ᵥ w)) + re (star w ⬝ᵥ ((Qᴴ * W * Q) *ᵥ w)) := by
    rw [hdec, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, map_add, map_sub]
  rw [hgrad]
  have hγN : p₀ * N ≤ p₀ / γ * re (star w ⬝ᵥ (T *ᵥ w)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    nlinarith
  nlinarith

/-- **The commutator of the componentwise difference of the `1`-forms with a weight** (the error
term of rs17 (25.16)): for a weight `φ` that is `t`-Lipschitz in the layer distance, `0 ≤ t ≤ 1`,
read at the base sites, `‖(e^φ ∇ e^{-φ} - ∇) u‖² ≤ 4 d t² ‖S⁻¹ u‖²` (rs17: `d e² t²`). -/
theorem sum_norm_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ r, ‖((diagonal (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ (Real.exp (φ r.2.1.1) : ℂ)) *
        (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then 𝒟 r.2 (b.1.1, b.2) else 0) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ)) -
        of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then 𝒟 r.2 (b.1.1, b.2) else 0) *ᵥ w) r‖ ^ 2 ≤
      4 * Fintype.card ι * t ^ 2 * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  obtain ⟨hbond, -⟩ := weight_bounds_of_lipschitz hgeom ht hφ
  rw [diagonal_mul_componentwise_mul_diagonal' 𝒟 (fun ρ : ((ι → ZMod n) × ι) × κ ↦
      (Real.exp (φ ρ.1.1) : ℂ)) (fun x ↦ (Real.exp (-φ x) : ℂ)), componentwise_sub,
    componentwise_mulVec, Fintype.sum_prod_type]
  refine (sum_le_sum fun ν _ ↦ sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_four hgeom.one_le 1
    ht1 (fun z μ ↦ (hbond z μ).2) (fun y ↦ w ((y.1, ν), y.2))).trans (le_of_eq ?_)
  rw [← mul_sum, ← Fintype.sum_prod_type']
  congr 1
  exact Fintype.sum_equiv ⟨fun p ↦ ((p.2.1, p.1), p.2.2), fun b ↦ (b.1.2, (b.1.1, b.2)),
    fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl

omit [NeZero n] in
/-- The weight `t · dist(·, E)` is `t`-Lipschitz in the layer distance. -/
theorem abs_mul_infLayerDist_sub_mul_infLayerDist_le {t : ℝ} (ht : 0 ≤ t)
    {E : Finset (ι → ZMod n)} (hE : E.Nonempty) (x y : ι → ZMod n) :
    |t * infLayerDist L k Ω E hE x - t * infLayerDist L k Ω E hE y| ≤
      t * layerDist 𝕋 (L : ℝ) k Ω x y := by
  rw [← mul_sub, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (abs_infLayerDist_sub_infLayerDist_le hE x y) ht

/-- `b (1 + 2 √d t / (b √γ)) ≤ b + √d e t / √γ` (rs17 (25.15), the constant `b_t`). -/
theorem mul_one_add_le_add_sqrt_mul_exp_one {d b t γ : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hγ : 0 < γ) : b * (1 + 2 * √d * t / (b * √γ)) ≤ b + √d * Real.exp 1 * t / √γ := by
  have hsγ0 : 0 < √γ := Real.sqrt_pos.2 hγ
  have h1 : b * (2 * √d * t / (b * √γ)) = 2 * √d * t / √γ := by
    field_simp
  have h2 : 2 * √d * t / √γ ≤ √d * Real.exp 1 * t / √γ := by
    refine div_le_div_of_nonneg_right ?_ hsγ0.le
    have he := Real.exp_one_gt_d9
    have : 0 ≤ √d * t := mul_nonneg (Real.sqrt_nonneg _) ht
    nlinarith
  rw [mul_add, mul_one, h1]
  linarith

/-- **The conjugation of the flat `1`-form operator costs at most a quarter of the lower bound**
(the hypothesis of the weighted Combes–Thomas lemmas, from
`abs_re_dotProduct_exp_conj_flatOneForm_sub_le`). -/
theorem re_sub_le_re_exp_conj_flatOneForm [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) {γ : ℝ}
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 < ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 * (1 - R) *
        𝒳ᴴ * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      p₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htν : t ≤ ν / 2)
    (ht2 : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p₀ + a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))))
    (ht3 : t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))))
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)) -
        1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
      re (star w ⬝ᵥ ((diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ x.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *
        diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ x.1.1) : ℂ))) *ᵥ w)) := by
  have h := abs_re_dotProduct_exp_conj_flatOneForm_sub_le o hgeom hϱ hsep ha R hγ hν hP ht
    ht1 htν ht2 ht3 hφ w
  have e : 1 / 4 * ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 =
      γ / 4 * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [e]
  linarith [(abs_le.1 h).1]

/-- **The normalised gradient is bounded by the energy**: `‖b⁻¹ ∇ u‖² ≤ ⟨u, T u⟩`,
`b = √(1 + p₀/γ)` (`sum_norm_torusDiff_component_sq_le`, rs17 (25.15)). -/
theorem sum_norm_smul_componentwise_torusDiff_mulVec_sq_le (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 ≤ a)
    (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) {γ : ℝ}
    (hT : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)))
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 ≤ ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 * (1 - R) *
        𝒳ᴴ * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      p₀)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ r, ‖(((√(1 + p₀ / γ))⁻¹ •
        (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then 𝒟 r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)) *ᵥ w) r‖ ^ 2 ≤
      re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)) := by
  have h := sum_norm_torusDiff_component_sq_le o hgeom ha R hT hγ hν hP w
  have hp₀ : 0 ≤ p₀ := (NNReal.coe_nonneg _).trans hP
  have hpγ : 0 < 1 + p₀ / γ := by have := div_nonneg hp₀ hγ.le; linarith
  have hb := Real.sqrt_pos.2 hpγ
  have hb2 : √(1 + p₀ / γ) ^ 2 = 1 + p₀ / γ := Real.sq_sqrt hpγ.le
  rw [smul_mulVec, componentwise_mulVec]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), mul_pow,
    ← mul_sum]
  rw [Fintype.sum_prod_type]
  calc (√(1 + p₀ / γ))⁻¹ ^ 2 *
        ∑ μ, ∑ r, ‖(𝒟 *ᵥ fun y : (ι → ZMod n) × κ ↦ w ((y.1, μ), y.2)) r‖ ^ 2
      ≤ (√(1 + p₀ / γ))⁻¹ ^ 2 * ((1 + p₀ / γ) *
          re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
        rw [inv_pow, hb2, ← mul_assoc, inv_mul_cancel₀ hpγ.ne', one_mul]

/-- **The commutator of the normalised gradient with the weights**: for a `t`-Lipschitz weight,
`‖(e^φ b⁻¹ ∇ e^{-φ} - b⁻¹ ∇) u‖² ≤ η² ∑ γ ℓ⁻² ‖u‖²`, `η = 2 √d t / (b √γ)`. -/
theorem sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ r, ‖((diagonal (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ (Real.exp (φ r.2.1.1) : ℂ)) *
        (b⁻¹ • (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then 𝒟 r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)) *
        diagonal (fun x : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ x.1.1) : ℂ)) -
        b⁻¹ • (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then 𝒟 r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)) *ᵥ w) r‖ ^ 2 ≤
      (2 * √(Fintype.card ι) * t / (b * √γ)) ^ 2 *
        ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have h := sum_norm_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le hgeom ht ht1 hφ w
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_mulVec]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), mul_pow,
    ← mul_sum]
  have e : (2 * √(Fintype.card ι) * t / (b * √γ)) ^ 2 *
      ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 = b⁻¹ ^ 2 *
        (4 * Fintype.card ι * t ^ 2 * ∑ x, ‖w x‖ ^ 2 / layerScale L k Ω x.1.1 ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hγ.le, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have := layerScale_pos (k := k) (Ω := Ω) hL x.1.1
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The operator of the `1`-forms of the torus at `U = 1` is its matrix before compression,
restricted to `BondOn univ κ`. -/
theorem multiscaleOneFormOperator_univ_one_eq (o : List ι)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a =
      (((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * multiscaleLandauProjection univ L k Ω 1 Q' a * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix Subtype.val Subtype.val :=
  rfl

/-- The componentwise difference of the `1`-forms of the torus read on `BondOn univ κ`. -/
local notation "𝒢" => (of fun (r : ι × (((ι → ZMod n) × ι) × κ))
  (i : BondOn (univ : Finset (ι → ZMod n)) κ) ↦
    ite (Prod.fst r = Prod.snd (Prod.fst (Subtype.val i)))
      (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (Prod.snd r)
        (Prod.fst (Prod.fst (Subtype.val i)), Prod.snd (Subtype.val i))) 0 : Matrix _ _ ℂ)

/-- The componentwise difference read on `BondOn univ κ` is the restriction of the one on all
bonds. -/
theorem componentwise_submatrix_val :
    𝒢 = (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
      if r.1 = b.1.2 then 𝒟 r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
  rfl

/-- **Reduction of rs17 (25.17), first estimate, to (19.4) and (25.7)**: at one geometry, with the
lower bound `hT` (19.4) and the block bound `hP` (25.7) of the projection term for the Landau
projection of `Q'` at the coupling `a`, `4 d L ≤ ϱ` and `t` below the four bounds of (25.13), for
`f` supported (at the base sites) in `F` and `t · dist(·, F) ≥ D₀` on the support of `g`,
`|⟨g, G f⟩| ≤ (2/γ) e^{-D₀} ‖S g‖ ‖S f‖`, `G = T⁻¹`. -/
theorem norm_star_dotProduct_inv_multiscaleOneFormOperator_le [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {γ : ℝ}
    (hT : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) +
          𝒳 * multiscaleLandauProjection univ L k Ω 1 Q' a * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)))
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 < ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 *
        (1 - multiscaleLandauProjection univ L k Ω 1 Q' a) * 𝒳ᴴ *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htν : t ≤ ν / 2)
    (ht2 : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p₀ + a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))))
    (ht3 : t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))))
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {f g : BondOn univ κ → ℂ} (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1)
        a)⁻¹ *ᵥ f)‖ ≤
      2 / γ * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
        √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hbij : Function.Injective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  rw [multiscaleOneFormOperator_univ_one_eq]
  exact Matrix.norm_star_dotProduct_inv_submatrix_le_of_scaled hbij hγ
    (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hT w))
    (re_sub_le_re_exp_conj_flatOneForm o hgeom hϱ hsep ha _ hγ hν hP ht ht1 htν ht2 ht3
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF))
    (fun i hi ↦ by rw [infLayerDist_eq_zero hF (hf i hi), mul_zero]) hg

/-- **Reduction of rs17 (25.17), second estimate, to (19.4) and (25.7)**: under the hypotheses
of `norm_star_dotProduct_inv_multiscaleOneFormOperator_le`, for `t · dist(·, F) ≥ D₀` on the support
(at the base sites) of `J`, `|⟨J, ∇ G f⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖J‖ ‖S f‖`, `∇` the componentwise
first difference (`𝒢`), `b_t = √(1 + p₀/γ) + √d e t/√γ` (25.15). -/
theorem norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_le [Nonempty ι]
    (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {γ : ℝ}
    (hT : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) +
          𝒳 * multiscaleLandauProjection univ L k Ω 1 Q' a * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)))
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 < ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 *
        (1 - multiscaleLandauProjection univ L k Ω 1 Q' a) * 𝒳ᴴ *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htν : t ≤ ν / 2)
    (ht2 : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p₀ + a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))))
    (ht3 : t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))))
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {f : BondOn univ κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1.1 ∈ F)
    (hJ : ∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) :
    ‖star J ⬝ᵥ (𝒢 *ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q'
        (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f))‖ ≤
      2 * (√(1 + p₀ / γ) + √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hbij : Function.Injective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  have hp₀ : 0 ≤ p₀ := (NNReal.coe_nonneg _).trans hP
  have hb : 0 < √(1 + p₀ / γ) := Real.sqrt_pos.2 (by have := div_nonneg hp₀ hγ.le; linarith)
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t / (√(1 + p₀ / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  rw [multiscaleOneFormOperator_univ_one_eq, componentwise_submatrix_val (ι := ι) (n := n) (κ := κ)]
  exact Matrix.norm_star_dotProduct_mulVec_inv_submatrix_le_of_scaled hbij hγ
    (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hT w))
    (re_sub_le_re_exp_conj_flatOneForm o hgeom hϱ hsep ha _ hγ hν hP ht ht1 htν ht2 ht3
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF))
    hb (sum_norm_smul_componentwise_torusDiff_mulVec_sq_le o hgeom ha _ hT hγ hν.le hP) hη
    (sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le hgeom ht ht1
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ)
    (fun i hi ↦ by rw [infLayerDist_eq_zero hF (hf i hi), mul_zero]) hJ

/-- **Reduction of rs17 (25.17), third estimate, to (19.4) and (25.7)**: under the hypotheses
of `norm_star_dotProduct_inv_multiscaleOneFormOperator_le`, for `J` supported (at the base sites)
in `F` and `t · dist(·, F) ≥ D₀` on the support of `g`,
`|⟨g, G ∇* J⟩| ≤ (2 b_t/√γ) e^{-D₀} ‖S g‖ ‖J‖` (the weight centred at the outputs). -/
theorem norm_star_dotProduct_inv_multiscaleOneFormOperator_componentwise_le [Nonempty ι]
    (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {γ : ℝ}
    (hT : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) +
          𝒳 * multiscaleLandauProjection univ L k Ω 1 Q' a * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)))
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 < ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 *
        (1 - multiscaleLandauProjection univ L k Ω 1 Q' a) * 𝒳ᴴ *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htν : t ≤ ν / 2)
    (ht2 : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p₀ + a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))))
    (ht3 : t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))))
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {g : BondOn univ κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hJ : ∀ r, J r ≠ 0 → r.2.1.1 ∈ F)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q'
        (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ (𝒢ᴴ *ᵥ J))‖ ≤
      2 * (√(1 + p₀ / γ) + √(Fintype.card ι) * Real.exp 1 * t / √γ) / √γ * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simp only [star_zero, zero_dotProduct, norm_zero]
    have hp₀ : 0 ≤ p₀ := (NNReal.coe_nonneg _).trans hP
    have : 0 ≤ √(1 + p₀ / γ) + √(Fintype.card ι) * Real.exp 1 * t / √γ :=
      add_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.exp_pos _).le) ht) (Real.sqrt_nonneg _))
    positivity
  obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg0 (funext hc)
  set E := (univ.filter fun i ↦ g i ≠ 0).image
    fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ i.1.1.1 with hEdef
  have hE : E.Nonempty := ⟨i₀.1.1.1, mem_image.2 ⟨i₀, mem_filter.2 ⟨mem_univ _, hi₀⟩, rfl⟩⟩
  have hgE : ∀ z, g z ≠ 0 → t * infLayerDist L k Ω E hE z.1.1.1 = 0 := fun z hz ↦ by
    rw [infLayerDist_eq_zero hE (mem_image.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩), mul_zero]
  have hJE : ∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω E hE r.2.1.1 := fun r hr ↦ by
    obtain ⟨z, hz, hzr⟩ := exists_mem_eq_inf' hE fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z r.2.1.1
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    have hEr : infLayerDist L k Ω E hE r.2.1.1 = layerDist 𝕋 (L : ℝ) k Ω i.1.1.1 r.2.1.1 := hzr
    calc D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1 := hg i (mem_filter.1 hi).2
      _ ≤ t * infLayerDist L k Ω E hE r.2.1.1 := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        rw [hEr]
        exact (inf'_le (fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z i.1.1.1) (hJ r hr)).trans_eq
          (layerDist_comm (Nat.cast_nonneg L) _ _)
  have hH := (posSemidef_multiscaleOneFormOperator univ 1 Q' (levelLineSumMatrix univ o L k Ω 1)
    ha).isHermitian
  have hL : 0 < L := hgeom.one_le
  have hbij : Function.Injective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  have hp₀ : 0 ≤ p₀ := (NNReal.coe_nonneg _).trans hP
  have hb : 0 < √(1 + p₀ / γ) := Real.sqrt_pos.2 (by have := div_nonneg hp₀ hγ.le; linarith)
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t / (√(1 + p₀ / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  rw [multiscaleOneFormOperator_univ_one_eq, componentwise_submatrix_val (ι := ι) (n := n) (κ := κ)]
  rw [multiscaleOneFormOperator_univ_one_eq] at hH
  exact Matrix.norm_star_dotProduct_inv_submatrix_conjTranspose_le_of_scaled hbij
    hγ (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hT w))
    (re_sub_le_re_exp_conj_flatOneForm o hgeom hϱ hsep ha _ hγ hν hP ht ht1 htν ht2 ht3
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hE))
    hb (sum_norm_smul_componentwise_torusDiff_mulVec_sq_le o hgeom ha _ hT hγ hν.le hP) hη
    (sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le hgeom ht ht1
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hE) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ) hH hgE hJE

/-- **Reduction of rs17 (25.17), fourth estimate, to (19.4) and (25.7)**: under the hypotheses
of `norm_star_dotProduct_inv_multiscaleOneFormOperator_le`, for `J₂` supported (at the base sites)
in `F` and `t · dist(·, F) ≥ D₀` on the support of `J₁`,
`|⟨J₁, ∇ G ∇* J₂⟩| ≤ 2 b_t² e^{-D₀} ‖J₁‖ ‖J₂‖`. -/
theorem norm_star_dotProduct_componentwise_inv_multiscaleOneFormOperator_componentwise_le
    [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {γ : ℝ}
    (hT : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) +
          𝒳 * multiscaleLandauProjection univ L k Ω 1 Q' a * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)))
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 < ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 *
        (1 - multiscaleLandauProjection univ L k Ω 1 Q' a) * 𝒳ᴴ *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htν : t ≤ ν / 2)
    (ht2 : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p₀ + a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))))
    (ht3 : t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))))
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {D₀ : ℝ}
    {J₁ J₂ : ι × (((ι → ZMod n) × ι) × κ) → ℂ} (hJ₂ : ∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ F)
    (hJ₁ : ∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF r.2.1.1) :
    ‖star J₁ ⬝ᵥ (𝒢 *ᵥ ((multiscaleOneFormOperator univ L k Ω 1 Q'
        (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ (𝒢ᴴ *ᵥ J₂)))‖ ≤
      2 * (√(1 + p₀ / γ) + √(Fintype.card ι) * Real.exp 1 * t / √γ) ^ 2 * Real.exp (-D₀) *
        (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2)) := by
  have hL : 0 < L := hgeom.one_le
  have hbij : Function.Injective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  have hp₀ : 0 ≤ p₀ := (NNReal.coe_nonneg _).trans hP
  have hb : 0 < √(1 + p₀ / γ) := Real.sqrt_pos.2 (by have := div_nonneg hp₀ hγ.le; linarith)
  have hη : 0 ≤ 2 * √(Fintype.card ι) * t / (√(1 + p₀ / γ) * √γ) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ht)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  rw [multiscaleOneFormOperator_univ_one_eq, componentwise_submatrix_val (ι := ι) (n := n) (κ := κ)]
  have hc' := sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le (κ := κ) hgeom ht ht1
    (φ := fun x ↦ -(t * infLayerDist L k Ω F hF x)) (fun x y ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF x y) hγ hb
  exact Matrix.norm_star_dotProduct_mulVec_inv_submatrix_conjTranspose_le_of_scaled
    hbij hγ (σ := fun x : ((ι → ZMod n) × ι) × κ ↦ layerScale L k Ω x.1.1)
    (fun x ↦ layerScale_pos hL _)
    (fun w ↦ le_of_eq_of_le (by rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring) (hT w))
    (re_sub_le_re_exp_conj_flatOneForm o hgeom hϱ hsep ha _ hγ hν hP ht ht1 htν ht2 ht3
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF))
    hb (sum_norm_smul_componentwise_torusDiff_mulVec_sq_le o hgeom ha _ hT hγ hν.le hP) hη
    (sum_norm_smul_componentwise_torusDiff_exp_conj_sub_mulVec_sq_le hgeom ht ht1
      (abs_mul_infLayerDist_sub_mul_infLayerDist_le ht hF) hγ hb)
    (mul_one_add_le_add_sqrt_mul_exp_one hb ht hγ) (fun _ ↦ rfl) (fun _ ↦ rfl) hc'
    (fun r hr ↦ by rw [infLayerDist_eq_zero hF (hJ₂ r hr), mul_zero]) hJ₁

end Endpoint

end LatticeGauge.Multiscale
