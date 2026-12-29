/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneForm
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurl
public import GibbsMeasure.Model.LatticeGauge.MultiscaleWeight
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockCombesThomas

/-!
# The conjugation cost of the covariant Laplacian in block norms

Group the fields `X × κ → ℂ` into the blocks of their sites (a block = the colours at one site).
For the `ℓ²` operator norm (scope `Matrix.Norms.L2Operator`), the transported shift
`S_ν = transportShift e U ν` has blocks of norm at most `1`, only from `x` to `x + e ν`
(`blockNorm_transportShift_le`, `blockNorm_transportShift_eq_zero`), and `S_νᴴ S_ν` is
block-diagonal. Writing the covariant Laplacian as `Dᴴ D = ∑_ν (S_ν - 1)ᴴ (S_ν - 1)`
(`conjTranspose_covariantDiffMatrix_mul_self`), the weighted block row sums of `Dᴴ D` at `x` are at
most `2 d β` if the weight changes by `cosh (φ x - φ (x ± e ν)) - 1 ≤ β` across the `2 d` incident
edges (`sum_cosh_sub_one_mul_blockNorm_laplacian_le`); loops of small tori cost nothing and
repeated directions are counted with their multiplicity.

On the torus with a multiscale geometry this gives **rs17 (25.12)**
(`abs_re_dotProduct_exp_conj_torusLaplacian_sub_le`): for a weight `φ` that is `t`-Lipschitz in the
layer distance, `0 ≤ t ≤ 1`,
`|Re ⟨u, (e^φ Dᴴ D e^{-φ} - Dᴴ D) u⟩| ≤ c_d t² ∑ ‖u‖² / ℓ²`, `c_d = 2 d e`, for every gauge field
(the blocks are unitary transports), by the block form of the second-order cost
(`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_blockNorm`): no bound depends on
the number of sites of a cell or on the number of colours. The componentwise Laplacian `Δ₁` of a
one-form `A : ι → X × κ → ℂ` (`Dᴴ D` on each component, `φ` at the base site) is
`abs_re_dotProduct_exp_conj_torusLaplacian_oneForm_sub_le`.

**The Hodge Laplacian of the `1`-forms in the bond index.** On the bond coordinates
`(X × ι) × κ` of the curl `C` (`covariantCurlMatrix`) and the differences `D`
(`covariantDiffMatrix`), the adjoints are `(Cᴴ F)_ν = ∑_μ ∇_μᴴ (F_{μν} - F_{νμ})` and
`Dᴴ A = ∑_μ ∇_μᴴ A_μ`, so the Weitzenböck formula `oneFormWeitzenbock` reads
`((½ Cᴴ C + D Dᴴ) A)_ν = Dᴴ D A_ν + (𝒦 A)_ν` (`half_curl_add_diff_mulVec_apply`), for every gauge
field. At `U = 1` the curvature term vanishes (`curvatureTerm_one`) and
`Δ₁ = ½ Cᴴ C + D Dᴴ` **is the componentwise scalar Laplacian as a matrix on the bond index**
(`half_curl_add_diff_one`, rs17 (25.10)),
`Δ₁((x, μ), i; (y, ν), j) = [μ = ν] (Dᴴ D)((x, i), (y, j))`.
Diagonal rescalings at the sites keep a matrix componentwise
(`diagonal_mul_componentwise_mul_diagonal`) and its form is the sum of the forms of the components
(`star_dotProduct_componentwise_mulVec`), so (25.12) holds for `Δ₁` in the bond index
(`abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le`): the `Δ₁` term of rs17 (25.14).

## References

* rs17 `solution-r7.md`, §25.4, (25.10), (25.12).
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] {κ : Type*}
  [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The blocks of the transported shift -/

section Shift

/-- **The transported shift is a contraction**: `‖S_ν‖ ≤ 1` (it is unitary: a translation of the
torus followed by the unitary transports). -/
theorem l2_opNorm_transportShift_le (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ν : ι) : ‖transportShift e U ν‖ ≤ 1 := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le zero_le_one fun v ↦ ?_
  rw [one_pow, one_mul, ← re_star_dotProduct_self, ← re_star_dotProduct_self,
    re_star_dotProduct_self_eq_sum_norm_euclideanField_sq,
    re_star_dotProduct_self_eq_sum_norm_euclideanField_sq]
  simp only [euclideanField_transportShift_mulVec, Unitary.norm_map]
  exact le_of_eq (Equiv.sum_comp (Equiv.addRight (e ν)) fun x ↦ ‖euclideanField v x‖ ^ 2)

/-- **The blocks of the transported shift** have norm at most `1`. -/
theorem blockNorm_transportShift_le (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ν : ι) (x y : X) :
    blockNorm (fun r : X × κ ↦ r.1) (fun r : X × κ ↦ r.1) (transportShift e U ν) x y ≤ 1 :=
  (l2_blockNorm_le_l2_opNorm _ _ _ x y).trans (l2_opNorm_transportShift_le e U ν)

/-- **The transported shift reads only the next site**: its block `(x, y)` vanishes unless
`y = x + e ν`. -/
theorem blockNorm_transportShift_eq_zero (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (ν : ι) {x y : X} (h : y ≠ x + e ν) :
    blockNorm (fun r : X × κ ↦ r.1) (fun r : X × κ ↦ r.1) (transportShift e U ν) x y = 0 :=
  l2_blockNorm_eq_zero_of_apply_eq_zero fun r s hr hs ↦ by
    simp only [transportShift, of_apply]
    exact ite_eq_right fun h' ↦ h (by rw [← hs, h', hr])

/-- **`S_νᴴ S_ν` is block-diagonal.** -/
theorem blockNorm_conjTranspose_transportShift_mul_self_eq_zero (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (ν : ι) {x y : X} (h : y ≠ x) :
    blockNorm (fun r : X × κ ↦ r.1) (fun r : X × κ ↦ r.1)
      ((transportShift e U ν)ᴴ * transportShift e U ν) x y = 0 :=
  l2_blockNorm_eq_zero_of_apply_eq_zero fun r s hr hs ↦ by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun t _ ↦ ?_
    simp only [conjTranspose_apply, transportShift, of_apply]
    by_cases h1 : r.1 = t.1 + e ν
    · by_cases h2 : s.1 = t.1 + e ν
      · exact absurd (hs.symm.trans (h2.trans (h1.symm.trans hr))) h
      · simp [h2]
    · simp [h1]

omit [AddCommGroup X] in
/-- **The identity is block-diagonal.** -/
theorem blockNorm_one_eq_zero {x y : X} (h : y ≠ x) :
    blockNorm (fun r : X × κ ↦ r.1) (fun r : X × κ ↦ r.1) (1 : Matrix (X × κ) (X × κ) ℂ) x y =
      0 :=
  l2_blockNorm_eq_zero_of_apply_eq_zero fun r s hr hs ↦
    one_apply_ne fun hrs ↦ h (by rw [← hs, ← hrs, hr])

end Shift

/-! ### The weighted block rows of the covariant Laplacian -/

section Laplacian

variable [Fintype ι]

/-- **The weighted block rows of the covariant Laplacian** `Dᴴ D = ∑_ν (S_ν - 1)ᴴ (S_ν - 1)`: if
`cosh (φ x - φ (x ± e ν)) - 1 ≤ β` for every direction `ν`, then
`∑_y (cosh (φ x - φ y) - 1) |Dᴴ D|(x, y) ≤ 2 d β`, with the blocks of the sites. -/
theorem sum_cosh_sub_one_mul_blockNorm_laplacian_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {φ : X → ℝ} {β : ℝ} (x : X)
    (hβ : ∀ ν, Real.cosh (φ x - φ (x + e ν)) - 1 ≤ β ∧ Real.cosh (φ x - φ (x - e ν)) - 1 ≤ β) :
    ∑ y, (Real.cosh (φ x - φ y) - 1) *
        blockNorm (fun r : X × κ ↦ r.1) (fun r : X × κ ↦ r.1)
          ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U)
          x y ≤
      2 * Fintype.card ι * β := by
  set pr := fun r : X × κ ↦ r.1 with hpr
  set c : X → ℝ := fun y ↦ Real.cosh (φ x - φ y) - 1 with hc
  have hc0 (y : X) : 0 ≤ c y := by
    simp only [hc]
    linarith [Real.one_le_cosh (φ x - φ y)]
  have hcx : c x = 0 := by simp [hc]
  have hsub (A B : Matrix (X × κ) (X × κ) ℂ) (y : X) :
      blockNorm pr pr (A - B) x y ≤ blockNorm pr pr A x y + blockNorm pr pr B x y := by
    rw [sub_eq_add_neg]
    exact (l2_blockNorm_add_le _ _ _ _ _ _).trans_eq
      (by rw [blockNorm_neg (fun M : Matrix (X × κ) (X × κ) ℂ ↦ norm_neg M)])
  have hdir (ν : ι) : ∑ y, c y * blockNorm pr pr
      ((covariantStep e U ν)ᴴ * covariantStep e U ν) x y ≤ 2 * β := by
    set S := transportShift e U ν
    have hexp : (covariantStep e U ν)ᴴ * covariantStep e U ν = Sᴴ * S - Sᴴ - S + 1 := by
      simp only [covariantStep, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul,
        mul_one]
      abel
    have hblock (y : X) : c y * blockNorm pr pr ((covariantStep e U ν)ᴴ * covariantStep e U ν)
        x y ≤ c y * blockNorm pr pr Sᴴ x y + c y * blockNorm pr pr S x y := by
      by_cases hy : y = x
      · subst hy
        rw [hcx]
        simp
      rw [hexp, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hc0 y)
      have h1 := l2_blockNorm_add_le pr pr (Sᴴ * S - Sᴴ - S) 1 x y
      have h2 := hsub (Sᴴ * S - Sᴴ) S y
      have h3 := hsub (Sᴴ * S) Sᴴ y
      rw [blockNorm_one_eq_zero hy] at h1
      rw [blockNorm_conjTranspose_transportShift_mul_self_eq_zero e U ν hy] at h3
      linarith
    have hS : ∑ y, c y * blockNorm pr pr S x y ≤ β := by
      rw [sum_eq_single (x + e ν) (fun y _ hy ↦ by
        rw [blockNorm_transportShift_eq_zero e U ν hy, mul_zero]) fun h ↦ absurd (mem_univ _) h]
      exact (mul_le_of_le_one_right (hc0 _) (blockNorm_transportShift_le e U ν _ _)).trans
        (hβ ν).1
    have hSH : ∑ y, c y * blockNorm pr pr Sᴴ x y ≤ β := by
      rw [sum_eq_single (x - e ν) (fun y _ hy ↦ by
        rw [l2_blockNorm_conjTranspose pr pr S y x, blockNorm_transportShift_eq_zero e U ν
          (fun hx ↦ hy (eq_sub_of_add_eq hx.symm)), mul_zero]) fun h ↦ absurd (mem_univ _) h,
        l2_blockNorm_conjTranspose pr pr S (x - e ν) x]
      exact (mul_le_of_le_one_right (hc0 _) (blockNorm_transportShift_le e U ν _ _)).trans
        (hβ ν).2
    calc ∑ y, c y * blockNorm pr pr ((covariantStep e U ν)ᴴ * covariantStep e U ν) x y
        ≤ ∑ y, (c y * blockNorm pr pr Sᴴ x y + c y * blockNorm pr pr S x y) :=
          sum_le_sum fun y _ ↦ hblock y
      _ ≤ 2 * β := by
          rw [sum_add_distrib]
          linarith
  calc ∑ y, c y * blockNorm pr pr
        ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U)
        x y
      ≤ ∑ y, ∑ ν, c y * blockNorm pr pr ((covariantStep e U ν)ᴴ * covariantStep e U ν) x y := by
        refine sum_le_sum fun y _ ↦ ?_
        rw [conjTranspose_covariantDiffMatrix_mul_self, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (l2_blockNorm_sum_le _ _ _ _ _ _) (hc0 y)
    _ = ∑ ν, ∑ y, c y * blockNorm pr pr ((covariantStep e U ν)ᴴ * covariantStep e U ν) x y :=
        sum_comm
    _ ≤ ∑ _ν : ι, 2 * β := sum_le_sum fun ν _ ↦ hdir ν
    _ = 2 * Fintype.card ι * β := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end Laplacian

/-! ### The flat Weitzenböck identity in the bond index -/

section OneFormLaplacian

variable [Fintype ι] [DecidableEq ι]


/-- **The adjoint of the covariant curl**: `(Cᴴ F)_ν = ∑_μ ∇_μᴴ (F_{μν} - F_{νμ})`. -/
theorem conjTranspose_covariantCurlMatrix_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (F : (X × (ι × ι)) × κ → ℂ) (x : X) (ν : ι)
    (i : κ) :
    ((covariantCurlMatrix e U)ᴴ *ᵥ F) ((x, ν), i) =
      ∑ μ, ((covariantStep e U μ)ᴴ *ᵥ fun r ↦ F ((r.1, (μ, ν)), r.2) - F ((r.1, (ν, μ)), r.2))
        (x, i) := by
  simp only [mulVec, dotProduct, conjTranspose_apply, covariantCurlMatrix, of_apply, star_sub,
    sub_mul, sum_sub_distrib, mul_sub]
  have hs (c : Prop) [Decidable c] (z : ℂ) :
      star (if c then z else 0) = if c then star z else 0 := by
    split_ifs <;> simp
  congr 1
  · simp only [Fintype.sum_prod_type, hs, ite_mul, zero_mul]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
  · simp only [Fintype.sum_prod_type, hs, ite_mul, zero_mul, sum_ite_irrel,
      sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm]

omit [DecidableEq ι] in
/-- **The adjoint of the covariant differences**: `Dᴴ A = ∑_μ ∇_μᴴ A_μ`. -/
theorem conjTranspose_covariantDiffMatrix_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (A : (X × ι) × κ → ℂ) (r : X × κ) :
    ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ A) r =
      ∑ μ, ((covariantStep e U μ)ᴴ *ᵥ fun s ↦ A ((s.1, μ), s.2)) r := by
  simp only [mulVec, dotProduct, conjTranspose_apply, Fintype.sum_prod_type,
    covariantDiffMatrix_apply_eq]
  rw [sum_comm]

/-- **The Weitzenböck formula in the bond coordinates**: for every gauge field,
`(½ Cᴴ C + D Dᴴ) A` has the component `ν` equal to `Dᴴ D A_ν + (𝒦 A)_ν`, `A_ν(x, i) = A((x, ν), i)`,
`Dᴴ D = ∑_μ ∇_μᴴ ∇_μ` the covariant Laplacian and `𝒦` the curvature term (`oneFormWeitzenbock`). -/
theorem half_curl_add_diff_mulVec_apply (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (A : (X × ι) × κ → ℂ) (x : X) (ν : ι)
    (i : κ) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) +
        covariantDiffMatrix e (fun _ _ ↦ True) U * (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ) *ᵥ
          A) ((x, ν), i) =
      (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ
          fun r ↦ A ((r.1, ν), r.2)) (x, i) +
        curvatureTerm e U (fun μ r ↦ A ((r.1, μ), r.2)) ν (x, i) := by
  set a : ι → X × κ → ℂ := fun μ r ↦ A ((r.1, μ), r.2) with ha
  have hW := congrFun (oneFormWeitzenbock e U a ν) (x, i)
  have hC (μ : ι) : (fun r : X × κ ↦ (covariantCurlMatrix e U *ᵥ A) ((r.1, (μ, ν)), r.2) -
      (covariantCurlMatrix e U *ᵥ A) ((r.1, (ν, μ)), r.2)) =
      (2 : ℂ) • (covariantStep e U μ *ᵥ a ν - covariantStep e U ν *ᵥ a μ) := by
    funext r
    simp only [covariantCurlMatrix_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha]
    ring
  have hD : (fun s : X × κ ↦ (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ
      ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ A)) ((s.1, ν), s.2)) =
      covariantStep e U ν *ᵥ ∑ μ, (covariantStep e U μ)ᴴ *ᵥ a μ := by
    funext s
    rw [covariantDiffMatrix_mulVec_eq]
    congr 2
    funext r
    rw [conjTranspose_covariantDiffMatrix_mulVec, Finset.sum_apply]
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, conjTranspose_covariantCurlMatrix_mulVec,
    conjTranspose_covariantDiffMatrix_mul_self]
  simp only [hC, mulVec_smul]
  rw [show (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ
      ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ A)) ((x, ν), i) =
      (covariantStep e U ν *ᵥ ∑ μ, (covariantStep e U μ)ᴴ *ᵥ a μ) (x, i) from congrFun hD (x, i)]
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply] at hW
  rw [← hW]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  push_cast
  ring

omit [DecidableEq ι] in
/-- **The curvature term vanishes at the trivial gauge field**: the shifts commute. -/
theorem curvatureTerm_one (e : ι → X) (A : ι → X × κ → ℂ) (ν : ι) :
    curvatureTerm e (1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) A ν = 0 := by
  have h (μ : ι) : (transportShift e (1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) ν *
      (transportShift e 1 μ)ᴴ - (transportShift e 1 μ)ᴴ * transportShift e 1 ν) *ᵥ A μ = 0 := by
    funext r
    have := congrArg (fun w : 𝔼 ↦ w r.2) (euclideanField_commutator_mulVec e 1 μ ν (A μ) r.1)
    simpa [euclideanField, plaquetteDefect] using this
  simp only [curvatureTerm, h, sum_const_zero]

/-- **The flat Weitzenböck identity as a matrix on the bond index** (rs17 (25.10)): at `U = 1`,
`Δ₁ = ½ Cᴴ C + D Dᴴ` acts componentwise as the scalar Laplacian `Dᴴ D`,
`Δ₁((x, μ), i; (y, ν), j) = [μ = ν] (Dᴴ D)((x, i), (y, j))`. -/
theorem half_curl_add_diff_one (e : ι → X) :
    ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e
        (1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ * covariantCurlMatrix e 1) +
      covariantDiffMatrix e (fun _ _ ↦ True) 1 * (covariantDiffMatrix e (fun _ _ ↦ True) 1)ᴴ =
    of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then
      (((covariantDiffMatrix e (fun _ _ ↦ True) (1 : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) 1 : Matrix (X × κ) (X × κ) ℂ)) (b.1.1, b.2)
          (b'.1.1, b'.2) else 0 := by
  refine ext_iff_mulVec.2 fun v ↦ funext fun b ↦ ?_
  obtain ⟨⟨x, ν⟩, i⟩ := b
  rw [half_curl_add_diff_mulVec_apply, curvatureTerm_one, Pi.zero_apply, add_zero,
    ← sum_ite_component_mul]
  simp only [mulVec, dotProduct, of_apply]
  refine sum_congr rfl fun b' _ ↦ ?_
  simp only [@eq_comm _ ν]

omit [AddCommGroup X] in
/-- **Diagonal rescalings at the sites of a componentwise matrix** are componentwise. -/
theorem diagonal_mul_componentwise_mul_diagonal (M : Matrix (X × κ) (X × κ) ℂ) (f g : X → ℂ) :
    diagonal (fun b : (X × ι) × κ ↦ f b.1.1) *
        (of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then M (b.1.1, b.2) (b'.1.1, b'.2)
          else 0) * diagonal (fun b : (X × ι) × κ ↦ g b.1.1) =
      of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then
        (diagonal (fun r : X × κ ↦ f r.1) * M * diagonal (fun r : X × κ ↦ g r.1))
          (b.1.1, b.2) (b'.1.1, b'.2) else 0 := by
  ext b b'
  simp only [diagonal_mul, mul_diagonal, of_apply]
  split_ifs <;> simp

omit [AddCommGroup X] [DecidableEq X] [DecidableEq κ] in
/-- **The form of a componentwise matrix** is the sum of the forms of the components:
`⟨v, M₁ w⟩ = ∑_ν ⟨v_ν, M w_ν⟩`. -/
theorem star_dotProduct_componentwise_mulVec (M : Matrix (X × κ) (X × κ) ℂ)
    (v w : (X × ι) × κ → ℂ) :
    star v ⬝ᵥ ((of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then
        M (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ w) =
      ∑ ν, star (fun r : X × κ ↦ v ((r.1, ν), r.2)) ⬝ᵥ (M *ᵥ fun r ↦ w ((r.1, ν), r.2)) := by
  have h (b : (X × ι) × κ) : ((of fun b b' : (X × ι) × κ ↦ if b.1.2 = b'.1.2 then
      M (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ w) b =
      (M *ᵥ fun r ↦ w ((r.1, b.1.2), r.2)) (b.1.1, b.2) := by
    rw [← sum_ite_component_mul]
    simp only [mulVec, dotProduct, of_apply]
    refine sum_congr rfl fun b' _ ↦ ?_
    simp only [@eq_comm _ b.1.2]
  simp only [dotProduct, h, Fintype.sum_prod_type, Pi.star_apply]
  rw [sum_comm]

end OneFormLaplacian

/-! ### rs17 (25.12) on the torus -/

section Torus

variable [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k L : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The conjugation cost of the covariant Laplacian** (rs17 (25.12)): on the torus with a
multiscale geometry, for every gauge field `U` and a weight `φ` that is `t`-Lipschitz in the layer
distance, `0 ≤ t ≤ 1`,
`|Re ⟨u, (e^φ Dᴴ D e^{-φ} - Dᴴ D) u⟩| ≤ c_d t² ∑ ‖u‖² / ℓ²`, `c_d = 2 d e`: across a fine edge
`|φ(x) - φ(z)| ≤ t / ℓ`, `cosh q - 1 ≤ q² e^{q²/2} / 2`, and `2 d` incident edges with unitary
blocks. -/
theorem abs_re_dotProduct_exp_conj_torusLaplacian_sub_le (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : (ι → ZMod n) × κ → ℂ) :
    |RCLike.re (star u ⬝ᵥ ((diagonal (fun r : (ι → ZMod n) × κ ↦ (Real.exp (φ r.1) : ℂ)) *
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *
        diagonal (fun r : (ι → ZMod n) × κ ↦ (Real.exp (-φ r.1) : ℂ))) *ᵥ u)) -
      RCLike.re (star u ⬝ᵥ (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u))| ≤
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 * ∑ r, ‖u r‖ ^ 2 / layerScale L k Ω r.1 ^ 2 := by
  have hL : 1 ≤ L := hgeom.one_le
  obtain ⟨hbond, -⟩ := weight_bounds_of_lipschitz hgeom ht hφ
  have hcosh (x : ι → ZMod n) {q : ℝ} (hq : |q| ≤ t / layerScale L k Ω x) :
      Real.cosh q - 1 ≤ t ^ 2 / 2 * Real.exp 1 / layerScale L k Ω x ^ 2 := by
    have hℓ := one_le_layerScale (k := k) (Ω := Ω) hL x
    have h1 : Real.cosh q ≤ Real.cosh (t / layerScale L k Ω x) :=
      Real.cosh_le_cosh.2 (hq.trans (le_abs_self _))
    have h2 := sq_mul_cosh_div_sub_one_le (ε := t) hℓ
    have h3 : Real.exp (t ^ 2 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)
    have h4 : t ^ 2 / 2 * Real.exp (t ^ 2 / 2) ≤ t ^ 2 / 2 * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (Real.cosh q - 1) * layerScale L k Ω x ^ 2 ≤
        (Real.cosh (t / layerScale L k Ω x) - 1) * layerScale L k Ω x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hβ (x : ι → ZMod n) (ν : ι) :
      Real.cosh (φ x - φ (x + Pi.single ν 1)) - 1 ≤
          t ^ 2 / 2 * Real.exp 1 / layerScale L k Ω x ^ 2 ∧
        Real.cosh (φ x - φ (x - Pi.single ν 1)) - 1 ≤
          t ^ 2 / 2 * Real.exp 1 / layerScale L k Ω x ^ 2 := by
    refine ⟨hcosh x (hbond x ν).1, hcosh x ?_⟩
    have h := (hbond (x - Pi.single ν 1) ν).2
    rwa [sub_add_cancel, abs_sub_comm] at h
  have hs (x : ι → ZMod n) : ∑ y, (Real.cosh (φ x - φ y) - 1) *
      blockNorm (fun r : (ι → ZMod n) × κ ↦ r.1) (fun r : (ι → ZMod n) × κ ↦ r.1)
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) x y ≤
      Fintype.card ι * Real.exp 1 * t ^ 2 * (layerScale L k Ω x ^ 2)⁻¹ := by
    refine (sum_cosh_sub_one_mul_blockNorm_laplacian_le (Pi.single · 1) U x (hβ x)).trans
      (le_of_eq ?_)
    have := one_le_layerScale (k := k) (Ω := Ω) hL x
    field_simp
  refine (abs_re_dotProduct_exp_conj_mulVec_sub_le_of_isHermitian_blockNorm
    (isHermitian_conjTranspose_mul_self _) hs u).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  have := one_le_layerScale (k := k) (Ω := Ω) hL r.1
  have h0 : 0 ≤ (Fintype.card ι : ℝ) * Real.exp 1 * t ^ 2 * ((layerScale L k Ω r.1 ^ 2)⁻¹ *
      ‖u r‖ ^ 2) := by positivity
  calc (Fintype.card ι : ℝ) * Real.exp 1 * t ^ 2 * ((layerScale L k Ω r.1 ^ 2)⁻¹ * ‖u r‖ ^ 2)
      ≤ 2 * ((Fintype.card ι : ℝ) * Real.exp 1 * t ^ 2 * ((layerScale L k Ω r.1 ^ 2)⁻¹ *
          ‖u r‖ ^ 2)) := by linarith
    _ = 2 * Fintype.card ι * Real.exp 1 * t ^ 2 * (‖u r‖ ^ 2 / layerScale L k Ω r.1 ^ 2) := by
        ring

/-- **The conjugation cost of the componentwise Laplacian `Δ₁` of a one-form** (rs17 (25.12)):
`Δ₁` is `Dᴴ D` on each component `A ν`, the weight read at the base site,
`|∑_ν (Re ⟨A_ν, e^φ Δ e^{-φ} A_ν⟩ - Re ⟨A_ν, Δ A_ν⟩)| ≤ c_d t² ∑_ν ∑ ‖A_ν‖² / ℓ²`,
`c_d = 2 d e`. -/
theorem abs_re_dotProduct_exp_conj_torusLaplacian_oneForm_sub_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (A : ι → (ι → ZMod n) × κ → ℂ) :
    |∑ ν, (RCLike.re (star (A ν) ⬝ᵥ ((diagonal (fun r : (ι → ZMod n) × κ ↦
        (Real.exp (φ r.1) : ℂ)) * ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *
        diagonal (fun r : (ι → ZMod n) × κ ↦ (Real.exp (-φ r.1) : ℂ))) *ᵥ A ν)) -
      RCLike.re (star (A ν) ⬝ᵥ (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ A ν)))| ≤
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 *
        ∑ ν, ∑ r, ‖A ν r‖ ^ 2 / layerScale L k Ω r.1 ^ 2 := by
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ ↦
    abs_re_dotProduct_exp_conj_torusLaplacian_sub_le hgeom U ht ht1 hφ (A ν))

/-- The flat curl. -/
local notation "𝒞₁" => covariantCurlMatrix (Pi.single · 1)
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat differences. -/
local notation "𝒟₁" => torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- **The conjugation cost of the flat Hodge Laplacian of the `1`-forms in the bond index**
(rs17 (25.12) for `Δ₁ = ½ Cᴴ C + D Dᴴ` at `U = 1`, the weight read at the base site): for a weight
`φ` that is `t`-Lipschitz in the layer distance, `0 ≤ t ≤ 1`,
`|Re ⟨u, (e^φ Δ₁ e^{-φ} - Δ₁) u⟩| ≤ c_d t² ∑_b ‖u b‖² / ℓ(b)²`, `c_d = 2 d e`. -/
theorem abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le (hgeom : IsMultiscaleGeometry L k Ω)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    |RCLike.re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Real.exp (φ b.1.1) : ℂ)) * (((1 / 2 : ℝ) : ℂ) • (𝒞₁ᴴ * 𝒞₁) + 𝒟₁ * 𝒟₁ᴴ) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
      RCLike.re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞₁ᴴ * 𝒞₁) + 𝒟₁ * 𝒟₁ᴴ) *ᵥ u))| ≤
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  rw [half_curl_add_diff_one, diagonal_mul_componentwise_mul_diagonal
    (f := fun x ↦ (Real.exp (φ x) : ℂ)) (g := fun x ↦ (Real.exp (-φ x) : ℂ)),
    star_dotProduct_componentwise_mulVec, star_dotProduct_componentwise_mulVec, map_sum, map_sum,
    ← sum_sub_distrib]
  refine (abs_re_dotProduct_exp_conj_torusLaplacian_oneForm_sub_le hgeom 1 ht ht1 hφ
    (fun ν r ↦ u ((r.1, ν), r.2))).trans_eq ?_
  congr 1
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

end Torus

end LatticeGauge.Multiscale
