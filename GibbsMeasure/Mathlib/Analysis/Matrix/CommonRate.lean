/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.InvSqrt.Decay
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A common decay rate for a family of coercive local matrices

For every matrix `T` of a family whose Hermitian parts are at least `γ > 0`, whose entries obey
`‖T x y‖ ≤ B e^{-δ d(x, y)}`, and whose lattice sums `∑_y e^{-(δ/4) d(x, y)}` are at most `κ`,
with `γ, B, δ, κ` fixed **before** the family (the family is indexed by arbitrary data: the
block side `M`, a local datum `u`, a domain `W'`, a set of free bonds `Y'`), the resolvent and,
at real data, the inverse square root decay at the **common rate**
`μ = min (δ / 2) (γ δ / (8 B κ))` (`Matrix.commonRate`):

* `Matrix.norm_inv_add_smul_one_apply_le_commonRate`:
  `‖(T + t)⁻¹ x y‖ ≤ 2 (γ + t)⁻¹ e^{-μ d(x, y)}` for `t ≥ 0`;
* `Matrix.abs_cfc_inv_sqrt_apply_le_of_resolvent`: a resolvent bound
  `‖(x + T)⁻¹ a c‖ ≤ 2 (γ + x)⁻¹ e^{-μ d}` for all `x ≥ 0` gives
  `|T^{-1/2} a c| ≤ 2 γ^{-1/2} e^{-μ d}` (the resolvent integral
  `T^{-1/2} = π⁻¹ ∫₀^∞ x^{-1/2} (x + T)⁻¹ dx`);
* `Matrix.commonBounds_of_le`: the constants of two families combine to
  `γ_c = min γ_g γ_ℓ`, `B_c = max B_g B_ℓ`, `δ_c = min δ_g δ_ℓ`;
* `Matrix.resolvent_and_invSqrt_le_commonRate`: **M-freeness**, both bounds for every member
  of a family of real symmetric matrices, the constants quantified before the family.

Every bound depends only on `γ, B, δ, κ`, not on the index of the family: this is the content of
[CA] `5.10:prop-m-freeness` (Y-B16) as repaired by the research note RS2, Theorem 1 (1.4)–(1.5),
(1.9), (1.15)–(1.19), with the local coercivity `5 γ* / 8` supplied by
`Matrix.re_star_dotProduct_mulVec_ge_of_localization`. The explicit floor of RS2 (1.23)–(1.24)
for `M` is `Real.add_two_mul_log_le_of_le`: `A₀ + 2 log M ≤ δ M / 4` once
`M ≥ max {1, (16/δ)², 8 A₀/δ}` (using `Real.log_le_sqrt`), and every large power of `L` clears
a floor (`Real.exists_forall_lt_pow`).

**Local data and fibres.** A weighted walk norm `sup_b ∑_ω ∑_{b'} e^{θ d₁} ‖A ω b b'‖ ≤ B` of the
local terms gives `∑_ω ‖A ω b b'‖ ≤ B e^{θ c} e^{-μ ρ}` for `μ ≤ θ` and `ρ ≤ d₁ + c`
(`Matrix.sum_norm_apply_le_of_sum_sum_mul_le`; the entries of the local form,
`Matrix.norm_sum_apply_le_of_sum_sum_mul_le`, RS2 (1.11); the absolute walk sum, RS2 (1.21)).
A fibre block whose coefficients are at most `c` has `L²` operator norm at most `q c`
(`Matrix.l2_opNorm_le_card_mul`, RS2 (1.16)): the scalar bounds on `bond × fibre` give the
block bounds with the factor `q_𝔤`.

Not in this file: the absolutely convergent cell-resolvent walk expansion of the local inverse
square root (RS2 (1.6)–(1.7), [CA] `4.4:lem-cell-resolvent`), whose summability step is
`Matrix.isUnit_and_hasSum_walkProd_of_parametrix`, and the construction of [CA]'s local
form-walk data on the RG objects, which supplies the hypotheses here.

## References

* [CA] *Theorem 0: complete account*, `5.10:prop-m-freeness`, `4.4:lem-local-coercivity`.
-/

@[expose] public section

open Real
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] [RCLike 𝕜]

/-- **The common Combes–Thomas rate** `μ = min (δ / 2) (γ δ / (8 B κ))` (RS2 (1.9)). -/
noncomputable def commonRate (γ B δ κ : ℝ) : ℝ :=
  min (δ / 2) (γ * δ / (8 * B * κ))

omit [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] in
/-- The common rate satisfies the hypotheses of the Combes–Thomas estimate (RS2 (1.15)):
`0 ≤ μ ≤ δ / 2` and `4 μ B κ / δ ≤ γ / 2`. -/
theorem commonRate_spec {γ B δ κ : ℝ} (hγ : 0 < γ) (hB : 0 < B) (hδ : 0 < δ) (hκ : 0 < κ) :
    0 ≤ commonRate γ B δ κ ∧ commonRate γ B δ κ ≤ δ / 2 ∧
      4 * commonRate γ B δ κ * B * κ / δ ≤ γ / 2 := by
  refine ⟨le_min (by linarith) (by positivity), min_le_left _ _, ?_⟩
  have h := min_le_right (δ / 2) (γ * δ / (8 * B * κ))
  have hBκ : 0 < B * κ := mul_pos hB hκ
  rw [div_le_iff₀ hδ]
  calc 4 * commonRate γ B δ κ * B * κ = 4 * (B * κ) * commonRate γ B δ κ := by ring
    _ ≤ 4 * (B * κ) * (γ * δ / (8 * B * κ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = γ / 2 * δ := by field_simp; ring

/-- **The resolvent at the common rate** (RS2 Theorem 1 (1.4)): if the Hermitian part of `T` is
at least `γ > 0`, `‖T x y‖ ≤ B e^{-δ d(x, y)}` and `∑_y e^{-(δ/4) d(x, y)} ≤ κ`, then
`‖(T + t)⁻¹ x y‖ ≤ 2 (γ + t)⁻¹ e^{-μ d(x, y)}` for `t ≥ 0`, `μ = commonRate γ B δ κ`. -/
theorem norm_inv_add_smul_one_apply_le_commonRate {T : Matrix ι ι 𝕜} {γ B δ κ t : ℝ}
    (hT : (T + Tᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) (hγ : 0 < γ) (hB : 0 < B) (hδ : 0 < δ)
    (hκ : 0 < κ) (hTB : ∀ x y, ‖T x y‖ ≤ B * Real.exp (-(δ * dist x y)))
    (hsum : ∀ x : ι, ∑ y, Real.exp (-(δ / 4 * dist x y)) ≤ κ) (ht : 0 ≤ t) (x y : ι) :
    ‖(T + (t : 𝕜) • 1)⁻¹ x y‖ ≤ 2 * (γ + t)⁻¹ * Real.exp (-(commonRate γ B δ κ * dist x y)) := by
  obtain ⟨h0, h1, h2⟩ := commonRate_spec hγ hB hδ hκ
  exact norm_inv_add_smul_one_apply_le_of_norm_apply_le hT hγ hB.le hδ hTB hsum h0 h1 h2 ht x y

omit [Fintype ι] in
/-- **Combining the constants of two families** (RS2 (1.9)): a matrix with Hermitian part at least
`γ`, entries at most `B e^{-δ d}`, also has Hermitian part at least `γ' ≤ γ` and entries at most
`B' e^{-δ' d}` for `B ≤ B'`, `δ' ≤ δ`. -/
theorem commonBounds_of_le {T : Matrix ι ι 𝕜} {γ γ' B B' δ δ' : ℝ}
    (hT : (T + Tᴴ - ((2 * γ : ℝ) : 𝕜) • 1).PosSemidef) (hγ' : γ' ≤ γ)
    (hTB : ∀ x y, ‖T x y‖ ≤ B * Real.exp (-(δ * dist x y))) (hB' : B ≤ B') (hδ' : δ' ≤ δ) :
    (T + Tᴴ - ((2 * γ' : ℝ) : 𝕜) • 1).PosSemidef ∧
      ∀ x y, ‖T x y‖ ≤ B' * Real.exp (-(δ' * dist x y)) := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · have hd : (T + Tᴴ - ((2 * γ' : ℝ) : 𝕜) • 1) =
        (T + Tᴴ - ((2 * γ : ℝ) : 𝕜) • 1) + ((2 * (γ - γ') : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) := by
      rw [sub_add, ← sub_smul]
      congr 2
      push_cast
      ring
    rw [hd]
    refine hT.add (PosSemidef.one.smul ?_)
    have : (0 : ℝ) ≤ 2 * (γ - γ') := by linarith
    exact_mod_cast this
  · have hB0 : 0 ≤ B := by
      have := (norm_nonneg (T x y)).trans (hTB x y)
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    calc ‖T x y‖ ≤ B * Real.exp (-(δ * dist x y)) := hTB x y
      _ ≤ B' * Real.exp (-(δ' * dist x y)) := by
          refine mul_le_mul hB' (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hB0.trans hB')
          have := mul_le_mul_of_nonneg_right hδ' (dist_nonneg (x := x) (y := y))
          linarith

end Matrix

/-! ### Local form-walk data and fibre blocks -/

section Local

namespace Matrix

variable {ι Ω R : Type*} [Fintype ι] [SeminormedAddCommGroup R]

/-- **Entries from a weighted walk norm** (RS2 (1.10)–(1.11), (1.21)): if the local terms `A ω`
of a family have weighted walk norm `sup_b ∑_ω ∑_{b'} e^{θ d₁(b, b')} ‖A ω b b'‖ ≤ B`, and the
metric `ρ` is comparable, `ρ ≤ d₁ + c` with `c ≥ 0`, `d₁ ≥ 0`, then for every rate `0 ≤ μ ≤ θ`
the absolute sum `∑_ω ‖A ω b b'‖` is at most `B e^{θ c} e^{-μ ρ(b, b')}`. Dropping every term
that does not join `b` to `b'`, this uses no global extension of the datum. -/
theorem sum_norm_apply_le_of_sum_sum_mul_le (A : Ω → Matrix ι ι R) (s : Finset Ω)
    {d₁ ρ : ι → ι → ℝ} {θ μ B c : ℝ} (hμ : 0 ≤ μ) (hμθ : μ ≤ θ) (hc : 0 ≤ c)
    (hd₁ : ∀ b b', 0 ≤ d₁ b b') (hρ : ∀ b b', ρ b b' ≤ d₁ b b' + c)
    (hA : ∀ b, ∑ ω ∈ s, ∑ b', Real.exp (θ * d₁ b b') * ‖A ω b b'‖ ≤ B) (b b' : ι) :
    ∑ ω ∈ s, ‖A ω b b'‖ ≤ B * Real.exp (θ * c) * Real.exp (-(μ * ρ b b')) := by
  have hθ : 0 ≤ θ := hμ.trans hμθ
  have h₁ : Real.exp (θ * d₁ b b') * ∑ ω ∈ s, ‖A ω b b'‖ ≤ B := by
    refine le_trans ?_ (hA b)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    exact Finset.single_le_sum (f := fun b' ↦ Real.exp (θ * d₁ b b') * ‖A ω b b'‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ b')
  have h₂ : Real.exp (-(θ * d₁ b b')) ≤ Real.exp (θ * c) * Real.exp (-(μ * ρ b b')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := hρ b b'
    have : μ * ρ b b' ≤ μ * (d₁ b b' + c) := mul_le_mul_of_nonneg_left this hμ
    have : μ * (d₁ b b' + c) ≤ θ * d₁ b b' + θ * c := by
      have := mul_le_mul_of_nonneg_right hμθ (hd₁ b b')
      have := mul_le_mul_of_nonneg_right hμθ hc
      linarith
    linarith
  have hB : 0 ≤ B := (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _)).trans h₁
  calc ∑ ω ∈ s, ‖A ω b b'‖
      = Real.exp (-(θ * d₁ b b')) * (Real.exp (θ * d₁ b b') * ∑ ω ∈ s, ‖A ω b b'‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(θ * d₁ b b')) * B := by gcongr
    _ ≤ Real.exp (θ * c) * Real.exp (-(μ * ρ b b')) * B := by gcongr
    _ = _ := by ring

/-- **The entries of a local form** (RS2 (1.11)): under the weighted walk norm bound of
`Matrix.sum_norm_apply_le_of_sum_sum_mul_le`, `‖(∑_ω A ω) b b'‖ ≤ B e^{θ c} e^{-μ ρ(b, b')}`. -/
theorem norm_sum_apply_le_of_sum_sum_mul_le (A : Ω → Matrix ι ι R) (s : Finset Ω)
    {d₁ ρ : ι → ι → ℝ} {θ μ B c : ℝ} (hμ : 0 ≤ μ) (hμθ : μ ≤ θ) (hc : 0 ≤ c)
    (hd₁ : ∀ b b', 0 ≤ d₁ b b') (hρ : ∀ b b', ρ b b' ≤ d₁ b b' + c)
    (hA : ∀ b, ∑ ω ∈ s, ∑ b', Real.exp (θ * d₁ b b') * ‖A ω b b'‖ ≤ B) (b b' : ι) :
    ‖(∑ ω ∈ s, A ω) b b'‖ ≤ B * Real.exp (θ * c) * Real.exp (-(μ * ρ b b')) := by
  simp only [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  exact
    (sum_norm_apply_le_of_sum_sum_mul_le A s hμ hμθ hc hd₁ hρ hA b b')

end Matrix

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The fibre factor** (RS2 (1.16)): a matrix whose coefficients are at most `c` has `L²`
operator norm at most `√(|m| |n|) c`; for a square fibre block of dimension `q`, at most `q c`.
This turns the scalar decay of a bond-by-fibre matrix into decay of its fibre blocks. -/
theorem l2_opNorm_le_sqrt_card_mul_card_mul {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ √(Fintype.card m * Fintype.card n) * c := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (by positivity) fun v ↦ ?_
  have hrow : ∀ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ Fintype.card n * c ^ 2 * ∑ j, ‖v j‖ ^ 2 := fun i ↦ by
    have h₁ : ‖(A *ᵥ v) i‖ ≤ ∑ j, c * ‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)))
    have h₂ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ c * ‖v j‖)
    calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, c * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      _ ≤ _ := h₂
      _ = Fintype.card n * c ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
          rw [Finset.card_univ]
          simp only [mul_pow]
          rw [← Finset.mul_sum]
          ring
  calc ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ∑ _i : m, Fintype.card n * c ^ 2 * ∑ j, ‖v j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (√(Fintype.card m * Fintype.card n) * c) ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, mul_pow, Real.sq_sqrt (by positivity),
          nsmul_eq_mul]
        ring

/-- **The fibre factor for square blocks** (RS2 (1.16)): `‖A‖ ≤ q c` for a `q × q` matrix whose
coefficients are at most `c`. -/
theorem l2_opNorm_le_card_mul {A : Matrix n n 𝕜} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  have h := l2_opNorm_le_sqrt_card_mul_card_mul hc hA
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg _)] at h

end Matrix

end Local

section InvSqrt

open MeasureTheory Set

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Resolvent decay gives inverse-square-root decay** (RS2 (1.17)–(1.19)): if `T` is
symmetric with positive eigenvalues and `|(x + T)⁻¹ a c| ≤ 2 (γ + x)⁻¹ e` for every `x > 0`,
`γ > 0`, then `|T^{-1/2} a c| ≤ 2 γ^{-1/2} e`. -/
theorem abs_cfc_inv_sqrt_apply_le_of_resolvent {T : Matrix ι ι ℝ} (hT : T.IsHermitian)
    (hpos : ∀ k, 0 < hT.eigenvalues k) {γ e : ℝ} (hγ : 0 < γ) (a c : ι)
    (hres : ∀ x, 0 < x → |(x • 1 + T)⁻¹ a c| ≤ 2 * (γ + x)⁻¹ * e) :
    |cfc (fun t : ℝ ↦ (√t)⁻¹) T a c| ≤ 2 * (√γ)⁻¹ * e := by
  rw [cfc_inv_sqrt_apply_eq_integral_Ioi hT hpos a c]
  have he : 0 ≤ e := by
    have h := (abs_nonneg _).trans (hres 1 one_pos)
    have : 0 < 2 * (γ + 1)⁻¹ := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith) this
  have hbound : ∀ x ∈ Ioi (0 : ℝ), ‖(√x)⁻¹ * (x • 1 + T)⁻¹ a c‖ ≤
      2 * e * ((√x)⁻¹ * (x + γ)⁻¹) := fun x hx ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sqrt_nonneg x)]
    have h := hres x hx
    rw [add_comm γ] at h
    calc (√x)⁻¹ * |(x • 1 + T)⁻¹ a c| ≤ (√x)⁻¹ * (2 * (x + γ)⁻¹ * e) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 (sqrt_nonneg x))
      _ = 2 * e * ((√x)⁻¹ * (x + γ)⁻¹) := by ring
  have hint := (integrableOn_Ioi_inv_sqrt_mul_inv_add hγ).const_mul (2 * e)
  have hle := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hbound))
  rw [integral_const_mul, integral_Ioi_inv_sqrt_mul_inv_add hγ, Real.norm_eq_abs] at hle
  rw [abs_mul, abs_inv, abs_of_pos pi_pos]
  calc π⁻¹ * |∫ x in Ioi 0, (√x)⁻¹ * (x • 1 + T)⁻¹ a c| ≤ π⁻¹ * (2 * e * (π * (√γ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 pi_pos.le)
    _ = 2 * (√γ)⁻¹ * e := by field_simp

/-- **M-freeness** (RS2 Theorem 1 (1.4)–(1.5), [CA] `5.10:prop-m-freeness`): for a family of
real symmetric matrices `T u`, indexed by arbitrary data `u` (the block side, the local datum,
the domain, the free bonds), with `T u ≥ γ`, `|T u x y| ≤ B e^{-δ d(x, y)}` and lattice sums
`∑_y e^{-(δ/4) d(x, y)} ≤ κ`, the constants `γ, B, δ, κ` fixed before `u`, every resolvent and
every inverse square root decays at the common rate `μ = commonRate γ B δ κ`:
`|(T u + t)⁻¹ a c| ≤ 2 (γ + t)⁻¹ e^{-μ d}` for `t ≥ 0` and `|T u^{-1/2} a c| ≤ 2 γ^{-1/2} e^{-μ d}`,
with constants independent of `u`. -/
theorem resolvent_and_invSqrt_le_commonRate [PseudoMetricSpace ι] {D : Type*}
    {T : D → Matrix ι ι ℝ} {γ B δ κ : ℝ} (hγ : 0 < γ) (hB : 0 < B) (hδ : 0 < δ) (hκ : 0 < κ)
    (hsym : ∀ u, (T u).IsHermitian) (hcoer : ∀ u, (T u - γ • 1).PosSemidef)
    (hent : ∀ u x y, |T u x y| ≤ B * Real.exp (-(δ * dist x y)))
    (hsum : ∀ x : ι, ∑ y, Real.exp (-(δ / 4 * dist x y)) ≤ κ) (u : D) (a c : ι) :
    (∀ t, 0 ≤ t → |(T u + t • 1)⁻¹ a c| ≤
      2 * (γ + t)⁻¹ * Real.exp (-(commonRate γ B δ κ * dist a c))) ∧
    |cfc (fun t : ℝ ↦ (√t)⁻¹) (T u) a c| ≤
      2 * (√γ)⁻¹ * Real.exp (-(commonRate γ B δ κ * dist a c)) := by
  have hH : (T u + (T u)ᴴ - ((2 * γ : ℝ) : ℝ) • 1).PosSemidef := by
    have e : T u + (T u)ᴴ - ((2 * γ : ℝ) : ℝ) • 1 = (2 : ℝ) • (T u - γ • 1) := by
      rw [(hsym u).eq, smul_sub, smul_smul, two_smul]
    rw [e]
    exact (hcoer u).smul (by norm_num)
  have hres (t : ℝ) (ht : 0 ≤ t) : |(T u + t • 1)⁻¹ a c| ≤
      2 * (γ + t)⁻¹ * Real.exp (-(commonRate γ B δ κ * dist a c)) := by
    have h := norm_inv_add_smul_one_apply_le_commonRate (𝕜 := ℝ) hH hγ hB hδ hκ
      (fun x y ↦ by simpa using hent u x y) hsum ht a c
    simpa using h
  refine ⟨hres, ?_⟩
  have hPD := posDef_of_posSemidef_sub_smul_one hγ (hcoer u)
  refine abs_cfc_inv_sqrt_apply_le_of_resolvent (hsym u) hPD.eigenvalues_pos hγ a c fun x hx ↦ ?_
  rw [add_comm (x • 1)]
  exact hres x hx.le

end Matrix

end InvSqrt

/-! ### The explicit floor for the block side -/

namespace Real

/-- `log x ≤ √x` for `x > 0`: `log x = 2 log √x ≤ 2 √x / e ≤ √x`. -/
theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ √x := by
  have hs : 0 < √x := sqrt_pos.2 hx
  have he : 0 < exp 1 := exp_pos 1
  have he2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h1 : log (√x / exp 1) ≤ √x / exp 1 - 1 := log_le_sub_one_of_pos (div_pos hs he)
  rw [log_div hs.ne' he.ne', log_exp, log_sqrt hx.le] at h1
  have h2 : √x / exp 1 ≤ √x / 2 := div_le_div_of_nonneg_left hs.le (by norm_num) he2
  linarith

/-- **The explicit floor of RS2 (1.23)–(1.24)**: if `δ > 0` and
`M ≥ max {1, (16/δ)², 8 max {A₀, 0} / δ}`, then `A₀ + 2 log M ≤ δ M / 4`. -/
theorem add_two_mul_log_le_of_le {δ A₀ M : ℝ} (hδ : 0 < δ) (hM1 : 1 ≤ M)
    (hM2 : (16 / δ) ^ 2 ≤ M) (hM3 : 8 * max A₀ 0 / δ ≤ M) : A₀ + 2 * log M ≤ δ * M / 4 := by
  have hM0 : 0 < M := by linarith
  have hsq : 16 / δ ≤ √M := by
    have := sqrt_le_sqrt hM2
    rwa [sqrt_sq (by positivity)] at this
  have hlog : 2 * log M ≤ δ * M / 8 := by
    have h1 := log_le_sqrt hM0
    have h2 : 2 * √M ≤ δ * M / 8 := by
      have hs0 : 0 ≤ √M := sqrt_nonneg M
      have hMs : M = √M * √M := (mul_self_sqrt hM0.le).symm
      have h3 : 16 ≤ δ * √M := by
        have := mul_le_mul_of_nonneg_left hsq hδ.le
        rwa [mul_div_cancel₀ _ hδ.ne'] at this
      have h4 : 2 * √M * 8 ≤ δ * √M * √M := by nlinarith
      calc 2 * √M ≤ δ * (√M * √M) / 8 := by nlinarith
        _ = δ * M / 8 := by rw [← hMs]
    linarith
  have hA : A₀ ≤ δ * M / 8 := by
    have h1 : A₀ ≤ max A₀ 0 := le_max_left _ _
    have h2 : 8 * max A₀ 0 ≤ M * δ := (div_le_iff₀ hδ).1 hM3
    linarith
  linarith

/-- **A power floor**: for `L > 1` and any `M₀`, every large power of `L` exceeds `M₀`
(RS2 (1.25): `M = L^m` above all floors chosen before `M`). -/
theorem exists_forall_lt_pow {L : ℝ} (hL : 1 < L) (M₀ : ℝ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, M₀ < L ^ m := by
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt M₀ hL
  exact ⟨m₀, fun m hm ↦ hm₀.trans_le (pow_le_pow_right₀ hL.le hm)⟩

end Real
