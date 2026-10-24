/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScaleKernel

/-!
# Pointwise bounds of the fine difference of the block-mean Green function

For odd `L ≥ 3` and `a > 0`, the fine difference of the Green function
`G_k = (∇ᵀ∇ + a L^{k(d-2)} Q′_kᵀ Q′_k)⁻¹` of blocks of side `L^k` satisfies, uniformly in the level
and the torus (`exists_isScaleDiffBounded`),

  `|G_k(x + e_α, x') - G_k(x, x')| ≤ ∑_{j ≤ k} K (L^j)^{1-d} e^{-γ d(x, x') / L^j}`,

by the scale decomposition (`inv_meanForm_mul_eq`): the fine difference of the smooth part
`H_b C H_bᵀ` is `(∂H_b) C H_bᵀ`, of amplitude `b^{1-d}` at the range `b`
(`exists_abs_meanSmooth_sub_le`), from the kernel decay of the fine difference of the minimiser
(`exists_abs_mul_sub_meanMinimizer_apply_le`). The block form
(`exists_abs_inv_meanForm_mulVec_sub_le_of_block`) is the second bound of T. Bałaban,
CMP 99 (1985), 389, (3.42) at `U = 1` for one layer, `|(∇ G' λ)(x)| ≤ B (L^k η) e^{-δ d} |λ|`.
The third, `|(G' ∇* λ)(x)| ≤ B (L^k η) e^{-δ d} |λ|`, follows by the symmetry of `G_k`
(`inv_meanForm_apply_comm`, `exists_abs_inv_meanForm_mul_transpose_gradient_mulVec_le_of_block`),
and the fourth, `|(Δ G' λ)(x)| ≤ B e^{-δ d} |λ|`, from `∇ᵀ∇ G_k = 1 - w Q′ᵀ Q′ G_k`
(`exists_abs_gradientGram_inv_meanForm_mulVec_le_of_block`). With
`exists_abs_inv_meanForm_mulVec_le_of_block` these are the four bounds of (3.42) at `U = 1` for
one layer.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

section Cast

variable {ι : Type*} [DecidableEq ι]

theorem siteCast_add_single {M M' : ℕ} (h : M = M') (x : ι → ZMod M) (α : ι) :
    siteCast h (x + Pi.single α 1) = siteCast h x + Pi.single α 1 := by
  subst h
  rw [siteCast_rfl, siteCast_rfl]

end Cast

section Symmetry

variable {n N : ℕ} [NeZero n] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `G_n` is symmetric. -/
theorem inv_meanForm_apply_comm {a : ℝ} (ha : 0 < a) (x x' : ι → ZMod (n * N)) :
    (meanForm n N ι (meanWeight ι a n))⁻¹ x x' = (meanForm n N ι (meanWeight ι a n))⁻¹ x' x := by
  have h := PosDef.isSymm_inv (posDef_meanForm (n := n) (N := N) (ι := ι) ha)
  exact congrFun (congrFun h x') x

end Symmetry

section Smooth

variable {L N : ℕ} [NeZero L] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (L ι) in
/-- **The fine difference of the smooth part of one step**: there are `K` and `γ > 0` with
`|(H_b C H_bᵀ)(x + e_α, x') - (H_b C H_bᵀ)(x, x')| ≤ K b / b^d e^{-γ d(x, x') / b}`, uniformly in
the odd block side `b` and the torus. -/
theorem exists_abs_meanSmooth_sub_le [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ (b N : ℕ) [NeZero b] [NeZero N], Odd b →
      ∀ (x x' : ι → ZMod (L * b * N)) (α : ι),
        |((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id *
            meanStepCovariance L b N ι a *
              ((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id)ᵀ)
                (x + Pi.single α 1) x' -
          ((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id *
            meanStepCovariance L b N ι a *
              ((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id)ᵀ) x x'| ≤
          K * ((b : ℝ) / (b : ℝ) ^ Fintype.card ι) * Real.exp (-(γ / b * torusDist x x')) := by
  obtain ⟨CH, γH, hγH, hH⟩ := exists_abs_meanMinimizer_apply_le ι ha le_rfl
  obtain ⟨CD, γD, hγD, hD⟩ := exists_abs_mul_sub_meanMinimizer_apply_le ι ha le_rfl
  obtain ⟨KC, γC, hKC, hγC, hC⟩ := exists_isExpLocal_meanStepCovariance L ι hL ha
  set d : ℝ := (Fintype.card ι : ℝ)
  set γ₁ : ℝ := min γH γD / (d + 1) with hγ₁
  have hγ₁0 : 0 < γ₁ := by positivity
  set m₁ : ℝ := min γ₁ γC / 2
  set m₂ : ℝ := min m₁ γ₁ / 2
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  set T₁ : ℝ := (2 / (1 - Real.exp (-m₁))) ^ Fintype.card ι
  set T₂ : ℝ := (2 / (1 - Real.exp (-m₂))) ^ Fintype.card ι
  have hT₁ : 0 ≤ T₁ := torusExpSum_nonneg _ hm₁
  have hT₂ : 0 ≤ T₂ := torusExpSum_nonneg _ hm₂
  have hexp_le : ∀ {M : ℕ} (u v : ι → ZMod M) (γ' : ℝ), min γH γD ≤ γ' →
      Real.exp (-(γ' * ‖fun σ ↦ (u σ - v σ).valMinAbs‖)) ≤ Real.exp (-(γ₁ * torusDist u v)) :=
    fun u v γ' hγ' ↦ exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ₁0.le
      (by rw [hγ₁, div_mul_cancel₀ _ (by positivity)]; exact hγ') u v
  refine ⟨max CD 0 * KC * T₁ * max CH 0 * T₂ * Real.exp (m₂ * d), m₂, by positivity, hm₂,
    fun b N _ _ hb x x' α ↦ ?_⟩
  set e := fineCast (ι := ι) L b N
  set H := (meanMinimizer b (L * N) ι a).submatrix e id
  set r : ℝ := (b : ℝ) ^ 2 / (b : ℝ) ^ Fintype.card ι with hr
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 (NeZero.pos b)
  set p : (ι → ZMod (L * b * N)) → ι → ZMod (L * N) := fun x ↦ torusBlockIndex b (L * N) (e x)
    with hp
  set A : Matrix (ι → ZMod (L * b * N)) (ι → ZMod (L * N)) ℝ :=
    of fun x y ↦ H (x + Pi.single α 1) y - H x y with hA
  have hHe : IsExpLocal p id H (max CH 0) γ₁ := fun i j ↦ by
    have h1 := hH a ⟨le_rfl, le_rfl⟩ b (L * N) hb (e i) j
    calc |H i j| ≤ CH * Real.exp (-(γH * ‖fun σ ↦ (torusBlockIndex b (L * N) (e i) σ -
          j σ).valMinAbs‖)) := h1
      _ ≤ max CH 0 * Real.exp (-(γ₁ * torusDist (p i) (id j))) :=
          mul_le_mul (le_max_left _ _) (hexp_le _ _ _ (min_le_left _ _)) (Real.exp_pos _).le
            (le_max_right _ _)
  have hAe : IsExpLocal p id A (max CD 0 / b) γ₁ := fun i j ↦ by
    have h1 := hD a ⟨le_rfl, le_rfl⟩ b (L * N) hb (e i) j α
    have hAij : A i j = meanMinimizer b (L * N) ι a (e i + Pi.single α 1) j -
        meanMinimizer b (L * N) ι a (e i) j := by
      simp only [hA, H, of_apply, submatrix_apply, id, e, siteCast_add_single]
    rw [hAij]
    rw [abs_mul, abs_of_pos hb0] at h1
    have h2 : |meanMinimizer b (L * N) ι a (e i + Pi.single α 1) j -
        meanMinimizer b (L * N) ι a (e i) j| ≤ CD / b *
          Real.exp (-(γD * ‖fun σ ↦ (torusBlockIndex b (L * N) (e i) σ - j σ).valMinAbs‖)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
      linarith
    refine h2.trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hb0.le)
      (hexp_le _ _ _ (min_le_right _ _)) (Real.exp_pos _).le (by positivity)
  have hκ₁ : ∀ i, ∑ j : ι → ZMod (L * N),
      Real.exp (-(min γ₁ γC / 2 * torusDist (p i) (id j))) ≤ T₁ := fun i ↦ by
    simp only [id]
    exact sum_exp_neg_mul_torusDist_le _ hm₁
  have hκ₂ : ∀ i, ∑ j : ι → ZMod (L * N),
      Real.exp (-(min m₁ γ₁ / 2 * torusDist (p i) (id j))) ≤ T₂ := fun i ↦ by
    simp only [id]
    exact sum_exp_neg_mul_torusDist_le _ hm₂
  have hP := hAe.mul (hC b N) (by positivity) (by positivity) hγ₁0.le hγC.le hκ₁
  have hT := hP.mul hHe.transpose (by positivity) (le_max_right _ _) hm₁.le hγ₁0.le hκ₂
  have hdiff : (H * meanStepCovariance L b N ι a * Hᵀ) (x + Pi.single α 1) x' -
      (H * meanStepCovariance L b N ι a * Hᵀ) x x' =
      (A * meanStepCovariance L b N ι a * Hᵀ) x x' := by
    simp only [Matrix.mul_assoc]
    rw [mul_apply, mul_apply, mul_apply, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hA, of_apply]
    ring
  rw [hdiff]
  refine (hT x x').trans ?_
  have hDd := torusDist_le_mul_torusDist_torusBlockIndex (n := b) (N := L * N) (e x) (e x')
  rw [torusDist_siteCast] at hDd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hexp : Real.exp (-(m₂ * torusDist (p x) (p x'))) ≤
      Real.exp (m₂ * d) * Real.exp (-(m₂ / b * torusDist x x')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : torusDist x x' / b ≤ torusDist (p x) (p x') + d := by
      rw [div_le_iff₀ hb0]
      have : d * ((b : ℝ) - 1) ≤ d * b := by nlinarith
      simp only [hp]
      nlinarith
    have h2 : m₂ / b * torusDist x x' = m₂ * (torusDist x x' / b) := by ring
    rw [h2]
    nlinarith
  have hrb : max CD 0 / b * (KC * r) = max CD 0 * KC * ((b : ℝ) / (b : ℝ) ^ Fintype.card ι) := by
    simp only [hr]
    field_simp
  calc max CD 0 / b * (KC * r) * T₁ * max CH 0 * T₂ *
        Real.exp (-(m₂ * torusDist (p x) (p x')))
      ≤ max CD 0 / b * (KC * r) * T₁ * max CH 0 * T₂ *
          (Real.exp (m₂ * d) * Real.exp (-(m₂ / b * torusDist x x'))) := by
        gcongr
    _ = _ := by rw [hrb]; ring

end Smooth

/-! ### The pointwise bound of the fine difference -/

section Pointwise

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- The fine differences of the kernel of the block-mean Green function of side `n` are bounded
by the multiscale bound of exponent `1` and level `k`, on every torus. -/
def IsScaleDiffBounded (a K γ : ℝ) (L n k : ℕ) : Prop :=
  ∀ [NeZero n] (N : ℕ) [NeZero N] (x x' : ι → ZMod (n * N)) (α : ι),
    |(meanForm n N ι (meanWeight ι a n))⁻¹ (x + Pi.single α 1) x' -
      (meanForm n N ι (meanWeight ι a n))⁻¹ x x'| ≤ scaleSumBound ι L 1 K γ k (torusDist x x')

variable (ι) in
/-- **The fine difference of the block-mean Green function is bounded pointwise by the
multiscale bound of exponent `1`, uniformly in the level and the torus**: for odd `L ≥ 3` and
`a > 0` there are `K` and `γ > 0` with
`|G_k(x + e_α, x') - G_k(x, x')| ≤ ∑_{j ≤ k} K (L^j)^{1-d} e^{-γ d(x, x') / L^j}`. -/
theorem exists_isScaleDiffBounded [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hLo : Odd L)
    {a : ℝ} (ha : 0 < a) :
    ∃ K γ : ℝ, 0 ≤ K ∧ 0 < γ ∧ ∀ k, IsScaleDiffBounded ι a K γ L (L ^ k) k := by
  obtain ⟨K₀, γ₀, hK₀, hγ₀, h0⟩ := exists_isScaleBounded ι hL hLo ha
  obtain ⟨KT, γT, hKT, hγT, hT⟩ := exists_abs_meanSmooth_sub_le L ι hL ha
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  set K : ℝ := max (2 * K₀ * Real.exp γ₀) (KT * ((L : ℝ) ^ Fintype.card ι / L)) with hK
  set γ : ℝ := min γ₀ γT with hγ
  have hγ0 : 0 < γ := lt_min hγ₀ hγT
  refine ⟨K, γ, le_max_of_le_left (by positivity), hγ0, fun k ↦ ?_⟩
  induction k with
  | zero =>
    rw [pow_zero]
    intro _ N _ x x' α
    have hb : IsScaleBounded ι a K₀ γ₀ L (L ^ 0) 0 := h0 0
    rw [pow_zero] at hb
    have h1 := hb N (x + Pi.single α 1) x'
    have h2 := hb N x x'
    simp only [scaleSumBound, zero_add, range_one, sum_singleton, pow_zero, one_pow, div_one,
      mul_one] at h1 h2 ⊢
    have htri := torusDist_triangle x (x + Pi.single α 1) x'
    have hstep := torusDist_add_single_le x α
    have hd := torusDist_nonneg' x x'
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    have e1 : Real.exp (-(γ₀ * torusDist (x + Pi.single α 1) x')) ≤
        Real.exp γ₀ * Real.exp (-(γ₀ * torusDist x x')) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (-(γ₀ * torusDist x x')) ≤ Real.exp (-(γ * torusDist x x')) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left γ₀ γT])
    have e3 : (1 : ℝ) ≤ Real.exp γ₀ := Real.one_le_exp hγ₀.le
    calc K₀ * Real.exp (-(γ₀ * torusDist (x + Pi.single α 1) x')) +
          K₀ * Real.exp (-(γ₀ * torusDist x x'))
        ≤ K₀ * (Real.exp γ₀ * Real.exp (-(γ₀ * torusDist x x'))) +
            K₀ * (Real.exp γ₀ * Real.exp (-(γ₀ * torusDist x x'))) := by
          gcongr
          exact le_mul_of_one_le_left (Real.exp_pos _).le e3
      _ = 2 * K₀ * Real.exp γ₀ * Real.exp (-(γ₀ * torusDist x x')) := by ring
      _ ≤ K * Real.exp (-(γ * torusDist x x')) :=
          mul_le_mul (le_max_left _ _) e2 (Real.exp_pos _).le (le_max_of_le_left (by positivity))
  | succ k ih =>
    rw [pow_succ']
    intro _ N _ x x' α
    have hb : Odd (L ^ k) := hLo.pow
    rw [inv_meanForm_mul_eq hL ha, Matrix.add_apply, Matrix.add_apply, submatrix_apply,
      submatrix_apply, siteCast_add_single]
    have hsplit : ∀ u v w z : ℝ, u + v - (w + z) = (u - w) + (v - z) := fun _ _ _ _ ↦ by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 := ih (L * N) (fineCast L (L ^ k) N x) (fineCast L (L ^ k) N x') α
    rw [torusDist_siteCast] at h1
    have h2 := hT (L ^ k) N hb x x' α
    rw [scaleSumBound, sum_range_succ, ← scaleSumBound]
    refine add_le_add h1 (h2.trans ?_)
    have hd := torusDist_nonneg' x x'
    have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
    push_cast
    have hamp : KT * ((L : ℝ) ^ k / ((L : ℝ) ^ k) ^ Fintype.card ι) ≤
        K * (((L : ℝ) ^ (k + 1)) ^ 1 / ((L : ℝ) ^ (k + 1)) ^ Fintype.card ι) := by
      have e : (L : ℝ) ^ k / ((L : ℝ) ^ k) ^ Fintype.card ι =
          ((L : ℝ) ^ Fintype.card ι / L) *
            (((L : ℝ) ^ (k + 1)) ^ 1 / ((L : ℝ) ^ (k + 1)) ^ Fintype.card ι) := by
        rw [pow_succ]
        field_simp
        ring
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hrate : γ / (L : ℝ) ^ (k + 1) * torusDist x x' ≤ γT / (L : ℝ) ^ k * torusDist x x' := by
      refine mul_le_mul_of_nonneg_right ?_ hd
      rw [pow_succ]
      calc γ / ((L : ℝ) ^ k * L) ≤ γ / (L : ℝ) ^ k :=
            div_le_div_of_nonneg_left hγ0.le hLk (le_mul_of_one_le_right hLk.le hL1)
        _ ≤ γT / (L : ℝ) ^ k := div_le_div_of_nonneg_right (min_le_right _ _) hLk.le
    exact mul_le_mul hamp (Real.exp_le_exp.2 (neg_le_neg hrate)) (Real.exp_pos _).le
      (by positivity)

variable (ι) in
/-- **The second bound of (3.42) at `U = 1` for one layer**: for odd `L ≥ 3` and `a > 0` there
are `B` and `δ > 0` such that for every `f` supported on the block `z'` of side `L^k` with
`|f| ≤ m`, `|(G_k f)(x + e_α) - (G_k f)(x)| ≤ B L^k e^{-δ d(⌊x⌋, z')} m`; in physical units,
`|(∇ G' λ)(x)| ≤ B (L^k η) e^{-δ d(y, y')} |λ|`. -/
theorem exists_abs_inv_meanForm_mulVec_sub_le_of_block [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x : ι → ZMod (L ^ k * N)) (α : ι)
      (z' : ι → ZMod N) (f : (ι → ZMod (L ^ k * N)) → ℝ) (m : ℝ),
      (∀ x', f x' ≠ 0 → torusBlockIndex (L ^ k) N x' = z') → (∀ x', |f x'| ≤ m) →
      |((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f) (x + Pi.single α 1) -
          ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f) x| ≤
        B * (L : ℝ) ^ k * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z')) * m := by
  obtain ⟨K, γ, hK, hγ, hbound⟩ := exists_isScaleDiffBounded ι hL hLo ha
  refine ⟨K * (2 * (1 + γ / 2) / (γ / 2)) ^ Fintype.card ι *
    Real.exp (γ / 2 * Fintype.card ι) * 2, γ / 2, by positivity, half_pos hγ,
    fun k N _ x α z' f m hf hm ↦ ?_⟩
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  set F : Matrix (ι → ZMod (L ^ k * N)) (ι → ZMod (L ^ k * N)) ℝ :=
    of fun y x' ↦ G (y + Pi.single α 1) x' - G y x'
  have hFf : (G *ᵥ f) (x + Pi.single α 1) - (G *ᵥ f) x = (F *ᵥ f) x := by
    simp only [F, mulVec, dotProduct, of_apply, sub_mul, sum_sub_distrib]
  rw [hFf]
  have h := abs_mulVec_le_of_scaleSumBound hL le_rfl hK hγ F x (fun x' ↦ hbound k N x x' α) z' f
    hf hm
  rw [pow_one] at h
  exact h

end Pointwise

/-! ### The third and fourth bounds of (3.42) -/

section Entries

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `G ∇ᵀ` read through the symmetry of `G`: `(G ∇ᵀ)(x, (x', μ)) = G(x' + e_μ, x) - G(x', x)`. -/
theorem inv_meanForm_mul_transpose_gradient_apply {n N : ℕ} [NeZero n] [NeZero N] {a : ℝ}
    (ha : 0 < a) (x : ι → ZMod (n * N)) (l : LatticeLink (ι → ZMod (n * N)) ι) :
    ((meanForm n N ι (meanWeight ι a n))⁻¹ *
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)))ᵀ) x l =
      (meanForm n N ι (meanWeight ι a n))⁻¹ (l.site + Pi.single l.dir 1) x -
        (meanForm n N ι (meanWeight ι a n))⁻¹ l.site x := by
  rw [mul_apply]
  simp only [transpose_apply, LinearMap.toMatrix'_apply, gradient_apply, LatticeLink.target,
    mul_sub, sum_sub_distrib]
  rw [inv_meanForm_apply_comm ha, inv_meanForm_apply_comm ha l.site]
  simp [Pi.single_apply]

variable (ι) in
/-- **The third bound of (3.42) at `U = 1` for one layer**: for link fields `λ` supported on the
links of the block `z'` with `|λ| ≤ m`, `|(G_k ∇ᵀ λ)(x)| ≤ B L^k e^{-δ d(⌊x⌋, z')} m`; in physical
units `|(G' ∇* λ)(x)| ≤ B (L^k η) e^{-δ d(y, y')} |λ|`. -/
theorem exists_abs_inv_meanForm_mul_transpose_gradient_mulVec_le_of_block [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x : ι → ZMod (L ^ k * N))
      (z' : ι → ZMod N) (lam : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, lam l ≠ 0 → torusBlockIndex (L ^ k) N l.site = z') → (∀ l, |lam l| ≤ m) →
      |(((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *
          (LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
            (Pi.single · 1)))ᵀ) *ᵥ lam) x| ≤
        B * (L : ℝ) ^ k * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z')) * m := by
  obtain ⟨K, γ, hK, hγ, hbound⟩ := exists_isScaleDiffBounded ι hL hLo ha
  set B₀ : ℝ := K * (2 * (1 + γ / 2) / (γ / 2)) ^ Fintype.card ι *
    Real.exp (γ / 2 * Fintype.card ι) * 2
  refine ⟨Fintype.card ι * B₀, γ / 2, by positivity, half_pos hγ,
    fun k N _ x z' lam m hlam hm ↦ ?_⟩
  set G := (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  have hsplit : ((G * (LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
      (Pi.single · 1)))ᵀ) *ᵥ lam) x = ∑ μ, ((of fun y x' ↦ G (x' + Pi.single μ 1) y - G x' y) *ᵥ
        fun x' ↦ lam ⟨x', μ⟩) x := by
    rw [mulVec, dotProduct, sum_latticeLink_eq]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [mulVec, dotProduct, of_apply, G]
    exact sum_congr rfl fun x' _ ↦ by rw [inv_meanForm_mul_transpose_gradient_apply ha]
  rw [hsplit]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ μ : ι, |((of fun y x' ↦ G (x' + Pi.single μ 1) y - G x' y) *ᵥ
      fun x' ↦ lam ⟨x', μ⟩) x| ≤ B₀ * (L : ℝ) ^ k *
        Real.exp (-(γ / 2 * torusDist (torusBlockIndex (L ^ k) N x) z')) * m := by
    intro μ
    have h := abs_mulVec_le_of_scaleSumBound hL le_rfl hK hγ
      (of fun y x' ↦ G (x' + Pi.single μ 1) y - G x' y) x
      (fun x' ↦ by
        rw [of_apply, torusDist_comm]
        exact hbound k N x' x μ) z' (fun x' ↦ lam ⟨x', μ⟩) (fun x' hx' ↦ hlam _ hx')
      (fun x' ↦ hm _)
    rw [pow_one] at h
    exact h
  refine (sum_le_sum fun μ _ ↦ hterm μ).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

variable (ι) in
/-- **The fourth bound of (3.42) at `U = 1` for one layer**: for `f` supported on the block `z'`
with `|f| ≤ m`, `|(∇ᵀ∇ G_k f)(x)| ≤ B e^{-δ d(⌊x⌋, z')} m`; in physical units
`|(Δ G' λ)(x)| ≤ B e^{-δ d(y, y')} |λ|`. From `∇ᵀ∇ G_k = 1 - w Q′ᵀ Q′ G_k`. -/
theorem exists_abs_gradientGram_inv_meanForm_mulVec_le_of_block [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (x : ι → ZMod (L ^ k * N))
      (z' : ι → ZMod N) (f : (ι → ZMod (L ^ k * N)) → ℝ) (m : ℝ),
      (∀ x', f x' ≠ 0 → torusBlockIndex (L ^ k) N x' = z') → (∀ x', |f x'| ≤ m) →
      |(((LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
          (Pi.single · 1)))ᵀ * LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N))
            (ι := ι) (Pi.single · 1))) *ᵥ
          ((meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f)) x| ≤
        B * Real.exp (-(δ * torusDist (torusBlockIndex (L ^ k) N x) z')) * m := by
  obtain ⟨B₀, δ, hB₀, hδ, h0⟩ := exists_abs_inv_meanForm_mulVec_le_of_block ι hL hLo ha
  refine ⟨1 + a * B₀, δ, by positivity, hδ, fun k N _ x z' f m hf hm ↦ ?_⟩
  set w := meanWeight ι a (L ^ k)
  set G := (meanForm (L ^ k) N ι w)⁻¹
  set A := (LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
    (Pi.single · 1)))ᵀ * LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι)
      (Pi.single · 1))
  set Q := meanMatrix (L ^ k) N ι
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm x)
  have hdet : IsUnit (meanForm (L ^ k) N ι w).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_meanForm ha).isUnit
  have hAG : A *ᵥ (G *ᵥ f) = f - w • (Qᵀ *ᵥ (Q *ᵥ (G *ᵥ f))) := by
    have h1 : meanForm (L ^ k) N ι w *ᵥ (G *ᵥ f) = f := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [meanForm, add_mulVec] at h1
    rw [eq_sub_of_add_eq h1, smul_mulVec, ← mulVec_mulVec]
  rw [hAG, Pi.sub_apply]
  set D := torusDist (torusBlockIndex (L ^ k) N x) z'
  have hD0 : 0 ≤ D := torusDist_nonneg' _ _
  have hfx : |f x| ≤ Real.exp (-(δ * D)) * m := by
    by_cases hx : f x = 0
    · rw [hx, abs_zero]; positivity
    · have : D = 0 := by simp only [D, hf x hx, torusDist_self]
      rw [this, mul_zero, neg_zero, Real.exp_zero, one_mul]
      exact hm x
  -- the averaged term
  have hn0 : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by
    have := NeZero.pos (L ^ k)
    exact_mod_cast this
  have hnd : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι := pow_pos hn0 _
  have hQt : (Qᵀ *ᵥ (Q *ᵥ (G *ᵥ f))) x = (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
      (Q *ᵥ (G *ᵥ f)) (torusBlockIndex (L ^ k) N x) := by
    rw [transpose_toMatrix'_torusSiteAverage_mulVec]
  have hmean : |(Q *ᵥ (G *ᵥ f)) (torusBlockIndex (L ^ k) N x)| ≤
      B₀ * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * D)) * m := by
    rw [LinearMap.toMatrix'_mulVec, torusSiteAverage_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hr : ∀ r ∈ blockOffsets (ι := ι) (L ^ k), |(((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
        (G *ᵥ f) (torusBlockCenter (L ^ k) N (torusBlockIndex (L ^ k) N x) +
          ∑ ν, r ν • Pi.single ν 1)| ≤
        (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
          (B₀ * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * D)) * m) := by
      intro r hr
      rw [abs_mul, abs_of_pos (inv_pos.2 hnd)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hnd.le)
      have hblk := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add
        (torusBlockIndex (L ^ k) N x) (mem_blockOffsets.1 hr)).1
      rw [sum_zsmul_single_one]
      have := h0 k N (torusBlockCenter (L ^ k) N (torusBlockIndex (L ^ k) N x) +
        fun ν ↦ (r ν : ZMod (L ^ k * N))) z' f m hf hm
      rwa [hblk] at this
    refine (sum_le_sum hr).trans_eq ?_
    exact sum_blockOffsets_inv_pow _
  have hw : w * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ * ((L : ℝ) ^ k) ^ 2 = a := by
    simp only [w, meanWeight]
    push_cast
    field_simp
  calc |f x - (w • (Qᵀ *ᵥ (Q *ᵥ (G *ᵥ f)))) x|
      ≤ |f x| + |w * (Qᵀ *ᵥ (Q *ᵥ (G *ᵥ f))) x| := by
        rw [Pi.smul_apply, smul_eq_mul]; exact abs_sub _ _
    _ ≤ Real.exp (-(δ * D)) * m +
          w * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
            (B₀ * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * D)) * m) := by
        refine add_le_add hfx ?_
        have hw0 : 0 < w := by simp only [w, meanWeight]; positivity
        rw [hQt, abs_mul, abs_mul, abs_of_pos hw0, abs_of_pos (inv_pos.2 hnd), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmean (by positivity))
          hw0.le
    _ = (1 + a * B₀) * Real.exp (-(δ * D)) * m := by
        rw [show w * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ * (B₀ * ((L : ℝ) ^ k) ^ 2 *
          Real.exp (-(δ * D)) * m) = (w * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
            ((L : ℝ) ^ k) ^ 2) * B₀ * Real.exp (-(δ * D)) * m by ring, hw]
        ring

end Entries

end LatticeGauge.Abelian
