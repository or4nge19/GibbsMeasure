/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerCoercive
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.QuadraticCutoff
public import GibbsMeasure.Model.LatticeGauge.BackgroundGauge

/-!
# The right inverse of the average of gauge functions at the constant curvature backgrounds

The profile of a block of the torus and the pieces of the right inverse `J` of the average of
gauge functions `Q'_t(U_s)` (rs21 §4.2, (4.3)–(4.7)):

* `blockProfile m x₀`: **the profile of the block** `x₀ + [0, m)^ι` of the torus `(ℤ/M)^ι`, the
  product of the samples `p_m` of the quadratic cutoff (`Real.quadraticCutoffSample`) normalised
  to mean one: it vanishes off the block, `0 ≤ ψ ≤ 4^d`, `∑ ψ = m^d` (`sum_blockProfile`), and
  for `M ≥ m + 2` its first and second differences along `e_μ` are at most `4^d 8 / m` and
  `4^d 64 / m²` across the whole torus, including the boundary of the block
  (`abs_blockProfile_add_single_sub_le`, `abs_blockProfile_add_single_sub_sub_le`);
* `transpose_of_repr_gaugeDirection_mulVec`: **`Xᵀ` is minus the background divergence** in a
  trace-orthonormal basis (`sum_trace_gaugeDirection_mul`): the gauge directions are `-D_W` and
  the background divergence is `δ_W = D_W^*`, the incoming adjoint; with the gauge covariance
  `backgroundDivergence_gaugeTransform`;
* `norm_gaugeDirection_blockProfile_smul_le`,
  `norm_backgroundDivergence_gaugeDirection_blockProfile_smul_le`: in a near-flat Landau frame,
  `‖D(V)(ψ w)‖ ≤ 4^d (8 / m + 2 δ) ‖w‖` and
  `‖D_V^* D_V (ψ w)‖ ≤ d 4^d (64 / m² + 32 δ / m + 4 δ²) ‖w‖`;
* `exists_cellInverse_curvatureBackground`: the right inverse on one cell of `U_s` (rs21 (4.5));
  `exists_cellInverse_of_levelPlaquette`: the same at every background whose plaquettes of the
  levels are within `(L²)^{K-j} B` of `1`, `B L^{2K} ≤ κ₁` (axial frames, no Landau form);
* `exists_rightInverse_towerGaugeAverage_of_cellInverse`: **the right inverse from cell inverses**
  (frame-abstract): `Q'_t J = 1`, `|J v|² ≤ J₀ m^d |v|²`, `|D J v|² ≤ J₁ m^{d-2} |v|²`, and
  `|D^* D J v|² ≤ J₂ m^{d-4} |v|²` when the frames are Landau frames on the profiles;
* `exists_rightInverse_towerGaugeAverage_curvatureBackground`: **the right inverse `J` of
  `Q'_t(U_s)`** with the three bounds (rs21 (4.7)), uniformly in `N`, `K`, `t`;
  `exists_rightInverse_towerGaugeAverage_of_levelPlaquette`: `Q'_t J = 1` and the bounds on `J`
  and `D J` at the small-field backgrounds;
* `exists_matrix_rightInverse_towerGaugeAverage_curvatureBackground`: **(b2) in coordinates**,
  `T J = 1`, `|J g| ≤ J₀ |g|`, `|X J g| ≤ J₁ / m |g|`, `|Xᵀ X J g| ≤ J₂ / m² |g|` for
  `T = m^{d/2} P'` (the data of `Matrix.exists_projection_laplacian_landau`).
-/

@[expose] public section

open Matrix

namespace LatticeGauge

/-! ### The profile of a block -/

section Profile

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

/-- **The samples along a circle of `M ≥ m + 2` sites are samples along `ℤ`**: at every `z`, the
values at `z + 1`, `z`, `z - 1` are those at `r + 1`, `r`, `r - 1` for some integer `r` (the
samples vanish off `[0, m)`, so the wrap-around `M - 1 → 0` reads zeros). -/
theorem exists_quadraticCutoffSample_val {m : ℕ} (hm : 0 < m) (hmM : m + 2 ≤ M) (z : ZMod M) :
    ∃ r : ℤ, Real.quadraticCutoffSample m ((z + 1).val : ℤ) =
        Real.quadraticCutoffSample m (r + 1) ∧
      Real.quadraticCutoffSample m (z.val : ℤ) = Real.quadraticCutoffSample m r ∧
      Real.quadraticCutoffSample m ((z - 1).val : ℤ) = Real.quadraticCutoffSample m (r - 1) := by
  have hz := ZMod.val_lt z
  have h1 : (z + 1).val = (z.val + 1) % M := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have h2 : (z - 1).val = (z.val + (M - 1)) % M := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_sub (by omega),
      ZMod.natCast_self, Nat.cast_one, zero_sub, ← sub_eq_add_neg]
  have hzero : ∀ r : ℕ, m ≤ r → Real.quadraticCutoffSample m (r : ℤ) = 0 := fun r hr ↦
    Real.quadraticCutoffSample_eq_zero hm (Or.inr (by exact_mod_cast hr))
  by_cases hlast : z.val + 1 = M
  · refine ⟨-1, ?_, ?_, ?_⟩
    · rw [h1, hlast, Nat.mod_self]
      norm_num
    · rw [hzero _ (by omega), Real.quadraticCutoffSample_eq_zero hm (Or.inl (by norm_num))]
    · rw [h2, show z.val + (M - 1) = (M - 2) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), hzero _ (by omega),
        Real.quadraticCutoffSample_eq_zero hm (Or.inl (by norm_num))]
  · by_cases hfirst : z.val = 0
    · refine ⟨0, ?_, ?_, ?_⟩
      · rw [h1, hfirst, Nat.mod_eq_of_lt (by omega)]
        norm_num
      · rw [hfirst]
        norm_num
      · rw [h2, hfirst, zero_add, Nat.mod_eq_of_lt (by omega), hzero _ (by omega),
          Real.quadraticCutoffSample_eq_zero hm (Or.inl (by norm_num))]
    · refine ⟨z.val, ?_, rfl, ?_⟩
      · rw [h1, Nat.mod_eq_of_lt (by omega)]
        push_cast
        rfl
      · rw [h2, show z.val + (M - 1) = (z.val - 1) + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        push_cast [show 1 ≤ z.val by omega]
        rfl

variable (M) in
/-- **The profile of the block `x₀ + [0, m)^ι`**: the product over the coordinates of the samples
`p_m` of the quadratic cutoff at `(x - x₀)_μ`, each divided by their mean `S = m⁻¹ ∑_{r < m} p_m(r)`
(rs21 (4.3)). -/
noncomputable def blockProfile (m : ℕ) (x₀ x : ι → ZMod M) : ℝ :=
  ∏ μ, Real.quadraticCutoffSample m (((x - x₀) μ).val : ℤ) /
    ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m)

omit [DecidableEq ι] [NeZero M] in
theorem blockProfile_nonneg (m : ℕ) (x₀ x : ι → ZMod M) : 0 ≤ blockProfile M m x₀ x :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (Real.quadraticCutoffSample_nonneg _ _)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.quadraticCutoffSample_nonneg _ _)
      (Nat.cast_nonneg _))

omit [DecidableEq ι] [NeZero M] in
/-- The mean of the samples is at least `1 / 4`. -/
theorem quarter_le_mean_quadraticCutoffSample {m : ℕ} (hm : 0 < m) :
    (1 : ℝ) / 4 ≤ (∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  linarith [Real.le_sum_quadraticCutoffSample hm]

omit [DecidableEq ι] [NeZero M] in
/-- A factor of the profile is at most `4`. -/
theorem quadraticCutoffSample_div_mean_le {m : ℕ} (hm : 0 < m) (r : ℤ) :
    Real.quadraticCutoffSample m r / ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m)
      ≤ 4 := by
  have h := quarter_le_mean_quadraticCutoffSample hm
  rw [div_le_iff₀ (by linarith)]
  linarith [Real.quadraticCutoffSample_le_one m r]

omit [DecidableEq ι] [NeZero M] in
theorem blockProfile_le {m : ℕ} (hm : 0 < m) (x₀ x : ι → ZMod M) :
    blockProfile M m x₀ x ≤ 4 ^ Fintype.card ι := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Real.quadraticCutoffSample_nonneg _ _)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.quadraticCutoffSample_nonneg _ _)
      (Nat.cast_nonneg _))) fun _ _ ↦ quadraticCutoffSample_div_mean_le hm _

omit [DecidableEq ι] [NeZero M] in
/-- **The profile vanishes off the block.** -/
theorem blockProfile_eq_zero {m : ℕ} (hm : 0 < m) {x₀ x : ι → ZMod M}
    (hx : ∃ μ, m ≤ ((x - x₀) μ).val) : blockProfile M m x₀ x = 0 := by
  obtain ⟨μ, hμ⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
  rw [Real.quadraticCutoffSample_eq_zero hm (Or.inr (by exact_mod_cast hμ)), zero_div]

/-- **The profile has mean one**: `∑_x ψ(x) = m^d` (rs21 (4.3)). -/
theorem sum_blockProfile {m : ℕ} (hm : 0 < m) (hmM : m ≤ M) (x₀ : ι → ZMod M) :
    ∑ x, blockProfile M m x₀ x = (m : ℝ) ^ Fintype.card ι := by
  set S := (∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m with hS
  have hS0 : 0 < S := by linarith [quarter_le_mean_quadraticCutoffSample hm]
  have hline : ∑ z : ZMod M, Real.quadraticCutoffSample m (z.val : ℤ) / S = m := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := NeZero.pos M; omega⟩
    have e : ∑ z : ZMod (n + 1), Real.quadraticCutoffSample m (z.val : ℤ) =
        ∑ r ∈ Finset.range (n + 1), Real.quadraticCutoffSample m r :=
      Fin.sum_univ_eq_sum_range (fun r ↦ Real.quadraticCutoffSample m (r : ℤ)) (n + 1)
    rw [← Finset.sum_div, e, ← Finset.sum_range_add_sum_Ico _ hmM,
      Finset.sum_eq_zero (s := Finset.Ico m (n + 1)) fun r hr ↦
        Real.quadraticCutoffSample_eq_zero hm (Or.inr (by
          exact_mod_cast (Finset.mem_Ico.1 hr).1)), add_zero, hS]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hsum : ∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r ≠ 0 := by
      intro h
      rw [hS, h, zero_div] at hS0
      exact lt_irrefl _ hS0
    field_simp
  have htr : ∑ x, blockProfile M m x₀ x =
      ∑ y : ι → ZMod M, ∏ μ, Real.quadraticCutoffSample m ((y μ).val : ℤ) / S :=
    Fintype.sum_equiv (Equiv.subRight x₀) _ _ fun x ↦ rfl
  rw [htr, ← Fintype.prod_sum (fun (_ : ι) (z : ZMod M) ↦
    Real.quadraticCutoffSample m (z.val : ℤ) / S)]
  simp only [hline, Finset.prod_const, Finset.card_univ]

omit [NeZero M] in
/-- The profile is its factor along `μ` times the product of the others. -/
theorem blockProfile_eq_mul (m : ℕ) (x₀ x : ι → ZMod M) (μ : ι) :
    blockProfile M m x₀ x = Real.quadraticCutoffSample m (((x - x₀) μ).val : ℤ) /
        ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m) *
      ∏ ν ∈ Finset.univ.erase μ, Real.quadraticCutoffSample m (((x - x₀) ν).val : ℤ) /
        ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ μ)).symm

omit [NeZero M] in
/-- Moving along `e_μ` does not change the other factors. -/
theorem prod_erase_blockProfile_add_smul (m : ℕ) (x₀ x : ι → ZMod M) (μ : ι) (k : ZMod M) :
    ∏ ν ∈ Finset.univ.erase μ, Real.quadraticCutoffSample m
        (((x + Pi.single μ k - x₀ : ι → ZMod M) ν).val : ℤ) /
        ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m) =
      ∏ ν ∈ Finset.univ.erase μ, Real.quadraticCutoffSample m (((x - x₀) ν).val : ℤ) /
        ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m) :=
  Finset.prod_congr rfl fun ν hν ↦ by
    rw [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hν), add_zero,
      Pi.sub_apply]

omit [NeZero M] in
/-- The other factors of the profile are at most `4^{d-1}`. -/
theorem prod_erase_quadraticCutoffSample_div_mean_le {m : ℕ} (hm : 0 < m) (x₀ x : ι → ZMod M)
    (μ : ι) :
    ∏ ν ∈ Finset.univ.erase μ, Real.quadraticCutoffSample m (((x - x₀) ν).val : ℤ) /
        ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m) ≤
      4 ^ (Fintype.card ι - 1) := by
  rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ μ), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Real.quadraticCutoffSample_nonneg _ _)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.quadraticCutoffSample_nonneg _ _)
      (Nat.cast_nonneg _))) fun _ _ ↦ quadraticCutoffSample_div_mean_le hm _

omit [DecidableEq ι] [NeZero M] in
theorem pow_card_sub_one_mul_four (μ : ι) :
    (4 : ℝ) ^ (Fintype.card ι - 1) * 4 = 4 ^ Fintype.card ι := by
  have h : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨μ⟩
  rw [← pow_succ, Nat.sub_add_cancel h]

/-- **The first differences of the profile** are at most `4^d 8 / m` everywhere on the torus,
`M ≥ m + 2` (rs21 (4.4)). -/
theorem abs_blockProfile_add_single_sub_le {m : ℕ} (hm : 0 < m) (hmM : m + 2 ≤ M)
    (x₀ x : ι → ZMod M) (μ : ι) :
    |blockProfile M m x₀ (x + Pi.single μ 1) - blockProfile M m x₀ x| ≤
      4 ^ Fintype.card ι * 8 / m := by
  have e : (x + Pi.single μ 1 - x₀ : ι → ZMod M) μ = (x - x₀) μ + 1 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
    ring
  obtain ⟨r, h1, h2, -⟩ := exists_quadraticCutoffSample_val hm hmM ((x - x₀) μ)
  rw [blockProfile_eq_mul m x₀ (x + Pi.single μ 1) μ, blockProfile_eq_mul m x₀ x μ,
    prod_erase_blockProfile_add_smul, e, h1, h2]
  set P := ∏ ν ∈ Finset.univ.erase μ, Real.quadraticCutoffSample m (((x - x₀) ν).val : ℤ) /
    ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m) with hPdef
  set S := (∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m with hSdef
  have hS : 1 / 4 ≤ S := quarter_le_mean_quadraticCutoffSample hm
  have hP : P ≤ 4 ^ (Fintype.card ι - 1) := prod_erase_quadraticCutoffSample_div_mean_le hm x₀ x μ
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦
    div_nonneg (Real.quadraticCutoffSample_nonneg _ _) (by linarith)
  have hPS : P / S ≤ 4 * 4 ^ (Fintype.card ι - 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hd := Real.abs_quadraticCutoffSample_sub_le hm r
  rw [show Real.quadraticCutoffSample m (r + 1) / S * P - Real.quadraticCutoffSample m r / S * P =
    (Real.quadraticCutoffSample m (r + 1) - Real.quadraticCutoffSample m r) * (P / S) by ring,
    abs_mul, abs_of_nonneg (div_nonneg hP0 (by linarith))]
  calc _ ≤ 8 / (m : ℝ) * (4 * 4 ^ (Fintype.card ι - 1)) :=
        mul_le_mul hd hPS (div_nonneg hP0 (by linarith)) (by positivity)
    _ = 4 ^ Fintype.card ι * 8 / (m : ℝ) := by
        rw [mul_comm 4, pow_card_sub_one_mul_four μ]
        ring

/-- **The second differences of the profile** are at most `4^d 64 / m²` everywhere on the torus,
`M ≥ m + 2` (rs21 (4.4)). -/
theorem abs_blockProfile_add_single_sub_sub_le {m : ℕ} (hm : 0 < m) (hmM : m + 2 ≤ M)
    (x₀ x : ι → ZMod M) (μ : ι) :
    |blockProfile M m x₀ (x + Pi.single μ 1) - 2 * blockProfile M m x₀ x +
      blockProfile M m x₀ (x - Pi.single μ 1)| ≤ 4 ^ Fintype.card ι * 64 / (m : ℝ) ^ 2 := by
  have hneg : x - Pi.single μ 1 = x + Pi.single μ (-1) := by
    rw [Pi.single_neg, sub_eq_add_neg]
  have e1 : (x + Pi.single μ 1 - x₀ : ι → ZMod M) μ = (x - x₀) μ + 1 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
    ring
  have e2 : (x + Pi.single μ (-1) - x₀ : ι → ZMod M) μ = (x - x₀) μ - 1 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
    ring
  obtain ⟨r, h1, h2, h3⟩ := exists_quadraticCutoffSample_val hm hmM ((x - x₀) μ)
  rw [blockProfile_eq_mul m x₀ (x + Pi.single μ 1) μ, blockProfile_eq_mul m x₀ x μ,
    hneg, blockProfile_eq_mul m x₀ (x + Pi.single μ (-1)) μ, prod_erase_blockProfile_add_smul,
    prod_erase_blockProfile_add_smul, e1, e2, h1, h2, h3]
  set P := ∏ ν ∈ Finset.univ.erase μ, Real.quadraticCutoffSample m (((x - x₀) ν).val : ℤ) /
    ((∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m) with hPdef
  set S := (∑ r ∈ Finset.range m, Real.quadraticCutoffSample m r) / m with hSdef
  have hS : 1 / 4 ≤ S := quarter_le_mean_quadraticCutoffSample hm
  have hP : P ≤ 4 ^ (Fintype.card ι - 1) := prod_erase_quadraticCutoffSample_div_mean_le hm x₀ x μ
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦
    div_nonneg (Real.quadraticCutoffSample_nonneg _ _) (by linarith)
  have hPS : P / S ≤ 4 * 4 ^ (Fintype.card ι - 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hd := Real.abs_quadraticCutoffSample_sub_sub_le hm r
  rw [show Real.quadraticCutoffSample m (r + 1) / S * P -
      2 * (Real.quadraticCutoffSample m r / S * P) + Real.quadraticCutoffSample m (r - 1) / S * P =
    (Real.quadraticCutoffSample m (r + 1) - 2 * Real.quadraticCutoffSample m r +
      Real.quadraticCutoffSample m (r - 1)) * (P / S) by ring,
    abs_mul, abs_of_nonneg (div_nonneg hP0 (by linarith))]
  calc _ ≤ 64 / (m : ℝ) ^ 2 * (4 * 4 ^ (Fintype.card ι - 1)) :=
        mul_le_mul hd hPS (div_nonneg hP0 (by linarith)) (by positivity)
    _ = 4 ^ Fintype.card ι * 64 / (m : ℝ) ^ 2 := by
        rw [mul_comm 4, pow_card_sub_one_mul_four μ]
        ring

end Profile

/-! ### The transpose of the gauge directions -/

section Adjoint

variable {X ι A : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [CStarAlgebra A]

/-- **Minus the background divergence is the adjoint of the gauge directions** for a cyclic `τ`:
`∑_l τ (D(W) ω (l) Y (l)) = -∑_x τ (ω (x) δ_W Y (x))`. The gauge directions
`ω(x) - Ad(W(l)) ω(x′)` are minus the covariant forward difference `D_W`, and the background
divergence `δ_W` is its incoming adjoint `D_W^*`. -/
theorem sum_trace_gaugeDirection_mul {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (e : ι → X) (W : LatticeLink X ι → unitary A) (ω : X → selfAdjoint A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    ∑ l, τ ((gaugeDirection e W ω l : A) * Y l) =
      ∑ x, τ ((ω x : A) * -backgroundDivergence e W Y x) := by
  have key (a w y : A) : τ (w * a * star w * y) = τ (a * (star w * y * w)) := by
    rw [show w * a * star w * y = w * (a * star w * y) by noncomm_ring, hτ]
    congr 1
    noncomm_ring
  have hl (l : LatticeLink X ι) : τ ((gaugeDirection e W ω l : A) * Y l) =
      τ ((ω l.site : A) * Y l) - τ ((ω (l.target e) : A) * unitaryConj (W l)⁻¹ (Y l)) := by
    rw [coe_gaugeDirection_apply, sub_mul, map_sub, key, unitaryConj_apply, ← Unitary.star_eq_inv,
      Unitary.coe_star, star_star]
  simp only [hl, Finset.sum_sub_distrib]
  rw [← (LatticeLink.equivProd (X := X) (ι := ι)).symm.sum_comp,
    ← (LatticeLink.equivProd (X := X) (ι := ι)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [LatticeLink.equivProd_symm_apply, LatticeLink.target]
  have h2 : ∑ x : X, ∑ μ : ι, τ ((ω (x + e μ) : A) * unitaryConj (W ⟨x, μ⟩)⁻¹ (Y ⟨x, μ⟩)) =
      ∑ x : X, ∑ μ : ι, τ ((ω x : A) * unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (Y ⟨x - e μ, μ⟩)) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x μ ↦ τ ((ω x : A) *
      unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (Y ⟨x - e μ, μ⟩)))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact Fintype.sum_equiv (Equiv.addRight (e μ)) _ _ fun x ↦ by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [backgroundDivergence_apply, ← Finset.sum_neg_distrib, Finset.mul_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [neg_sub, mul_sub, map_sub]

omit [Fintype X] in
/-- **Gauge covariance of the background divergence**: if `Z(l) = Ad(g(x)) Y(l)`, `x` the site of
`l`, then `D_{g · W}^* Z (x) = Ad(g(x)) D_W^* Y (x)`. -/
theorem backgroundDivergence_gaugeTransform (e : ι → X) (g : X → unitary A)
    (W : LatticeLink X ι → unitary A) {Y Z : LatticeLink X ι → selfAdjoint A}
    (h : ∀ l, (Z l : A) = unitaryConj (g l.site) (Y l)) (x : X) :
    backgroundDivergence e (gaugeTransform LatticeLink.site (LatticeLink.target e) g W) Z x =
      unitaryConj (g x) (backgroundDivergence e W Y x) := by
  simp only [backgroundDivergence_apply, map_sum, map_sub]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hl : gaugeTransform LatticeLink.site (LatticeLink.target e) g W ⟨x - e μ, μ⟩ =
      g (x - e μ) * W ⟨x - e μ, μ⟩ * (g x)⁻¹ := by
    change g (x - e μ) * W ⟨x - e μ, μ⟩ * (g (x - e μ + e μ))⁻¹ = _
    rw [sub_add_cancel]
  rw [h ⟨x, μ⟩, h ⟨x - e μ, μ⟩, hl]
  dsimp only
  congr 1
  rw [← unitaryConj_mul_apply, ← unitaryConj_mul_apply]
  congr 1
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

omit [Fintype X] in
/-- The background divergence is additive in the field. -/
theorem backgroundDivergence_sum {α : Type*} (s : Finset α) (e : ι → X)
    (W : LatticeLink X ι → unitary A) (Y : α → LatticeLink X ι → selfAdjoint A) (x : X) :
    backgroundDivergence e W (∑ i ∈ s, Y i) x = ∑ i ∈ s, backgroundDivergence e W (Y i) x := by
  simp only [backgroundDivergence_apply, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
    map_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_sub_distrib]

end Adjoint

section TowerAdjoint

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The transpose of the matrix of the gauge directions is minus the background divergence**
in a trace-orthonormal basis: `Xᵀ y` is minus the coordinates in `levelSiteBasis b` of `δ_W Y`,
`Y` the field of coordinates `y` (`sum_trace_gaugeDirection_mul`; the gauge directions are
`-D_W` and `δ_W = D_W^*`). -/
theorem transpose_of_repr_gaugeDirection_mulVec {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (y : levelCoordIndex ι κ L N K → ℝ) :
    (Matrix.of (fun r g ↦ (levelBasis b K).repr (gaugeDirection (Pi.single · 1) W
        (Pi.single g.1 (b g.2))) r))ᵀ *ᵥ y =
      -(levelSiteBasis (L := L) (N := N) b K).equivFun (fun x ↦
        ⟨backgroundDivergence (Pi.single · 1) W ((levelBasis b K).equivFun.symm y) x,
          isSelfAdjoint_backgroundDivergence _ _ _ x⟩) := by
  classical
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  set Y := (levelBasis b K).equivFun.symm y with hY
  have hy (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a : κ) : b.repr (Y l) a = y (l, a) := by
    rw [← levelBasis_repr_apply b Y (l, a), ← Module.Basis.equivFun_apply, hY,
      LinearEquiv.apply_symm_apply]
  funext g
  obtain ⟨x, a⟩ := g
  rw [Pi.neg_apply, levelSiteBasis_equivFun_apply, Module.Basis.equivFun_apply, mulVec,
    dotProduct]
  simp only [transpose_apply, of_apply]
  rw [Fintype.sum_prod_type]
  simp only [levelBasis_repr_apply, ← hy]
  have hδ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ∑ a', b.repr (gaugeDirection (Pi.single · 1) W (Pi.single x (b a)) l) a' * b.repr (Y l) a' =
        τ ((gaugeDirection (Pi.single · 1) W (Pi.single x (b a)) l : A) * Y l) :=
    (selfAdjoint.trace_mul_eq_sum_repr_mul hb _ _).symm
  simp only [hδ]
  rw [sum_trace_gaugeDirection_mul hτ, Finset.sum_eq_single x (fun x' _ hx' ↦ by
    rw [Pi.single_eq_of_ne hx', ZeroMemClass.coe_zero, zero_mul, map_zero])
    (fun h ↦ absurd (Finset.mem_univ x) h), Pi.single_eq_same, mul_neg, map_neg, neg_inj]
  have h := selfAdjoint.trace_mul_eq_sum_repr_mul hb (b a)
    ⟨backgroundDivergence (Pi.single · 1) W Y x, isSelfAdjoint_backgroundDivergence _ _ _ x⟩
  rw [h, Module.Basis.repr_self, Finset.sum_eq_single a (fun a' _ ha' ↦ by
    rw [Finsupp.single_eq_of_ne ha', zero_mul]) (fun h ↦ absurd (Finset.mem_univ a) h),
    Finsupp.single_eq_same, one_mul]

end TowerAdjoint

/-! ### Cells, locality, inverses near the identity -/

/-- **A map within `ε ≤ 1/2` of the identity has a right inverse of norm at most `2`** on a
finite-dimensional normed space. -/
theorem LinearMap.exists_comp_eq_id_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hT : ∀ w, ‖T w - w‖ ≤ ε * ‖w‖) :
    ∃ S : E →ₗ[ℝ] E, T ∘ₗ S = LinearMap.id ∧ ∀ v, ‖S v‖ ≤ 2 * ‖v‖ := by
  have hlow (w : E) : ‖w‖ ≤ 2 * ‖T w‖ := by
    have h1 := norm_sub_norm_le w (T w)
    have h2 := hT w
    rw [norm_sub_rev] at h1
    nlinarith [norm_nonneg w, norm_nonneg (T w)]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have := hlow w
    rw [hw, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  set e := LinearEquiv.ofInjectiveEndo T hinj
  refine ⟨e.symm.toLinearMap, ?_, fun v ↦ ?_⟩
  · ext v
    exact e.apply_symm_apply v
  · have := hlow (e.symm v)
    rwa [show T (e.symm v) = v from e.apply_symm_apply v] at this

/-- **Cauchy–Schwarz for a sum of vectors**: `|∑_{i ∈ s} v_i|² ≤ #s ∑_{i ∈ s} |v_i|²`. -/
theorem Matrix.sum_dotProduct_sum_le_card_mul {α n : Type*} [Fintype n] (s : Finset α)
    (v : α → n → ℝ) :
    (∑ i ∈ s, v i) ⬝ᵥ (∑ i ∈ s, v i) ≤ s.card * ∑ i ∈ s, v i ⬝ᵥ v i := by
  simp only [dotProduct, Finset.sum_apply]
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  simpa only [sq] using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ v i c)

section Cells

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **A site within `m = L^{K-t}` of the corner of a cell in every coordinate lies in the cell.** -/
theorem towerIndex_eq_of_val_sub_towerCorner_lt {t : ℕ} (ht : t ≤ K)
    (ct : ι → ZMod (towerSize L N t)) {x : ι → ZMod (towerSize L N K)}
    (hx : ∀ ν, ((x - towerCorner L N K t ct) ν).val < L ^ (K - t)) :
    towerIndex L N K t x = ct := by
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hm : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  rw [towerIndex_eq_iff_blockCorner_eq ht, Multiscale.blockCorner_eq_iff (NeZero.pos L)]
  intro ν
  have hc := val_towerCorner (L := L) (N := N) ht ct ν
  have hct : (ct ν).val < L ^ t * N := (ZMod.val_lt _).trans_eq (towerSize_eq t)
  have hM : towerSize L N K = L ^ t * N * L ^ (K - t) := by
    rw [towerSize_eq, mul_right_comm, ← pow_add, Nat.add_sub_cancel' ht]
  have hlt : (towerCorner L N K t ct ν).val + ((x - towerCorner L N K t ct) ν).val <
      towerSize L N K := by
    have h3 : (ct ν).val * L ^ (K - t) + ((x - towerCorner L N K t ct) ν).val <
        L ^ t * N * L ^ (K - t) := by
      have := hx ν
      have h2 : ((ct ν).val + 1) * L ^ (K - t) ≤ L ^ t * N * L ^ (K - t) :=
        Nat.mul_le_mul_right _ hct
      nlinarith
    rw [hc]
    rw [← hM] at h3
    exact h3
  have hxv : (x ν).val = (towerCorner L N K t ct ν).val + ((x - towerCorner L N K t ct) ν).val := by
    rw [← ZMod.val_add_of_lt hlt, Pi.sub_apply, add_sub_cancel]
  rw [hxv, hc, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (hx ν), zero_add,
    Nat.mul_div_cancel _ hm]

/-- **Site locality of the average of gauge functions**: if `ω` vanishes on the cell `c_t`, then
`Q'_t(V) ω (c_t) = 0` at every background `V` (`norm_towerGaugeAverage_sub_one_le_of_cell` with
the trivial bound `‖V - 1‖ ≤ 2` and the block mean at `1`). -/
theorem towerGaugeAverage_apply_eq_zero_of_cell {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t))
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hω : ∀ x, towerIndex L N K t x = ct → ω x = 0) : towerGaugeAverage F V t ω ct = 0 := by
  have h := norm_towerGaugeAverage_sub_one_le_of_cell hF V ct (b := fun _ ↦ 2)
    (fun _ ↦ by norm_num) (fun i _ _ l _ _ ↦ (norm_sub_le _ _).trans (by
      have h1 := norm_coe_unitary_le_one (levelFieldN A L N K V i l)
      have h2 : ‖(1 : A)‖ ≤ 1 := by simpa using norm_coe_unitary_le_one (1 : unitary A)
      linarith)) ω le_rfl ht ct (by rw [towerIndex_self])
  have h0 : ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct), ‖(ω x : A)‖ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by rw [hω x (Finset.mem_filter.1 hx).2]; simp
  have h1 : towerGaugeAverage F 1 t ω ct = 0 := by
    rw [towerGaugeAverage_one_apply hF ht, Finset.sum_eq_zero fun x hx ↦
      hω x (Finset.mem_filter.1 hx).2, smul_zero]
  rw [h0, mul_zero, mul_zero, h1, ZeroMemClass.coe_zero, sub_zero, norm_le_zero_iff] at h
  exact Subtype.ext h

end Cells

/-! ### The gauge directions and the Laplacian of a profile -/

section ProfileDirections

variable {ι A : Type*} [CStarAlgebra A]

/-- **Conjugation and its inverse near `1`**: `‖2 z - u z u⋆ - u⋆ z u‖ ≤ 4 ‖u - 1‖² ‖z‖`
(`2 - u - u⋆ = (u - 1)⋆ (u - 1)`). -/
theorem norm_two_smul_sub_unitaryConj_sub_unitaryConj_inv_le (u : unitary A) (z : A) :
    ‖2 • z - unitaryConj u z - unitaryConj u⁻¹ z‖ ≤ 4 * ‖(u : A) - 1‖ ^ 2 * ‖z‖ := by
  set E : A := (u : A) - 1 with hE
  have hu1 : star (u : A) * u = 1 := Unitary.star_mul_self_of_mem u.2
  have hu2 : (u : A) * star (u : A) = 1 := Unitary.mul_star_self_of_mem u.2
  have e : 2 • z - unitaryConj u z - unitaryConj u⁻¹ z =
      star E * E * z + z * (E * star E) - E * z * star E - star E * z * E := by
    rw [unitaryConj_apply, unitaryConj_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star,
      hE, star_sub, star_one]
    have h : (2 : ℕ) • z = star (u : A) * u * z + z * ((u : A) * star (u : A)) := by
      rw [hu1, hu2, one_mul, mul_one, two_nsmul]
    rw [h]
    noncomm_ring
  have hEs : ‖star E‖ = ‖E‖ := norm_star E
  rw [e]
  calc ‖star E * E * z + z * (E * star E) - E * z * star E - star E * z * E‖
      ≤ ‖star E * E * z‖ + ‖z * (E * star E)‖ + ‖E * z * star E‖ + ‖star E * z * E‖ := by
        have h1 := norm_sub_le (star E * E * z + z * (E * star E) - E * z * star E)
          (star E * z * E)
        have h2 := norm_sub_le (star E * E * z + z * (E * star E)) (E * z * star E)
        have h3 := norm_add_le (star E * E * z) (z * (E * star E))
        linarith
    _ ≤ ‖E‖ * ‖E‖ * ‖z‖ + ‖z‖ * (‖E‖ * ‖E‖) + ‖E‖ * ‖z‖ * ‖E‖ + ‖E‖ * ‖z‖ * ‖E‖ := by
        gcongr
        · exact (norm_mul_le _ _).trans (by gcongr; exact (norm_mul_le _ _).trans_eq (by rw [hEs]))
        · exact (norm_mul_le _ _).trans (by gcongr; exact (norm_mul_le _ _).trans_eq (by rw [hEs]))
        · exact (norm_mul_le _ _).trans (by rw [hEs]; gcongr; exact norm_mul_le _ _)
        · exact (norm_mul_le _ _).trans (by gcongr; exact (norm_mul_le _ _).trans_eq (by rw [hEs]))
    _ = 4 * ‖E‖ ^ 2 * ‖z‖ := by ring

/-- The gauge directions of `x ↦ ψ(x) w`: `ψ(x) w - ψ(x + e_μ) Ad(V(l)) w`. -/
theorem coe_gaugeDirection_smul_const {X : Type*} [AddGroup X] (e : ι → X)
    (V : LatticeLink X ι → unitary A) (ψ : X → ℝ) (w : selfAdjoint A) (l : LatticeLink X ι) :
    (gaugeDirection e V (fun x ↦ ψ x • w) l : A) =
      ψ l.site • (w : A) - ψ (l.target e) • unitaryConj (V l) (w : A) := by
  rw [coe_gaugeDirection_apply, selfAdjoint.val_smul, selfAdjoint.val_smul, ← map_smul]
  rfl

/-- **The covariant Laplacian of `x ↦ ψ(x) w`**: with the gauge directions `-D_V` and
`δ_V = D_V^*`, `D_V^* D_V (ψ w) (x) = -δ_V (D(V) (ψ w)) (x) = ∑_μ (2 ψ(x) w -
ψ(x + e_μ) Ad(V(x, μ)) w - ψ(x - e_μ) Ad(V(x - e_μ, μ))⁻¹ w)`. -/
theorem backgroundDivergence_gaugeDirection_smul_const {X : Type*} [AddCommGroup X] [Fintype ι]
    (e : ι → X) (V : LatticeLink X ι → unitary A) (ψ : X → ℝ) (w : selfAdjoint A) (x : X) :
    -backgroundDivergence e V (gaugeDirection e V (fun x ↦ ψ x • w)) x =
      ∑ μ, ((2 * ψ x) • (w : A) - ψ (x + e μ) • unitaryConj (V ⟨x, μ⟩) (w : A) -
        ψ (x - e μ) • unitaryConj (V ⟨x - e μ, μ⟩)⁻¹ (w : A)) := by
  rw [backgroundDivergence_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [neg_sub]
  rw [coe_gaugeDirection_smul_const, coe_gaugeDirection_smul_const]
  simp only [LatticeLink.target, sub_add_cancel, map_sub, map_smul, unitaryConj_inv_unitaryConj]
  rw [mul_smul, two_smul]
  abel

end ProfileDirections

section ProfileEstimates

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] {M : ℕ} [NeZero M]

/-- **The gauge directions of a profile** (rs21 (4.7), the first difference): if the links
touching the block `x₀ + [0, m)^ι` are within `δ` of `1`, then
`‖D(V) (ψ w) (l)‖ ≤ 4^d (8 / m + 2 δ) ‖w‖` on every link, `ψ = blockProfile M m x₀`. -/
theorem norm_gaugeDirection_blockProfile_smul_le {m : ℕ} (hm : 0 < m) (hmM : m + 2 ≤ M)
    (x₀ : ι → ZMod M) (V : LatticeLink (ι → ZMod M) ι → unitary A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ l : LatticeLink (ι → ZMod M) ι, (blockProfile M m x₀ l.site ≠ 0 ∨
      blockProfile M m x₀ (l.site + Pi.single l.dir 1) ≠ 0) → ‖(V l : A) - 1‖ ≤ δ)
    (w : selfAdjoint A) (l : LatticeLink (ι → ZMod M) ι) :
    ‖(gaugeDirection (Pi.single · 1) V (fun x ↦ blockProfile M m x₀ x • w) l : A)‖ ≤
      4 ^ Fintype.card ι * (8 / m + 2 * δ) * ‖(w : A)‖ := by
  rw [coe_gaugeDirection_smul_const]
  have ht : l.target (Pi.single · 1) = l.site + Pi.single l.dir 1 := rfl
  rw [ht]
  set ψ := blockProfile M m x₀ with hψdef
  by_cases h : ψ l.site ≠ 0 ∨ ψ (l.site + Pi.single l.dir 1) ≠ 0
  · have hV := hδ l h
    have e : ψ l.site • (w : A) - ψ (l.site + Pi.single l.dir 1) • unitaryConj (V l) (w : A) =
        (ψ l.site - ψ (l.site + Pi.single l.dir 1)) • (w : A) -
          ψ (l.site + Pi.single l.dir 1) • (unitaryConj (V l) (w : A) - w) := by
      rw [sub_smul, smul_sub]
      abel
    rw [e]
    have h1 := abs_blockProfile_add_single_sub_le hm hmM x₀ l.site l.dir
    have h2 := norm_unitaryConj_sub_le (V l) (w : A)
    have hψ := blockProfile_le hm x₀ (l.site + Pi.single l.dir 1)
    have hψ0 := blockProfile_nonneg m x₀ (l.site + Pi.single l.dir 1)
    calc ‖(ψ l.site - ψ (l.site + Pi.single l.dir 1)) • (w : A) -
          ψ (l.site + Pi.single l.dir 1) • (unitaryConj (V l) (w : A) - w)‖
        ≤ |ψ l.site - ψ (l.site + Pi.single l.dir 1)| * ‖(w : A)‖ +
            ψ (l.site + Pi.single l.dir 1) * ‖unitaryConj (V l) (w : A) - w‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hψ0]
      _ ≤ 4 ^ Fintype.card ι * 8 / m * ‖(w : A)‖ +
            4 ^ Fintype.card ι * (2 * δ * ‖(w : A)‖) := by
          gcongr
          · rw [abs_sub_comm]
            exact h1
          · exact h2.trans (by gcongr)
      _ = _ := by ring
  · push Not at h
    rw [h.1, h.2, zero_smul, zero_smul, sub_zero, norm_zero]
    positivity

/-- **The covariant Laplacian of a profile** (rs21 (4.7), the second difference): if the links
touching the block are within `δ` of `1` and, at the sites of the block, `V(x, μ) = V(x - e_μ, μ)`
(the Landau frame), then `‖D_V^* D_V (ψ w) (x)‖ ≤ d 4^d (64 / m² + 32 δ / m + 4 δ²) ‖w‖`. In the
block, `2 ψ w - ψ₊ W w - ψ₋ W⁻¹ w =
(2 ψ - ψ₊ - ψ₋) w - (ψ₊ - ψ₋)(W w - w) + ψ₋ (2 w - W w - W⁻¹ w)`; off it `ψ = 0` and
`ψ₊ + ψ₋ = |ψ₊ - 2 ψ + ψ₋|` is a second difference. -/
theorem norm_backgroundDivergence_gaugeDirection_blockProfile_smul_le {m : ℕ} (hm : 0 < m)
    (hmM : m + 2 ≤ M) (x₀ : ι → ZMod M) (V : LatticeLink (ι → ZMod M) ι → unitary A) {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hδ : ∀ l : LatticeLink (ι → ZMod M) ι, (blockProfile M m x₀ l.site ≠ 0 ∨
      blockProfile M m x₀ (l.site + Pi.single l.dir 1) ≠ 0) → ‖(V l : A) - 1‖ ≤ δ)
    (hC : ∀ x μ, blockProfile M m x₀ x ≠ 0 → V ⟨x, μ⟩ = V ⟨x - Pi.single μ 1, μ⟩)
    (w : selfAdjoint A) (x : ι → ZMod M) :
    ‖backgroundDivergence (Pi.single · 1) V
        (gaugeDirection (Pi.single · 1) V (fun x ↦ blockProfile M m x₀ x • w)) x‖ ≤
      Fintype.card ι * 4 ^ Fintype.card ι * (64 / (m : ℝ) ^ 2 + 32 * δ / m + 4 * δ ^ 2) *
        ‖(w : A)‖ := by
  rw [← norm_neg, backgroundDivergence_gaugeDirection_smul_const]
  set ψ := blockProfile M m x₀ with hψdef
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set B₀ := 4 ^ Fintype.card ι * (64 / (m : ℝ) ^ 2 + 32 * δ / m + 4 * δ ^ 2) * ‖(w : A)‖
  have hterm (μ : ι) : ‖(2 * ψ x) • (w : A) -
      ψ (x + Pi.single μ 1) • unitaryConj (V ⟨x, μ⟩) (w : A) -
      ψ (x - Pi.single μ 1) • unitaryConj (V ⟨x - Pi.single μ 1, μ⟩)⁻¹ (w : A)‖ ≤ B₀ := by
    have hd2 := abs_blockProfile_add_single_sub_sub_le hm hmM x₀ x μ
    have hp0 := blockProfile_nonneg m x₀ (x + Pi.single μ 1)
    have hm0 := blockProfile_nonneg m x₀ (x - Pi.single μ 1)
    have hB : 4 ^ Fintype.card ι * 64 / (m : ℝ) ^ 2 * ‖(w : A)‖ ≤ B₀ := by
      simp only [B₀]
      have : 0 ≤ 32 * δ / m + 4 * δ ^ 2 := by positivity
      have hw := norm_nonneg (w : A)
      have h4 : (0 : ℝ) ≤ 4 ^ Fintype.card ι := by positivity
      rw [mul_div_assoc]
      nlinarith [mul_nonneg (mul_nonneg h4 this) hw]
    by_cases hx : ψ x = 0
    · rw [hx, mul_zero, zero_smul, zero_sub]
      refine le_trans ?_ hB
      calc ‖-(ψ (x + Pi.single μ 1) • unitaryConj (V ⟨x, μ⟩) (w : A)) -
            ψ (x - Pi.single μ 1) • unitaryConj (V ⟨x - Pi.single μ 1, μ⟩)⁻¹ (w : A)‖
          ≤ ψ (x + Pi.single μ 1) * ‖(w : A)‖ + ψ (x - Pi.single μ 1) * ‖(w : A)‖ := by
            refine (norm_sub_le _ _).trans (le_of_eq ?_)
            rw [norm_neg, norm_smul, norm_smul, norm_unitaryConj_apply, norm_unitaryConj_apply,
              Real.norm_of_nonneg hp0, Real.norm_of_nonneg hm0]
        _ = |ψ (x + Pi.single μ 1) - 2 * ψ x + ψ (x - Pi.single μ 1)| * ‖(w : A)‖ := by
            rw [hx, mul_zero, sub_zero, abs_of_nonneg (by linarith), add_mul]
        _ ≤ _ := by gcongr
    · have hW := hC x μ hx
      have hV := hδ ⟨x, μ⟩ (Or.inl hx)
      rw [← hW]
      set W := V ⟨x, μ⟩
      have e : (2 * ψ x) • (w : A) - ψ (x + Pi.single μ 1) • unitaryConj W (w : A) -
          ψ (x - Pi.single μ 1) • unitaryConj W⁻¹ (w : A) =
          (2 * ψ x - ψ (x + Pi.single μ 1) - ψ (x - Pi.single μ 1)) • (w : A) -
            (ψ (x + Pi.single μ 1) - ψ (x - Pi.single μ 1)) • (unitaryConj W (w : A) - w) +
            ψ (x - Pi.single μ 1) • (2 • (w : A) - unitaryConj W (w : A) -
              unitaryConj W⁻¹ (w : A)) := by
        module
      rw [e]
      have h1 := abs_blockProfile_add_single_sub_le hm hmM x₀ x μ
      have h1' := abs_blockProfile_add_single_sub_le hm hmM x₀ (x - Pi.single μ 1) μ
      rw [sub_add_cancel] at h1'
      have hpm : |ψ (x + Pi.single μ 1) - ψ (x - Pi.single μ 1)| ≤
          2 * (4 ^ Fintype.card ι * 8 / m) := by
        have := abs_sub_le (ψ (x + Pi.single μ 1)) (ψ x) (ψ (x - Pi.single μ 1))
        linarith
      have hc1 := norm_unitaryConj_sub_le W (w : A)
      have hc2 := norm_two_smul_sub_unitaryConj_sub_unitaryConj_inv_le W (w : A)
      have hψm := blockProfile_le hm x₀ (x - Pi.single μ 1)
      have hVW : ‖(W : A) - 1‖ ≤ δ := hV
      calc _ ≤ |2 * ψ x - ψ (x + Pi.single μ 1) - ψ (x - Pi.single μ 1)| * ‖(w : A)‖ +
              |ψ (x + Pi.single μ 1) - ψ (x - Pi.single μ 1)| *
                ‖unitaryConj W (w : A) - w‖ +
              ψ (x - Pi.single μ 1) * ‖2 • (w : A) - unitaryConj W (w : A) -
                unitaryConj W⁻¹ (w : A)‖ := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_))
              (le_of_eq ?_))
            · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            · rw [norm_smul, Real.norm_of_nonneg hm0]
        _ ≤ 4 ^ Fintype.card ι * 64 / (m : ℝ) ^ 2 * ‖(w : A)‖ +
              2 * (4 ^ Fintype.card ι * 8 / m) * (2 * δ * ‖(w : A)‖) +
              4 ^ Fintype.card ι * (4 * δ ^ 2 * ‖(w : A)‖) := by
            gcongr
            · rw [show 2 * ψ x - ψ (x + Pi.single μ 1) - ψ (x - Pi.single μ 1) =
                -(ψ (x + Pi.single μ 1) - 2 * ψ x + ψ (x - Pi.single μ 1)) by ring, abs_neg]
              exact hd2
            · exact hc1.trans (by gcongr)
            · exact hc2.trans (by gcongr)
        _ = B₀ := by simp only [B₀]; ring
  refine (norm_sum_le _ _).trans ?_
  calc ∑ μ, _ ≤ ∑ _μ : ι, B₀ := Finset.sum_le_sum fun μ _ ↦ hterm μ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [B₀]
        ring

end ProfileEstimates

/-! ### The profile of a cell of `U_s` in its affine frame -/

section CellProfile

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L]
  [NeZero N]

omit [LinearOrder ι] in
/-- Where the profile of a block does not vanish, the offsets from its corner are below `m`. -/
theorem val_sub_lt_of_blockProfile_ne_zero {M m : ℕ} [NeZero M] (hm : 0 < m)
    {x₀ x : ι → ZMod M} (hx : blockProfile M m x₀ x ≠ 0) (ν : ι) : ((x - x₀) ν).val < m := by
  by_contra h
  exact hx (blockProfile_eq_zero hm ⟨ν, by omega⟩)

omit [LinearOrder ι] in
/-- Off the cell `c_t` the profile of the cell vanishes. -/
theorem blockProfile_towerCorner_eq_zero {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t))
    {x : ι → ZMod (towerSize L N K)} (hx : towerIndex L N K t x ≠ ct) :
    blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) x = 0 := by
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  by_contra h
  exact hx (towerIndex_eq_of_val_sub_towerCorner_lt ht ct
    (val_sub_lt_of_blockProfile_ne_zero (pow_pos (NeZero.pos L) _) h))

omit [Fintype ι] [LinearOrder ι] in
/-- At a site with offsets below `m ≤ M - 2` from `x₀`, the lift from `x₀ - 1` is the offset
plus one. -/
theorem torusLift_sub_sub_one_apply {M m : ℕ} [NeZero M] (hmM : m + 2 ≤ M) {x₀ x : ι → ZMod M}
    (hx : ∀ ν, ((x - x₀) ν).val < m) (ν : ι) :
    ZMod.torusLift (x - (x₀ - 1)) ν = ((x - x₀) ν).val + 1 := by
  rw [show x - (x₀ - 1) = x - x₀ + 1 by abel, torusLift_add_one_apply_of_lt _ _ (by
    rw [ZMod.torusLift_apply]; have := hx ν; omega), ZMod.torusLift_apply]

/-- **The links touching the support of the profile lie in the frame region**
`x₀ - 1 + [0, m]^d`. -/
theorem torusLift_sub_sub_one_le_of_blockProfile {M m : ℕ} [NeZero M] (hm : 0 < m)
    (hmM : m + 2 ≤ M) {x₀ : ι → ZMod M} (l : LatticeLink (ι → ZMod M) ι)
    (hl : blockProfile M m x₀ l.site ≠ 0 ∨ blockProfile M m x₀ (l.site + Pi.single l.dir 1) ≠ 0)
    (ν : ι) : ZMod.torusLift (l.site - (x₀ - 1)) ν ≤ m := by
  rcases hl with h | h
  · rw [torusLift_sub_sub_one_apply hmM (val_sub_lt_of_blockProfile_ne_zero hm h)]
    have := val_sub_lt_of_blockProfile_ne_zero hm h ν
    omega
  · have hy := val_sub_lt_of_blockProfile_ne_zero hm h
    have e : l.site - (x₀ - 1) = (l.site + Pi.single l.dir 1 - x₀) + 1 - Pi.single l.dir 1 := by
      abel
    rw [e]
    by_cases hν : ν = l.dir
    · rw [hν]
      have h1 : 1 ≤ ZMod.torusLift (l.site + Pi.single l.dir 1 - x₀ + 1) l.dir := by
        rw [torusLift_add_one_apply_of_lt _ _ (by
          rw [ZMod.torusLift_apply]; have := hy l.dir; omega)]
        have := ZMod.torusLift_nonneg (l.site + Pi.single l.dir 1 - x₀) l.dir
        omega
      rw [torusLift_sub_single_apply_self _ _ h1, torusLift_add_one_apply_of_lt _ _ (by
        rw [ZMod.torusLift_apply]; have := hy l.dir; omega), ZMod.torusLift_apply]
      have := hy l.dir
      omega
    · rw [torusLift_sub_single_apply_of_ne _ hν, torusLift_add_one_apply_of_lt _ _ (by
        rw [ZMod.torusLift_apply]; have := hy ν; omega), ZMod.torusLift_apply]
      have := hy ν
      omega

end CellProfile

section CellInverse

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Finite κ]
  {L : ℕ} [NeZero L]

omit [Nonempty ι] in
/-- The profile of the cell `c_t` has sum `m^d` over the cell. -/
theorem sum_filter_blockProfile_towerCorner {N K : ℕ} [NeZero N] {t : ℕ} (ht : t ≤ K)
    (hmM : L ^ (K - t) ≤ towerSize L N K) (ct : ι → ZMod (towerSize L N t)) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct),
        blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) x =
      (L : ℝ) ^ (Fintype.card ι * (K - t)) := by
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  rw [Finset.sum_filter_of_ne fun x _ hx ↦ by
    by_contra h
    exact hx (blockProfile_towerCorner_eq_zero ht ct h),
    sum_blockProfile (pow_pos (NeZero.pos L) _) hmM]
  push_cast
  rw [← pow_mul, mul_comm]

/-- **The right inverse on one cell of `U_s`** (rs21 (4.5)): there is `κ₁ > 0` depending on `d`
and `L` only such that for `|s| Θ ‖t₀‖ L^{2K} ≤ κ₁` (and the volume and flux hypotheses), for every
cell `c_t` there are a gauge `u` (the affine frame of the cell) and a linear `S` with
`‖S v‖ ≤ 2 ‖v‖` such that, with `V = u · U_s` and `ψ` the profile of the cell,
`Q'_t(V) (ψ S v) (c_t) = v`; moreover the links touching the support of `ψ` are within
`d m |s| Θ ‖t₀‖` of `1`, and `V(x, μ) = V(x - e_μ, μ)` where `ψ ≠ 0`. `T w = Q'_t(V) (ψ w) (c_t)`
is within `ε = 2 d L (d + π/2 R²) |s| Θ ‖t₀‖ m² ≤ 1/2` of the identity: the kernel of `Q'`
(`exists_norm_towerGaugeAverage_gaugeTransform_curvatureBackground_sub_one_le`) and
`Q'_t(1)(ψ w) = w` (the block mean, `ψ` of mean one). -/
theorem exists_cellInverse_curvatureBackground (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) :
    ∃ κ₁ > 0, κ₁ ≤ 1 ∧ ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₁ → ∀ t ≤ K, ∀ ct : ι → ZMod (towerSize L N t),
      ∃ (u : (ι → ZMod (towerSize L N K)) → unitary A) (S : selfAdjoint A →ₗ[ℝ] selfAdjoint A),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) l.site ≠ 0 ∨
            blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct)
              (l.site + Pi.single l.dir 1) ≠ 0) →
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (curvatureBackground L N K t₀ θ c s) l : unitary A) : A) - 1‖ ≤
            Fintype.card ι * (L : ℝ) ^ (K - t) * (|s| * Θ * ‖t₀‖)) ∧
        (∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
          blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) x ≠ 0 →
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (curvatureBackground L N K t₀ θ c s) ⟨x, μ⟩ =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (curvatureBackground L N K t₀ θ c s) ⟨x - Pi.single μ 1, μ⟩) ∧
        (∀ v, towerGaugeAverage F (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u (curvatureBackground L N K t₀ θ c s)) t
            (fun x ↦ blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) x •
              S v) ct = v) ∧
        ∀ v, ‖((S v : selfAdjoint A) : A)‖ ≤ 2 * ‖(v : A)‖ := by
  classical
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  set C : ℝ := Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
    with hC
  set dL : ℝ := ((Fintype.card ι * L : ℕ) : ℝ) with hdL
  have hC0 : 0 ≤ C := by positivity
  have hdL0 : 0 ≤ dL := Nat.cast_nonneg _
  refine ⟨min (Real.pi / (2 * (loopFluxConst ι L + 1))) (min 1 (4 * dL * C + 1)⁻¹),
    lt_min (div_pos Real.pi_pos (by linarith [loopFluxConst_nonneg (ι := ι) L]))
      (lt_min one_pos (inv_pos.2 (by positivity))), (min_le_right _ _).trans (min_le_left _ _),
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ t ht ct ↦ ?_⟩
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hκπ := hκ.trans (min_le_left _ _)
  have hκε := (hκ.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨u, hE, hCst, -, hker⟩ :=
    exists_norm_towerGaugeAverage_gaugeTransform_curvatureBackground_sub_one_le (A := A) (c := c)
      hL hN hq hΘ hκπ hF ht ct
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
    (curvatureBackground L N K t₀ θ c s) with hV
  set ψ := blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) with hψ
  have hm : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  have hL1 : 1 ≤ L := NeZero.pos L
  have hmM : L ^ (K - t) + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ^ (K - t) ≤ L ^ K := Nat.pow_le_pow_right hL1 (Nat.sub_le K t)
    have h2 : 1 ≤ L ^ K := Nat.one_le_pow _ _ hL1
    have h3 : 4 ≤ N := by nlinarith
    nlinarith
  have hn0 : 0 < (L : ℝ) ^ (Fintype.card ι * (K - t)) := by positivity
  have hsum := sum_filter_blockProfile_towerCorner (L := L) (N := N) ht (by omega) ct
  -- the map `T w = Q'_t(V) (ψ w) (c_t)`
  set T : selfAdjoint A →ₗ[ℝ] selfAdjoint A := (LinearMap.proj ct).comp
    ((towerGaugeAverage F V t).comp (LinearMap.pi fun x ↦ ψ x • LinearMap.id)) with hTdef
  have hT (w : selfAdjoint A) : T w = towerGaugeAverage F V t (fun x ↦ ψ x • w) ct := rfl
  have hflat (w : selfAdjoint A) : towerGaugeAverage F 1 t (fun x ↦ ψ x • w) ct = w := by
    rw [towerGaugeAverage_one_apply hF ht, ← Finset.sum_smul, hsum, smul_smul,
      inv_mul_cancel₀ hn0.ne', one_smul]
  have hB0 : 0 ≤ |s| * Θ * ‖t₀‖ := by
    have hΘ0 : 0 ≤ Θ :=
      (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
    positivity
  have hm2 : ((L : ℝ) ^ (K - t)) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hL1)
      (Nat.sub_le K t)) 2
  set ε := 2 * dL * C * (|s| * Θ * ‖t₀‖) * ((L : ℝ) ^ (K - t)) ^ 2 with hεdef
  have hε : ε ≤ 1 / 2 := by
    have hβ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ (K - t)) ^ 2 ≤ (4 * dL * C + 1)⁻¹ :=
      (mul_le_mul_of_nonneg_left hm2 hB0).trans hκε
    have hpos : (0 : ℝ) < 4 * dL * C + 1 := by positivity
    have h1 : (|s| * Θ * ‖t₀‖ * ((L : ℝ) ^ (K - t)) ^ 2) * (4 * dL * C + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hβ hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have h0 : 0 ≤ |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ (K - t)) ^ 2 := by positivity
    simp only [hεdef]
    nlinarith
  have hTw (w : selfAdjoint A) : ‖T w - w‖ ≤ ε * ‖w‖ := by
    have h := hker (fun x ↦ ψ x • w)
    rw [hflat] at h
    have e : ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct),
        ‖((ψ x • w : selfAdjoint A) : A)‖ =
        (L : ℝ) ^ (Fintype.card ι * (K - t)) * ‖(w : A)‖ := by
      simp only [selfAdjoint.val_smul, norm_smul]
      rw [← Finset.sum_mul, ← hsum]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ Real.norm_of_nonneg (blockProfile_nonneg _ _ _)
    rw [e, ← mul_assoc ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹, inv_mul_cancel₀ hn0.ne',
      one_mul] at h
    rw [hT]
    exact h
  obtain ⟨S, hTS, hS⟩ := LinearMap.exists_comp_eq_id_of_norm_sub_le T hε hTw
  refine ⟨u, S, fun l hl ↦ hE l fun ν ↦ ?_, fun x μ hx ↦ hCst x μ (fun ν ↦ ?_) ?_, fun v ↦ ?_,
    fun v ↦ hS v⟩
  · exact_mod_cast torusLift_sub_sub_one_le_of_blockProfile hm hmM l hl ν
  · rw [torusLift_sub_sub_one_apply hmM (val_sub_lt_of_blockProfile_ne_zero hm hx)]
    have := val_sub_lt_of_blockProfile_ne_zero hm hx ν
    exact_mod_cast (by omega : ((x - towerCorner L N K t ct) ν).val + 1 ≤ L ^ (K - t))
  · rw [torusLift_sub_sub_one_apply hmM (val_sub_lt_of_blockProfile_ne_zero hm hx)]
    omega
  · have := LinearMap.congr_fun hTS v
    rwa [LinearMap.comp_apply, hT, LinearMap.id_apply] at this

/-- **The right inverse on one cell of a small-field background** (rs21 (4.5) at a general
background): there is `κ₁ > 0` depending on `d` and `L` only such that for every `U` whose
plaquettes of every level `j ≤ K` are within `(L²)^{K-j} B` of `1` with `B L^{2K} ≤ κ₁` (and the
volume hypothesis), for every cell `c_t` there are a gauge `u` (the axial frame of the cell,
`exists_norm_towerGaugeAverage_gaugeTransform_sub_one_le`) and a linear `S` with
`‖S v‖ ≤ 2 ‖v‖` such that, with `V = u · U` and `ψ` the profile of the cell,
`Q'_t(V) (ψ S v) (c_t) = v`; moreover the links touching the support of `ψ` are within
`d m (3 B)` of `1`. `T w = Q'_t(V) (ψ w) (c_t)` is within
`ε = 2 d L (d + π/2 R²) (3 B) m² ≤ 1/2` of the identity. -/
theorem exists_cellInverse_of_levelPlaquette (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) :
    ∃ κ₁ > 0, κ₁ ≤ 1 ∧ ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₁ → ∀ t ≤ K, ∀ ct : ι → ZMod (towerSize L N t),
      ∃ (u : (ι → ZMod (towerSize L N K)) → unitary A) (S : selfAdjoint A →ₗ[ℝ] selfAdjoint A),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) l.site ≠ 0 ∨
            blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct)
              (l.site + Pi.single l.dir 1) ≠ 0) →
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
            unitary A) : A) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ (K - t) * (3 * B)) ∧
        (∀ v, towerGaugeAverage F (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U) t
            (fun x ↦ blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) x •
              S v) ct = v) ∧
        ∀ v, ‖((S v : selfAdjoint A) : A)‖ ≤ 2 * ‖(v : A)‖ := by
  classical
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  set C : ℝ := Fintype.card ι + Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
    with hC
  set dL : ℝ := ((Fintype.card ι * L : ℕ) : ℝ) with hdL
  have hC0 : 0 ≤ C := by positivity
  have hdL0 : 0 ≤ dL := Nat.cast_nonneg _
  refine ⟨min 1 (3 * (4 * dL * C + 1))⁻¹, lt_min one_pos (inv_pos.2 (by positivity)),
    min_le_left _ _, fun N K _ hN U B hB0 hpl hκ t ht ct ↦ ?_⟩
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have hκε := hκ.trans (min_le_right _ _)
  obtain ⟨u, hE, -, hker⟩ :=
    exists_norm_towerGaugeAverage_gaugeTransform_sub_one_le (A := A) hL hN U hB0 hpl hF ht ct
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hV
  set ψ := blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) with hψ
  have hm : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  have hL1 : 1 ≤ L := NeZero.pos L
  have hmM : L ^ (K - t) + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ^ (K - t) ≤ L ^ K := Nat.pow_le_pow_right hL1 (Nat.sub_le K t)
    have h2 : 1 ≤ L ^ K := Nat.one_le_pow _ _ hL1
    have h3 : 4 ≤ N := by nlinarith
    nlinarith
  have hn0 : 0 < (L : ℝ) ^ (Fintype.card ι * (K - t)) := by positivity
  have hsum := sum_filter_blockProfile_towerCorner (L := L) (N := N) ht (by omega) ct
  -- the map `T w = Q'_t(V) (ψ w) (c_t)`
  set T : selfAdjoint A →ₗ[ℝ] selfAdjoint A := (LinearMap.proj ct).comp
    ((towerGaugeAverage F V t).comp (LinearMap.pi fun x ↦ ψ x • LinearMap.id)) with hTdef
  have hT (w : selfAdjoint A) : T w = towerGaugeAverage F V t (fun x ↦ ψ x • w) ct := rfl
  have hflat (w : selfAdjoint A) : towerGaugeAverage F 1 t (fun x ↦ ψ x • w) ct = w := by
    rw [towerGaugeAverage_one_apply hF ht, ← Finset.sum_smul, hsum, smul_smul,
      inv_mul_cancel₀ hn0.ne', one_smul]
  have hm2 : ((L : ℝ) ^ (K - t)) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hL1)
      (Nat.sub_le K t)) 2
  set ε := 2 * dL * C * (3 * B) * ((L : ℝ) ^ (K - t)) ^ 2 with hεdef
  have hε : ε ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < 4 * dL * C + 1 := by positivity
    have hβ : 3 * B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ (4 * dL * C + 1)⁻¹ := by
      have h1 : B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ (3 * (4 * dL * C + 1))⁻¹ :=
        (mul_le_mul_of_nonneg_left hm2 hB0).trans hκε
      rw [mul_inv, ← div_eq_inv_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)] at h1
      linarith
    have h1 : (3 * B * ((L : ℝ) ^ (K - t)) ^ 2) * (4 * dL * C + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hβ hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have h0 : 0 ≤ 3 * B * ((L : ℝ) ^ (K - t)) ^ 2 := by positivity
    simp only [hεdef]
    nlinarith
  have hTw (w : selfAdjoint A) : ‖T w - w‖ ≤ ε * ‖w‖ := by
    have h := hker (fun x ↦ ψ x • w)
    rw [hflat] at h
    have e : ∑ x ∈ Finset.univ.filter (fun x ↦ towerIndex L N K t x = ct),
        ‖((ψ x • w : selfAdjoint A) : A)‖ =
        (L : ℝ) ^ (Fintype.card ι * (K - t)) * ‖(w : A)‖ := by
      simp only [selfAdjoint.val_smul, norm_smul]
      rw [← Finset.sum_mul, ← hsum]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ Real.norm_of_nonneg (blockProfile_nonneg _ _ _)
    rw [e, ← mul_assoc ((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹, inv_mul_cancel₀ hn0.ne',
      one_mul] at h
    rw [hT]
    exact h
  obtain ⟨S, hTS, hS⟩ := LinearMap.exists_comp_eq_id_of_norm_sub_le T hε hTw
  refine ⟨u, S, fun l hl ↦ hE l fun ν ↦ ?_, fun v ↦ ?_, fun v ↦ hS v⟩
  · exact_mod_cast torusLift_sub_sub_one_le_of_blockProfile hm hmM l hl ν
  · have := LinearMap.congr_fun hTS v
    rwa [LinearMap.comp_apply, hT, LinearMap.id_apply] at this

end CellInverse

/-- **A sum with at most `k` nonzero terms**: `‖∑_i a_i‖² ≤ k ∑_i ‖a_i‖²` if `a` vanishes off a
set of at most `k` indices. -/
theorem norm_sum_sq_le_of_support {α E : Type*} [NormedAddCommGroup E] [Fintype α] (a : α → E)
    (S : Finset α) (hS : ∀ i ∉ S, a i = 0) {k : ℕ} (hk : S.card ≤ k) :
    ‖∑ i, a i‖ ^ 2 ≤ k * ∑ i, ‖a i‖ ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hS i hi]
  calc ‖∑ i ∈ S, a i‖ ^ 2 ≤ (∑ i ∈ S, ‖a i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ S.card * ∑ i ∈ S, ‖a i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ k * ∑ i, ‖a i‖ ^ 2 := by
        have hk' : (S.card : ℝ) ≤ k := by exact_mod_cast hk
        have h1 : ∑ i ∈ S, ‖a i‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ sq_nonneg _
        have h0 : 0 ≤ ∑ i ∈ S, ‖a i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

section Counting

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- The cells next to a site: its own and those of its `2 d` neighbours. -/
noncomputable def nearCells (t : ℕ) (x : ι → ZMod (towerSize L N K)) :
    Finset (ι → ZMod (towerSize L N t)) :=
  insert (towerIndex L N K t x) (Finset.univ.image fun p : ι × Bool ↦
    towerIndex L N K t (if p.2 then x + Pi.single p.1 1 else x - Pi.single p.1 1))

omit [NeZero L] [NeZero N] in
theorem card_nearCells_le (t : ℕ) (x : ι → ZMod (towerSize L N K)) :
    (nearCells (L := L) (N := N) t x).card ≤ 2 * Fintype.card ι + 1 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := (Finset.univ : Finset (ι × Bool))) (f := fun p ↦
    towerIndex L N K t (if p.2 then x + Pi.single p.1 1 else x - Pi.single p.1 1))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at this
  omega

/-- **At most `(2 d + 1) m^d` sites are next to a cell.** -/
theorem sum_ite_mem_nearCells_le {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) {c : ℝ}
    (hc : 0 ≤ c) :
    ∑ x : ι → ZMod (towerSize L N K),
        (if ct ∈ nearCells (L := L) (N := N) (K := K) t x then c else 0) ≤
      (2 * Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι * (K - t)) * c := by
  classical
  have hpt (x : ι → ZMod (towerSize L N K)) : (if ct ∈ nearCells (L := L) (N := N) t x then c
      else 0) ≤ (if towerIndex L N K t (x + 0) = ct then c else 0) + ∑ p : ι × Bool,
        (if towerIndex L N K t (x + (if p.2 then Pi.single p.1 1 else -Pi.single p.1 1)) = ct
          then c else 0) := by
    have h0 : ∀ p : ι × Bool, 0 ≤ (if towerIndex L N K t
        (x + (if p.2 then Pi.single p.1 1 else -Pi.single p.1 1)) = ct then c else 0) :=
      fun p ↦ by split_ifs <;> simp [hc]
    have hsum0 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ h0 p
    have hfirst : 0 ≤ (if towerIndex L N K t (x + 0) = ct then c else 0) := by
      split_ifs <;> simp [hc]
    by_cases h : ct ∈ nearCells (L := L) (N := N) t x
    · simp only [h, ↓reduceIte]
      by_cases h' : towerIndex L N K t (x + 0) = ct
      · simp only [h', ↓reduceIte]
        linarith
      · rw [nearCells, Finset.mem_insert, Finset.mem_image] at h
        rcases h with h | ⟨p, -, hp⟩
        · exact absurd (by rw [add_zero]; exact h.symm) h'
        · have hp' : towerIndex L N K t
              (x + (if p.2 then Pi.single p.1 1 else -Pi.single p.1 1)) = ct := by
            rw [← hp]
            split_ifs <;> simp [sub_eq_add_neg]
          have := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) ↦ h0 q) (Finset.mem_univ p)
          simp only [hp', ↓reduceIte] at this
          linarith
    · simp only [h, ↓reduceIte]
      linarith
  refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm, sum_ite_towerIndex_add_eq ht]
  simp only [sum_ite_towerIndex_add_eq ht, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- **At most `2 d m^d` links touch a cell.** -/
theorem sum_ite_link_towerIndex_le {t : ℕ} (ht : t ≤ K) (ct : ι → ZMod (towerSize L N t)) {c : ℝ}
    (hc : 0 ≤ c) :
    ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, (if towerIndex L N K t l.site = ct ∨
        towerIndex L N K t (l.site + Pi.single l.dir 1) = ct then c else 0) ≤
      2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * (K - t)) * c := by
  classical
  have hpt (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : (if towerIndex L N K t l.site = ct ∨
      towerIndex L N K t (l.site + Pi.single l.dir 1) = ct then c else 0) ≤
      (if towerIndex L N K t (l.site + 0) = ct then c else 0) +
        (if towerIndex L N K t (l.site + Pi.single l.dir 1) = ct then c else 0) := by
    rw [add_zero]
    split_ifs <;> simp_all
  refine (Finset.sum_le_sum fun l _ ↦ hpt l).trans (le_of_eq ?_)
  have e (y : ι → ι → ZMod (towerSize L N K)) :
      ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (if towerIndex L N K t (l.site + y l.dir) = ct then c else 0) =
      ∑ μ : ι, ∑ x : ι → ZMod (towerSize L N K),
        (if towerIndex L N K t (x + y μ) = ct then c else 0) :=
    ((Fintype.sum_equiv LatticeLink.equivProd _
      (fun p ↦ if towerIndex L N K t (p.1 + y p.2) = ct then c else 0) fun l ↦ rfl).trans
        (Fintype.sum_prod_type _)).trans Finset.sum_comm
  rw [Finset.sum_add_distrib, e (fun _ ↦ 0), e (fun μ ↦ Pi.single μ 1)]
  simp only [sum_ite_towerIndex_add_eq ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Counting

/-! ### The right inverse at `U_s` -/

section RightInverse

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] in
theorem unitaryConjLinear_unitaryConjLinear_inv (u : unitary A) (w : selfAdjoint A) :
    selfAdjoint.unitaryConjLinear u (selfAdjoint.unitaryConjLinear u⁻¹ w) = w := by
  rw [← LinearMap.comp_apply, ← selfAdjoint.unitaryConjLinear_mul, mul_inv_cancel,
    selfAdjoint.unitaryConjLinear_one, LinearMap.id_apply]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] in
theorem unitaryConjLinear_inv_unitaryConjLinear (u : unitary A) (w : selfAdjoint A) :
    selfAdjoint.unitaryConjLinear u⁻¹ (selfAdjoint.unitaryConjLinear u w) = w := by
  rw [← LinearMap.comp_apply, ← selfAdjoint.unitaryConjLinear_mul, inv_mul_cancel,
    selfAdjoint.unitaryConjLinear_one, LinearMap.id_apply]

/-- **The right inverse of the average of gauge functions from cell inverses** (rs21 (4.5)–(4.7),
operator form, frame-abstract): for a level `t ≤ K`, `m = L^{K-t}`, `4 ≤ N`, `B ≥ 0` with
`B m² ≤ 1`, and for every cell `c_t` a gauge `u_c` and a linear `S_c` with `‖S_c v‖ ≤ 2 ‖v‖`,
`Q'_t(u_c · U) (ψ_c S_c v) (c_t) = v` (`ψ_c` the profile of the cell) and the links of `u_c · U`
touching the support of `ψ_c` within `d m B` of `1`, the map
`J v = ∑_c ψ_c Ad(u_c)⁻¹ S_c Ad(u_{c,t}) v(c)` satisfies `Q'_t(U) J = 1`,
`|J v|² ≤ J₀ m^d |v|²` and `|D J v|² ≤ J₁ m^{-2} m^d |v|²` in the coordinates of a
trace-orthonormal basis `b`; if moreover every frame is a Landau frame on the support of its
profile (`V(x, μ) = V(x - e_μ, μ)` there), then `|D^* D J v|² ≤ J₂ m^{-4} m^d |v|²`. The
constants are those of `exists_rightInverse_towerGaugeAverage_curvatureBackground`. -/
theorem exists_rightInverse_towerGaugeAverage_of_cellInverse (hL : 2 ≤ L) {N K : ℕ} [NeZero N]
    {τ : A →L[ℝ] ℝ} {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t : ℕ} (ht : t ≤ K)
    (hN : 4 ≤ N) {B : ℝ} (hB0 : 0 ≤ B) (hBm : B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ 1)
    (u : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → unitary A)
    (S : (ι → ZMod (towerSize L N t)) → selfAdjoint A →ₗ[ℝ] selfAdjoint A)
    (hδ : ∀ ct, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) l.site ≠ 0 ∨
        blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct)
          (l.site + Pi.single l.dir 1) ≠ 0) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u ct) U l :
        unitary A) : A) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ (K - t) * B)
    (hTS : ∀ ct v, towerGaugeAverage F (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (u ct) U) t
        (fun x ↦ blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) x •
          S ct v) ct = v)
    (hS : ∀ ct v, ‖((S ct v : selfAdjoint A) : A)‖ ≤ 2 * ‖(v : A)‖) :
    ∃ J : ((ι → ZMod (towerSize L N t)) → selfAdjoint A) →ₗ[ℝ]
        ((ι → ZMod (towerSize L N K)) → selfAdjoint A),
      (towerGaugeAverage F U t) ∘ₗ J = LinearMap.id ∧
      (∀ v, ∑ x, b.equivFun (J v x) ⬝ᵥ b.equivFun (J v x) ≤
        16 ^ Fintype.card ι * 4 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
          (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z)) ∧
      (∀ v, ∑ l, b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ≤
        16 * Fintype.card ι * 16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * ‖τ‖ *
          (∑ a, ‖(b a : A)‖ ^ 2) / ((L : ℝ) ^ (K - t)) ^ 2 *
          (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z)) ∧
      ((∀ ct, ∀ (x : ι → ZMod (towerSize L N K)) (μ : ι),
          blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) x ≠ 0 →
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u ct) U ⟨x, μ⟩ =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u ct) U
              ⟨x - Pi.single μ 1, μ⟩) →
        ∀ v, ∑ x, b.equivFun (⟨backgroundDivergence (Pi.single · 1) U
            (gaugeDirection (Pi.single · 1) U (J v)) x,
            isSelfAdjoint_backgroundDivergence _ _ _ x⟩ : selfAdjoint A) ⬝ᵥ
          b.equivFun (⟨backgroundDivergence (Pi.single · 1) U
            (gaugeDirection (Pi.single · 1) U (J v)) x,
            isSelfAdjoint_backgroundDivergence _ _ _ x⟩ : selfAdjoint A) ≤
          4 * (2 * Fintype.card ι + 1) ^ 2 * Fintype.card ι ^ 2 * 16 ^ Fintype.card ι *
            (64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) ^ 2 * ‖τ‖ *
            (∑ a, ‖(b a : A)‖ ^ 2) / ((L : ℝ) ^ (K - t)) ^ 4 *
            (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z)) := by
  classical
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  set ψ : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → ℝ := fun ct ↦
    blockProfile (towerSize L N K) (L ^ (K - t)) (towerCorner L N K t ct) with hψ
  set ug : (ι → ZMod (towerSize L N t)) → unitary A := fun ct ↦ levelGaugeN A L N K (u ct) t ct
    with hug
  set Jc : (ι → ZMod (towerSize L N t)) → (((ι → ZMod (towerSize L N t)) → selfAdjoint A) →ₗ[ℝ]
      ((ι → ZMod (towerSize L N K)) → selfAdjoint A)) := fun ct ↦ LinearMap.pi fun x ↦
    ψ ct x • ((selfAdjoint.unitaryConjLinear (u ct x)⁻¹).comp ((S ct).comp
      ((selfAdjoint.unitaryConjLinear (ug ct)).comp (LinearMap.proj ct)))) with hJc
  have hJc (ct) (v : (ι → ZMod (towerSize L N t)) → selfAdjoint A) (x) :
      Jc ct v x = ψ ct x • selfAdjoint.unitaryConjLinear (u ct x)⁻¹
        (S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct))) := rfl
  -- the cell parts vanish off their cells
  have hoff (ct) (v : (ι → ZMod (towerSize L N t)) → selfAdjoint A) (x)
      (hx : towerIndex L N K t x ≠ ct) : Jc ct v x = 0 := by
    rw [hJc, show ψ ct x = 0 from blockProfile_towerCorner_eq_zero ht ct hx, zero_smul]
  -- shared facts
  have hAdn (w : unitary A) (y : selfAdjoint A) :
      ‖((selfAdjoint.unitaryConjLinear w y : selfAdjoint A) : A)‖ = ‖(y : A)‖ := by
    rw [selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
  have hm : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  have hL1 : 1 ≤ L := NeZero.pos L
  have hmM : L ^ (K - t) + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ^ (K - t) ≤ L ^ K := Nat.pow_le_pow_right hL1 (Nat.sub_le K t)
    have h2 : 1 ≤ L ^ K := Nat.one_le_pow _ _ hL1
    have h3 : 4 ≤ N := hN
    nlinarith
  have hm0 : (0 : ℝ) < (L : ℝ) ^ (K - t) := by positivity
  have hδ0 : 0 ≤ Fintype.card ι * (L : ℝ) ^ (K - t) * B := by positivity
  have hδm : Fintype.card ι * (L : ℝ) ^ (K - t) * B ≤
      Fintype.card ι / (L : ℝ) ^ (K - t) := by
    rw [le_div_iff₀ hm0]
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith
  have hframe (ct) (v : (ι → ZMod (towerSize L N t)) → selfAdjoint A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      (gaugeDirection (Pi.single · 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (u ct) U)
        (fun x ↦ ψ ct x • S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct))) l : A) =
        unitaryConj (u ct l.site) (gaugeDirection (Pi.single · 1) U (Jc ct v) l) :=
    coe_gaugeDirection_gaugeTransform (Pi.single · 1) (u ct) U (fun x ↦ by
      rw [hJc, selfAdjoint.val_smul, selfAdjoint.val_smul, map_smul,
        selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply]
      congr 1
      have := unitaryConj_inv_unitaryConj (u ct x)⁻¹
        ((S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct)) : selfAdjoint A) : A)
      rw [inv_inv] at this
      exact this.symm) l
  have hw (ct) (v : (ι → ZMod (towerSize L N t)) → selfAdjoint A) :
      ‖((S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct)) : selfAdjoint A) : A)‖ ≤
        2 * ‖(v ct : A)‖ := (hS ct _).trans (by rw [hAdn])
  refine ⟨∑ ct, Jc ct, ?_, fun v ↦ ?_, fun v ↦ ?_, fun hC v ↦ ?_⟩
  · -- `Q'_t J = 1`
    refine LinearMap.ext fun v ↦ funext fun c₀ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, map_sum,
      Finset.sum_apply, Finset.sum_eq_single c₀ (fun ct _ hct ↦
        towerGaugeAverage_apply_eq_zero_of_cell hF U ht c₀ fun x hx ↦
          hoff ct v x (by rw [hx]; exact fun h ↦ hct h.symm))
        (fun h ↦ absurd (Finset.mem_univ c₀) h)]
    have hcov := towerGaugeAverage_gaugeTransform F (u c₀) U ht (Jc c₀ v) c₀
    have hAd : (fun x ↦ selfAdjoint.unitaryConjLinear (u c₀ x) (Jc c₀ v x)) =
        fun x ↦ ψ c₀ x • S c₀ (selfAdjoint.unitaryConjLinear (ug c₀) (v c₀)) := by
      funext x
      rw [hJc, map_smul, unitaryConjLinear_unitaryConjLinear_inv]
    rw [hAd, hTS c₀] at hcov
    have := congrArg (selfAdjoint.unitaryConjLinear (ug c₀)⁻¹) hcov
    rwa [unitaryConjLinear_inv_unitaryConjLinear, unitaryConjLinear_inv_unitaryConjLinear,
      eq_comm] at this
  · -- `|J v|² ≤ J₀ m^d |v|²`
    have hJx (x) : (∑ ct, Jc ct) v x = Jc (towerIndex L N K t x) v x := by
      rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single (towerIndex L N K t x)
        (fun ct _ hct ↦ hoff ct v x fun h ↦ hct h.symm) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hpt (ct) (x) : b.equivFun (Jc ct v x) ⬝ᵥ b.equivFun (Jc ct v x) ≤
        16 ^ Fintype.card ι * 4 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
          (b.equivFun (v ct) ⬝ᵥ b.equivFun (v ct)) := by
      refine (dotProduct_equivFun_le_norm_sq b hb _).trans ?_
      have hn : ‖((Jc ct v x : selfAdjoint A) : A)‖ ≤ 4 ^ Fintype.card ι * (2 * ‖(v ct : A)‖) := by
        rw [hJc, selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg (blockProfile_nonneg _ _ _),
          hAdn]
        refine mul_le_mul (blockProfile_le (pow_pos (NeZero.pos L) _) _ _) ((hS ct _).trans ?_)
          (norm_nonneg _) (by positivity)
        rw [hAdn]
      have hv := norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (v ct)
      have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hα := norm_nonneg τ
      calc ‖τ‖ * ‖((Jc ct v x : selfAdjoint A) : A)‖ ^ 2
          ≤ ‖τ‖ * (4 ^ Fintype.card ι * (2 * ‖(v ct : A)‖)) ^ 2 :=
            mul_le_mul_of_nonneg_left hn2 hα
        _ = 16 ^ Fintype.card ι * 4 * ‖τ‖ * ‖(v ct : A)‖ ^ 2 := by
            rw [show (16 : ℝ) ^ Fintype.card ι = (4 ^ Fintype.card ι) ^ 2 by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num]
            ring
        _ ≤ _ := by
            rw [mul_assoc (16 ^ Fintype.card ι * 4 * ‖τ‖)]
            exact mul_le_mul_of_nonneg_left hv (by positivity)
    calc ∑ x, b.equivFun ((∑ ct, Jc ct) v x) ⬝ᵥ b.equivFun ((∑ ct, Jc ct) v x)
        = ∑ ct : ι → ZMod (towerSize L N t), ∑ x ∈ Finset.univ.filter
            (fun x ↦ towerIndex L N K t x = ct),
            b.equivFun (Jc ct v x) ⬝ᵥ b.equivFun (Jc ct v x) := by
          rw [← Finset.sum_fiberwise Finset.univ (towerIndex L N K t)]
          refine Finset.sum_congr rfl fun ct _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hJx, (Finset.mem_filter.1 hx).2]
      _ ≤ ∑ ct : ι → ZMod (towerSize L N t), ∑ _x ∈ Finset.univ.filter
            (fun x ↦ towerIndex L N K t x = ct),
            16 ^ Fintype.card ι * 4 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
              (b.equivFun (v ct) ⬝ᵥ b.equivFun (v ct)) :=
          Finset.sum_le_sum fun ct _ ↦ Finset.sum_le_sum fun x _ ↦ hpt ct x
      _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, card_filter_towerIndex_eq ht,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ct _ ↦ by ring
  · -- `|D J v|² ≤ J₁ m^{-2} m^d |v|²`
    have hDsum (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        ((gaugeDirection (Pi.single · 1) U ((∑ ct, Jc ct) v) l : selfAdjoint A) : A) =
          ∑ ct, (gaugeDirection (Pi.single · 1) U (Jc ct v) l : A) := by
      rw [LinearMap.sum_apply, map_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
    have hD0 (ct) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
        (h : ¬ (towerIndex L N K t l.site = ct ∨
          towerIndex L N K t (l.site + Pi.single l.dir 1) = ct)) :
        (gaugeDirection (Pi.single · 1) U (Jc ct v) l : A) = 0 := by
      rw [not_or] at h
      have h1 : ψ ct l.site = 0 := blockProfile_towerCorner_eq_zero ht ct h.1
      have h2 : ψ ct (l.site + Pi.single l.dir 1) = 0 := blockProfile_towerCorner_eq_zero ht ct h.2
      have hz := hframe ct v l
      rw [coe_gaugeDirection_smul_const, show l.target (Pi.single · 1) =
        l.site + Pi.single l.dir 1 from rfl, h1, h2, zero_smul, zero_smul, sub_zero] at hz
      have := congrArg norm hz
      rw [norm_zero, norm_unitaryConj_apply] at this
      exact norm_eq_zero.1 this.symm
    have hDc (ct) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        ‖(gaugeDirection (Pi.single · 1) U (Jc ct v) l : A)‖ ^ 2 ≤
          (if towerIndex L N K t l.site = ct ∨
              towerIndex L N K t (l.site + Pi.single l.dir 1) = ct then
            16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * 4 / ((L : ℝ) ^ (K - t)) ^ 2 *
              ‖(v ct : A)‖ ^ 2 else 0) := by
      split_ifs with h
      · have hn : ‖(gaugeDirection (Pi.single · 1) U (Jc ct v) l : A)‖ =
            ‖(gaugeDirection (Pi.single · 1) (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) (u ct) U)
              (fun x ↦ ψ ct x • S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct))) l : A)‖ := by
          rw [hframe, norm_unitaryConj_apply]
        have hb1 := norm_gaugeDirection_blockProfile_smul_le hm hmM (towerCorner L N K t ct)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u ct) U) hδ0
          (hδ ct) (S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct))) l
        have h8 : 8 / (L : ℝ) ^ (K - t) +
            2 * (Fintype.card ι * (L : ℝ) ^ (K - t) * B) ≤
            (8 + 2 * Fintype.card ι) / (L : ℝ) ^ (K - t) := by
          rw [add_div, mul_div_assoc]
          linarith
        have hb2 : ‖(gaugeDirection (Pi.single · 1) U (Jc ct v) l : A)‖ ≤
            4 ^ Fintype.card ι * ((8 + 2 * Fintype.card ι) / (L : ℝ) ^ (K - t)) *
              (2 * ‖(v ct : A)‖) := by
          rw [hn]
          refine hb1.trans ?_
          have h8' : 8 / ((L ^ (K - t) : ℕ) : ℝ) +
              2 * (Fintype.card ι * (L : ℝ) ^ (K - t) * B) ≤
              (8 + 2 * Fintype.card ι) / (L : ℝ) ^ (K - t) := by
            push_cast
            exact h8
          exact mul_le_mul (mul_le_mul_of_nonneg_left h8' (by positivity)) (hw ct v)
            (norm_nonneg _) (by positivity)
        calc _ ≤ (4 ^ Fintype.card ι * ((8 + 2 * Fintype.card ι) / (L : ℝ) ^ (K - t)) *
              (2 * ‖(v ct : A)‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb2 2
          _ = _ := by
              rw [show (16 : ℝ) ^ Fintype.card ι = (4 ^ Fintype.card ι) ^ 2 by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num]
              field_simp
              ring
      · rw [hD0 ct l h, norm_zero]
        norm_num
    have hγ := fun ct ↦ norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (v ct)
    have hc0 : 0 ≤ 16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * 4 /
        ((L : ℝ) ^ (K - t)) ^ 2 := by positivity
    calc ∑ l, b.equivFun (gaugeDirection (Pi.single · 1) U ((∑ ct, Jc ct) v) l) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U ((∑ ct, Jc ct) v) l)
        ≤ ∑ l, ‖τ‖ * ‖((gaugeDirection (Pi.single · 1) U ((∑ ct, Jc ct) v) l :
            selfAdjoint A) : A)‖ ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ dotProduct_equivFun_le_norm_sq b hb _
      _ ≤ ∑ l, ‖τ‖ * (2 * ∑ ct, ‖(gaugeDirection (Pi.single · 1) U (Jc ct v) l : A)‖ ^ 2) := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg τ)
          rw [hDsum]
          have := norm_sum_sq_le_of_support
            (fun ct ↦ (gaugeDirection (Pi.single · 1) U (Jc ct v) l : A))
            {towerIndex L N K t l.site, towerIndex L N K t (l.site + Pi.single l.dir 1)}
            (fun ct hct ↦ hD0 ct l fun h ↦ hct (by
              rcases h with h | h <;> simp [h])) (Finset.card_le_two)
          exact_mod_cast this
      _ ≤ ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, ‖τ‖ * (2 * ∑ ct,
            (if towerIndex L N K t l.site = ct ∨
              towerIndex L N K t (l.site + Pi.single l.dir 1) = ct then
            16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * 4 / ((L : ℝ) ^ (K - t)) ^ 2 *
              ‖(v ct : A)‖ ^ 2 else 0)) := by
          gcongr with l _ ct _
          exact hDc ct l
      _ = 2 * ‖τ‖ * ∑ ct, ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (if towerIndex L N K t l.site = ct ∨
              towerIndex L N K t (l.site + Pi.single l.dir 1) = ct then
            16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * 4 / ((L : ℝ) ^ (K - t)) ^ 2 *
              ‖(v ct : A)‖ ^ 2 else 0) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun ct _ ↦
            Finset.sum_congr rfl fun l _ ↦ by ring)
      _ ≤ 2 * ‖τ‖ * ∑ ct, 2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * (K - t)) *
            (16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * 4 / ((L : ℝ) ^ (K - t)) ^ 2 *
              ((∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun (v ct) ⬝ᵥ b.equivFun (v ct)))) := by
          gcongr with ct _
          refine (sum_ite_link_towerIndex_le ht ct (by positivity)).trans ?_
          gcongr
          exact hγ ct
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ct _ ↦ by ring
  · -- `|D^* D J v|² ≤ J₂ m^{-4} m^d |v|²`
    have hLsum (x : ι → ZMod (towerSize L N K)) :
        backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U
          ((∑ ct, Jc ct) v)) x =
        ∑ ct, backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U
          (Jc ct v)) x := by
      rw [LinearMap.sum_apply, map_sum, backgroundDivergence_sum]
    have hframeL (ct) (x : ι → ZMod (towerSize L N K)) :
        backgroundDivergence (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (u ct) U) (gaugeDirection (Pi.single · 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u ct) U)
            (fun x ↦ ψ ct x • S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct)))) x =
        unitaryConj (u ct x) (backgroundDivergence (Pi.single · 1) U
          (gaugeDirection (Pi.single · 1) U (Jc ct v)) x) :=
      backgroundDivergence_gaugeTransform (Pi.single · 1) (u ct) U (hframe ct v) x
    have hL0 (ct) (x : ι → ZMod (towerSize L N K)) (h : ct ∉ nearCells (L := L) (N := N) t x) :
        backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U (Jc ct v)) x =
          0 := by
      have hz := congrArg Neg.neg (hframeL ct x)
      rw [backgroundDivergence_gaugeDirection_smul_const] at hz
      have hx0 : ψ ct x = 0 := blockProfile_towerCorner_eq_zero ht ct fun h' ↦
        h (by rw [nearCells, Finset.mem_insert]; exact Or.inl h'.symm)
      have hp (μ : ι) : ψ ct (x + Pi.single μ 1) = 0 :=
        blockProfile_towerCorner_eq_zero ht ct fun h' ↦ h (by
          rw [nearCells, Finset.mem_insert, Finset.mem_image]
          exact Or.inr ⟨(μ, true), Finset.mem_univ _, by simpa using h'⟩)
      have hn (μ : ι) : ψ ct (x - Pi.single μ 1) = 0 :=
        blockProfile_towerCorner_eq_zero ht ct fun h' ↦ h (by
          rw [nearCells, Finset.mem_insert, Finset.mem_image]
          exact Or.inr ⟨(μ, false), Finset.mem_univ _, by simpa using h'⟩)
      simp only [hx0, hp, hn, mul_zero, zero_smul, sub_zero, Finset.sum_const_zero] at hz
      have := congrArg norm hz
      rw [norm_zero, norm_neg, norm_unitaryConj_apply] at this
      exact norm_eq_zero.1 this.symm
    have hLc (ct) (x : ι → ZMod (towerSize L N K)) :
        ‖backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U (Jc ct v)) x‖ ^ 2
          ≤ (if ct ∈ nearCells (L := L) (N := N) t x then
            Fintype.card ι ^ 2 * 16 ^ Fintype.card ι *
              (64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) ^ 2 * 4 /
                ((L : ℝ) ^ (K - t)) ^ 4 * ‖(v ct : A)‖ ^ 2 else 0) := by
      split_ifs with h
      · have hn : ‖backgroundDivergence (Pi.single · 1) U
            (gaugeDirection (Pi.single · 1) U (Jc ct v)) x‖ =
            ‖backgroundDivergence (Pi.single · 1) (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) (u ct) U) (gaugeDirection (Pi.single · 1)
                (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u ct) U)
                (fun x ↦ ψ ct x • S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct)))) x‖ := by
          rw [hframeL, norm_unitaryConj_apply]
        have hb1 := norm_backgroundDivergence_gaugeDirection_blockProfile_smul_le hm hmM
          (towerCorner L N K t ct)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u ct) U) hδ0
          (hδ ct) (hC ct) (S ct (selfAdjoint.unitaryConjLinear (ug ct) (v ct))) x
        have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        have h64 : 64 / ((L ^ (K - t) : ℕ) : ℝ) ^ 2 +
            32 * (Fintype.card ι * (L : ℝ) ^ (K - t) * B) /
              ((L ^ (K - t) : ℕ) : ℝ) +
            4 * (Fintype.card ι * (L : ℝ) ^ (K - t) * B) ^ 2 ≤
            (64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) / ((L : ℝ) ^ (K - t)) ^ 2 := by
          push_cast
          have e1 : 32 * (Fintype.card ι * (L : ℝ) ^ (K - t) * B) /
              (L : ℝ) ^ (K - t) ≤ 32 * Fintype.card ι / ((L : ℝ) ^ (K - t)) ^ 2 := by
            rw [div_le_div_iff₀ hm0 (by positivity)]
            have := mul_le_mul_of_nonneg_right hδm (by positivity :
              (0 : ℝ) ≤ 32 * ((L : ℝ) ^ (K - t)) ^ 2)
            rw [div_mul_eq_mul_div, le_div_iff₀ hm0] at this
            nlinarith
          have e2 : 4 * (Fintype.card ι * (L : ℝ) ^ (K - t) * B) ^ 2 ≤
              4 * Fintype.card ι ^ 2 / ((L : ℝ) ^ (K - t)) ^ 2 := by
            have := pow_le_pow_left₀ hδ0 hδm 2
            rw [div_pow] at this
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left this (by norm_num)
          rw [add_div, add_div]
          linarith
        have hb2 : ‖backgroundDivergence (Pi.single · 1) U
            (gaugeDirection (Pi.single · 1) U (Jc ct v)) x‖ ≤
            Fintype.card ι * 4 ^ Fintype.card ι *
              ((64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) / ((L : ℝ) ^ (K - t)) ^ 2) *
              (2 * ‖(v ct : A)‖) := by
          rw [hn]
          refine hb1.trans ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left h64 (by positivity)) (hw ct v)
            (norm_nonneg _) (by positivity)
        calc _ ≤ (Fintype.card ι * 4 ^ Fintype.card ι *
              ((64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) / ((L : ℝ) ^ (K - t)) ^ 2) *
              (2 * ‖(v ct : A)‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb2 2
          _ = _ := by
              rw [show (16 : ℝ) ^ Fintype.card ι = (4 ^ Fintype.card ι) ^ 2 by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num]
              field_simp
              ring
      · rw [hL0 ct x h, norm_zero]
        norm_num
    have hγ := fun ct ↦ norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (v ct)
    calc ∑ x, b.equivFun (⟨backgroundDivergence (Pi.single · 1) U (gaugeDirection
            (Pi.single · 1) U ((∑ ct, Jc ct) v)) x,
            isSelfAdjoint_backgroundDivergence _ _ _ x⟩ : selfAdjoint A) ⬝ᵥ
          b.equivFun (⟨backgroundDivergence (Pi.single · 1) U (gaugeDirection
            (Pi.single · 1) U ((∑ ct, Jc ct) v)) x,
            isSelfAdjoint_backgroundDivergence _ _ _ x⟩ : selfAdjoint A)
        ≤ ∑ x, ‖τ‖ * ‖backgroundDivergence (Pi.single · 1) U (gaugeDirection
            (Pi.single · 1) U ((∑ ct, Jc ct) v)) x‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ dotProduct_equivFun_le_norm_sq b hb _
      _ ≤ ∑ x : ι → ZMod (towerSize L N K), ‖τ‖ * ((2 * Fintype.card ι + 1 : ℕ) *
            ∑ ct, ‖backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U
              (Jc ct v)) x‖ ^ 2) := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg τ)
          rw [hLsum]
          exact norm_sum_sq_le_of_support _ (nearCells (L := L) (N := N) t x)
            (fun ct hct ↦ hL0 ct x hct) (card_nearCells_le t x)
      _ ≤ ∑ x : ι → ZMod (towerSize L N K), ‖τ‖ * ((2 * Fintype.card ι + 1 : ℕ) *
            ∑ ct, (if ct ∈ nearCells (L := L) (N := N) t x then
              Fintype.card ι ^ 2 * 16 ^ Fintype.card ι *
                (64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) ^ 2 * 4 /
                  ((L : ℝ) ^ (K - t)) ^ 4 * ‖(v ct : A)‖ ^ 2 else 0)) := by
          gcongr with x _ ct _
          exact hLc ct x
      _ = ‖τ‖ * (2 * Fintype.card ι + 1 : ℕ) * ∑ ct, ∑ x : ι → ZMod (towerSize L N K),
            (if ct ∈ nearCells (L := L) (N := N) t x then
              Fintype.card ι ^ 2 * 16 ^ Fintype.card ι *
                (64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) ^ 2 * 4 /
                  ((L : ℝ) ^ (K - t)) ^ 4 * ‖(v ct : A)‖ ^ 2 else 0) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun ct _ ↦
            Finset.sum_congr rfl fun x _ ↦ by ring)
      _ ≤ ‖τ‖ * (2 * Fintype.card ι + 1 : ℕ) * ∑ ct, (2 * Fintype.card ι + 1) *
            (L : ℝ) ^ (Fintype.card ι * (K - t)) *
            (Fintype.card ι ^ 2 * 16 ^ Fintype.card ι *
              (64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) ^ 2 * 4 /
                ((L : ℝ) ^ (K - t)) ^ 4 *
              ((∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun (v ct) ⬝ᵥ b.equivFun (v ct)))) := by
          gcongr with ct _
          refine (sum_ite_mem_nearCells_le ht ct (by positivity)).trans ?_
          gcongr
          exact hγ ct
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ct _ ↦ ?_
          push_cast
          ring


/-- **The right inverse of the average of gauge functions at `U_s`** (rs21 (4.5)–(4.7), operator
form): there is `κ₂ > 0` depending on `d`, `L` only such that for `|s| Θ ‖t₀‖ L^{2K} ≤ κ₂` (and the
volume and flux hypotheses) and every level `t ≤ K`, `m = L^{K-t}`, there is a linear `J` with
`Q'_t(U_s) J = 1` and, in the coordinates of a trace-orthonormal basis `b`,
`|J v|² ≤ J₀ m^d |v|²`, `|D J v|² ≤ J₁ m^{-2} m^d |v|²`, `|D^* D J v|² ≤ J₂ m^{-4} m^d |v|²`,
`J₀ = 16^d 4 ‖τ‖ γ`, `J₁ = 16 d 16^d (8 + 2 d)² ‖τ‖ γ`,
`J₂ = 4 (2 d + 1)² d² 16^d (64 + 32 d + 4 d²)² ‖τ‖ γ`,
`γ = ∑_a ‖b_a‖²`, `D` the gauge directions and `D^* D = -δ_U D` (`δ_U` the background
divergence). `J v = ∑_c ψ_c Ad(u_c)⁻¹ S_c Ad(u_{c,t}) v(c)` with the cell inverses of
`exists_cellInverse_curvatureBackground` (affine Landau frames) in
`exists_rightInverse_towerGaugeAverage_of_cellInverse`. -/
theorem exists_rightInverse_towerGaugeAverage_curvatureBackground (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₂ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₂ → ∀ t ≤ K,
      ∃ J : ((ι → ZMod (towerSize L N t)) → selfAdjoint A) →ₗ[ℝ]
          ((ι → ZMod (towerSize L N K)) → selfAdjoint A),
        (towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) t) ∘ₗ J = LinearMap.id ∧
        (∀ v, ∑ x, b.equivFun (J v x) ⬝ᵥ b.equivFun (J v x) ≤
          16 ^ Fintype.card ι * 4 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
            (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z)) ∧
        (∀ v, ∑ l, b.equivFun (gaugeDirection (Pi.single · 1) (curvatureBackground L N K t₀ θ c s)
            (J v) l) ⬝ᵥ b.equivFun (gaugeDirection (Pi.single · 1)
              (curvatureBackground L N K t₀ θ c s) (J v) l) ≤
          16 * Fintype.card ι * 16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * ‖τ‖ *
            (∑ a, ‖(b a : A)‖ ^ 2) / ((L : ℝ) ^ (K - t)) ^ 2 *
            (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z)) ∧
        ∀ v, ∑ x, b.equivFun (⟨backgroundDivergence (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (gaugeDirection (Pi.single · 1)
              (curvatureBackground L N K t₀ θ c s) (J v)) x,
            isSelfAdjoint_backgroundDivergence _ _ _ x⟩ : selfAdjoint A) ⬝ᵥ
          b.equivFun (⟨backgroundDivergence (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (gaugeDirection (Pi.single · 1)
              (curvatureBackground L N K t₀ θ c s) (J v)) x,
            isSelfAdjoint_backgroundDivergence _ _ _ x⟩ : selfAdjoint A) ≤
          4 * (2 * Fintype.card ι + 1) ^ 2 * Fintype.card ι ^ 2 * 16 ^ Fintype.card ι *
            (64 + 32 * Fintype.card ι + 4 * Fintype.card ι ^ 2) ^ 2 * ‖τ‖ *
            (∑ a, ‖(b a : A)‖ ^ 2) / ((L : ℝ) ^ (K - t)) ^ 4 *
            (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z) := by
  classical
  obtain ⟨κ₁, hκ₁, hκ₁1, H⟩ := exists_cellInverse_curvatureBackground (A := A) hL b hF
  refine ⟨κ₁, hκ₁, fun N K _ hN t₀ θ c s Θ hq hΘ hκ t ht ↦ ?_⟩
  choose u S hδ hC hTS hS using H N K hN t₀ θ c s Θ hq hΘ hκ t ht
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hB0 : 0 ≤ |s| * Θ * ‖t₀‖ := by
    have hΘ0 : 0 ≤ Θ :=
      (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
    positivity
  have hm2 : ((L : ℝ) ^ (K - t)) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1 (Nat.sub_le K t)) 2
  have hBm : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ (K - t)) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hm2 hB0).trans (hκ.trans hκ₁1)
  have hN4 : 4 ≤ N := by nlinarith [NeZero.pos L]
  obtain ⟨J, h1, h2, h3, h4⟩ := exists_rightInverse_towerGaugeAverage_of_cellInverse hL hb hF _ ht
    hN4 hB0 hBm u S hδ hTS hS
  exact ⟨J, h1, h2, h3, h4 hC⟩

/-- **The right inverse of the average of gauge functions at a small-field background**
(rs21 (4.5)–(4.7) at a general background, operator form): there is `κ₂ > 0` depending on `d`,
`L` only such that for every `U` whose plaquettes of every level `j ≤ K` are within
`(L²)^{K-j} B` of `1` with `B L^{2K} ≤ κ₂` (and the volume hypothesis) and every level `t ≤ K`,
`m = L^{K-t}`, there is a linear `J` with `Q'_t(U) J = 1`, `|J v|² ≤ J₀ m^d |v|²` and
`|D J v|² ≤ J₁ m^{-2} m^d |v|²` (the constants of
`exists_rightInverse_towerGaugeAverage_curvatureBackground`): the cell inverses
`exists_cellInverse_of_levelPlaquette` (axial frames) in
`exists_rightInverse_towerGaugeAverage_of_cellInverse`. The bound on `D^* D J` of the source
needs a Landau frame on each cell and is not claimed here. -/
theorem exists_rightInverse_towerGaugeAverage_of_levelPlaquette (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₂ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₂ → ∀ t ≤ K,
      ∃ J : ((ι → ZMod (towerSize L N t)) → selfAdjoint A) →ₗ[ℝ]
          ((ι → ZMod (towerSize L N K)) → selfAdjoint A),
        (towerGaugeAverage F U t) ∘ₗ J = LinearMap.id ∧
        (∀ v, ∑ x, b.equivFun (J v x) ⬝ᵥ b.equivFun (J v x) ≤
          16 ^ Fintype.card ι * 4 * ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
            (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z)) ∧
        (∀ v, ∑ l, b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ≤
          16 * Fintype.card ι * 16 ^ Fintype.card ι * (8 + 2 * Fintype.card ι) ^ 2 * ‖τ‖ *
            (∑ a, ‖(b a : A)‖ ^ 2) / ((L : ℝ) ^ (K - t)) ^ 2 *
            (L : ℝ) ^ (Fintype.card ι * (K - t)) * ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z)) := by
  classical
  obtain ⟨κ₁, hκ₁, hκ₁1, H⟩ := exists_cellInverse_of_levelPlaquette (A := A) hL b hF
  refine ⟨κ₁ / 3, by positivity, fun N K _ hN U B hB0 hpl hκ t ht ↦ ?_⟩
  have hB3 : 3 * B * ((L : ℝ) ^ K) ^ 2 ≤ κ₁ := by
    have : B * ((L : ℝ) ^ K) ^ 2 * 3 ≤ κ₁ := (le_div_iff₀ (by norm_num)).1 hκ
    linarith
  choose u S hδ hTS hS using H N K hN U B hB0 hpl
    (hκ.trans (div_le_self hκ₁.le (by norm_num))) t ht
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hm2 : ((L : ℝ) ^ (K - t)) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1 (Nat.sub_le K t)) 2
  have hBm : 3 * B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ 1 :=
    ((mul_le_mul_of_nonneg_left hm2 (by positivity)).trans hB3).trans hκ₁1
  have hN4 : 4 ≤ N := by nlinarith [NeZero.pos L]
  obtain ⟨J, h1, h2, h3, -⟩ := exists_rightInverse_towerGaugeAverage_of_cellInverse hL hb hF U ht
    hN4 (by positivity) hBm u S hδ hTS hS
  exact ⟨J, h1, h2, h3⟩

/-- **(b2) at `U_s`: the right inverse in coordinates** (rs21 (4.5)–(4.7), the data `hTJ`, `hJ`,
`hDJ`, `hΔJ` of `Matrix.exists_projection_laplacian_landau`): with `T = m^{d/2} P'`, `P'` the matrix
of `Q'_{K-k}(U_s)` in `levelSiteBasis b`, `m = L^k`, and `X` the matrix of the gauge directions,
there are `κ₂ > 0` and `J₀, J₁, J₂` depending on `d`, `L`, `τ`, `b` only and, for every `k ≤ K`, a
matrix `J` with `T J = 1`, `|J g| ≤ J₀ |g|`, `|X J g| ≤ (J₁ / m) |g|`, `|Xᵀ X J g| ≤ (J₂ / m²) |g|`
(`exists_rightInverse_towerGaugeAverage_curvatureBackground`, `J = m^{-d/2}` times its matrix;
`Xᵀ` is minus the background divergence, `transpose_of_repr_gaugeDirection_mulVec`). -/
theorem exists_matrix_rightInverse_towerGaugeAverage_curvatureBackground (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₂ > 0, ∃ J₀ J₁ J₂ : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₂ → ∀ k ≤ K,
      ∃ J : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ,
        (Real.sqrt (((L : ℝ) ^ Fintype.card ι) ^ k) •
          LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
            (towerGaugeAverage F (curvatureBackground L N K t₀ θ c s) (K - k))) * J = 1 ∧
        (∀ g, (J *ᵥ g) ⬝ᵥ (J *ᵥ g) ≤ J₀ ^ 2 * (g ⬝ᵥ g)) ∧
        (∀ g, (Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (Pi.single q.1 (b q.2))) r) *ᵥ (J *ᵥ g)) ⬝ᵥ
          (Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (Pi.single q.1 (b q.2))) r) *ᵥ (J *ᵥ g)) ≤
            (J₁ / (L : ℝ) ^ k) ^ 2 * (g ⬝ᵥ g)) ∧
        ∀ g, ((Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (Pi.single q.1 (b q.2))) r))ᵀ *ᵥ
            (Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
              (curvatureBackground L N K t₀ θ c s) (Pi.single q.1 (b q.2))) r) *ᵥ (J *ᵥ g))) ⬝ᵥ
          ((Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
            (curvatureBackground L N K t₀ θ c s) (Pi.single q.1 (b q.2))) r))ᵀ *ᵥ
            (Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1)
              (curvatureBackground L N K t₀ θ c s) (Pi.single q.1 (b q.2))) r) *ᵥ (J *ᵥ g))) ≤
            (J₂ / ((L : ℝ) ^ k) ^ 2) ^ 2 * (g ⬝ᵥ g) := by
  classical
  obtain ⟨κ₂, hκ₂, H⟩ := exists_rightInverse_towerGaugeAverage_curvatureBackground (A := A) hL hb hF
  set γ := ∑ a, ‖(b a : A)‖ ^ 2
  set d := Fintype.card ι
  refine ⟨κ₂, hκ₂, Real.sqrt (16 ^ d * 4 * ‖τ‖ * γ),
    Real.sqrt (16 * d * 16 ^ d * (8 + 2 * d) ^ 2 * ‖τ‖ * γ),
    Real.sqrt (4 * (2 * d + 1) ^ 2 * d ^ 2 * 16 ^ d * (64 + 32 * d + 4 * d ^ 2) ^ 2 * ‖τ‖ * γ),
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ k hk ↦ ?_⟩
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  obtain ⟨J, hQJ, h0, h1, h2⟩ := H N K hN t₀ θ c s Θ hq hΘ hκ (K - k) (Nat.sub_le K k)
  have hKk : K - (K - k) = k := Nat.sub_sub_self hk
  rw [hKk] at h0 h1 h2
  set U := curvatureBackground L N K t₀ θ c s
  set a : ℝ := ((L : ℝ) ^ d) ^ k with ha
  have ha0 : 0 < a := by positivity
  have hmd : (L : ℝ) ^ (d * k) = a := by rw [ha, ← pow_mul]
  rw [hmd] at h0 h1 h2
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha0).ne'
  have hsq : (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt ha0.le]
  have hγ0 : 0 ≤ γ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set PJ := LinearMap.toMatrix (levelSiteBasis (L := L) (N := N) b (K - k))
    (levelSiteBasis (L := L) (N := N) b K) J
  set X := Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
    (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U (Pi.single q.1 (b q.2))) r) with hX
  -- the coordinates of `g`
  have hg (g : (ι → ZMod (towerSize L N (K - k))) × κ → ℝ) : g ⬝ᵥ g =
      ∑ z, b.equivFun ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g z) ⬝ᵥ
        b.equivFun ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g z) := by
    rw [← dotProduct_levelSiteBasis_equivFun, LinearEquiv.apply_symm_apply]
  have hPJ (g) : PJ *ᵥ g = (levelSiteBasis (L := L) (N := N) b K).equivFun
      (J ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g)) :=
    toMatrix_mulVec_eq_equivFun _ _ J g
  have hXPJ (g) : X *ᵥ (PJ *ᵥ g) = (levelBasis b K).equivFun (gaugeDirection (Pi.single · 1) U
      (J ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g))) := by
    rw [hPJ, hX, of_repr_gaugeDirection_mulVec, LinearEquiv.symm_apply_apply]
  refine ⟨(Real.sqrt a)⁻¹ • PJ, ?_, fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsa, one_smul,
      ← LinearMap.toMatrix_comp, hQJ, LinearMap.toMatrix_id]
  · rw [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hsq, hPJ, dotProduct_levelSiteBasis_equivFun, hg, Real.sq_sqrt (by positivity)]
    have := h0 ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g)
    rw [inv_mul_le_iff₀ ha0]
    calc _ ≤ _ := this
      _ = _ := by ring
  · rw [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsq, hXPJ, dotProduct_levelBasis_equivFun, hg, div_pow,
      Real.sq_sqrt (by positivity)]
    have := h1 ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g)
    rw [inv_mul_le_iff₀ ha0]
    calc _ ≤ _ := this
      _ = _ := by ring
  · rw [smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, hsq, hXPJ, hX, transpose_of_repr_gaugeDirection_mulVec hτ hb,
      neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_levelSiteBasis_equivFun,
      LinearEquiv.symm_apply_apply, hg, div_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    have := h2 ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g)
    rw [inv_mul_le_iff₀ ha0]
    calc _ ≤ _ := this
      _ = _ := by ring

/-- **(b2) at a small-field background in coordinates**: the right inverse
`exists_rightInverse_towerGaugeAverage_of_levelPlaquette` as a matrix, `T J = 1`,
`|J g| ≤ J₀ |g|` and `|X J g| ≤ J₁ / m |g|` for `T = m^{d/2} P'`, `m = L^k`, `P'` the matrix of
`Q'_{K-k}(U)` in `levelSiteBasis b` and `X` the matrix of the gauge directions at `U`
(`J = m^{-d/2}` times the matrix of the operator). -/
theorem exists_matrix_rightInverse_towerGaugeAverage_of_levelPlaquette (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ κ₂ > 0, ∃ J₀ J₁ : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₂ → ∀ k ≤ K,
      ∃ J : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ,
        (Real.sqrt (((L : ℝ) ^ Fintype.card ι) ^ k) •
          LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b (K - k))
            (towerGaugeAverage F U (K - k))) * J = 1 ∧
        (∀ g, (J *ᵥ g) ⬝ᵥ (J *ᵥ g) ≤ J₀ ^ 2 * (g ⬝ᵥ g)) ∧
        ∀ g, (Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U (Pi.single q.1 (b q.2))) r) *ᵥ
              (J *ᵥ g)) ⬝ᵥ
          (Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
            (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U (Pi.single q.1 (b q.2))) r) *ᵥ
              (J *ᵥ g)) ≤
            (J₁ / (L : ℝ) ^ k) ^ 2 * (g ⬝ᵥ g) := by
  classical
  obtain ⟨κ₂, hκ₂, H⟩ := exists_rightInverse_towerGaugeAverage_of_levelPlaquette (A := A) hL hb hF
  set γ := ∑ a, ‖(b a : A)‖ ^ 2
  set d := Fintype.card ι
  refine ⟨κ₂, hκ₂, Real.sqrt (16 ^ d * 4 * ‖τ‖ * γ),
    Real.sqrt (16 * d * 16 ^ d * (8 + 2 * d) ^ 2 * ‖τ‖ * γ),
    fun N K _ hN U B hB0 hpl hκ k hk ↦ ?_⟩
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  obtain ⟨J, hQJ, h0, h1⟩ := H N K hN U B hB0 hpl hκ (K - k) (Nat.sub_le K k)
  have hKk : K - (K - k) = k := Nat.sub_sub_self hk
  rw [hKk] at h0 h1
  set a : ℝ := ((L : ℝ) ^ d) ^ k with ha
  have ha0 : 0 < a := by positivity
  have hmd : (L : ℝ) ^ (d * k) = a := by rw [ha, ← pow_mul]
  rw [hmd] at h0 h1
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha0).ne'
  have hsq : (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt ha0.le]
  have hγ0 : 0 ≤ γ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set PJ := LinearMap.toMatrix (levelSiteBasis (L := L) (N := N) b (K - k))
    (levelSiteBasis (L := L) (N := N) b K) J
  set X := Matrix.of (fun (r : levelCoordIndex ι κ L N K) (q : _ × κ) ↦
    (levelBasis b K).repr (gaugeDirection (Pi.single · 1) U (Pi.single q.1 (b q.2))) r) with hX
  -- the coordinates of `g`
  have hg (g : (ι → ZMod (towerSize L N (K - k))) × κ → ℝ) : g ⬝ᵥ g =
      ∑ z, b.equivFun ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g z) ⬝ᵥ
        b.equivFun ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g z) := by
    rw [← dotProduct_levelSiteBasis_equivFun, LinearEquiv.apply_symm_apply]
  have hPJ (g) : PJ *ᵥ g = (levelSiteBasis (L := L) (N := N) b K).equivFun
      (J ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g)) :=
    toMatrix_mulVec_eq_equivFun _ _ J g
  have hXPJ (g) : X *ᵥ (PJ *ᵥ g) = (levelBasis b K).equivFun (gaugeDirection (Pi.single · 1) U
      (J ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g))) := by
    rw [hPJ, hX, of_repr_gaugeDirection_mulVec, LinearEquiv.symm_apply_apply]
  refine ⟨(Real.sqrt a)⁻¹ • PJ, ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsa, one_smul,
      ← LinearMap.toMatrix_comp, hQJ, LinearMap.toMatrix_id]
  · rw [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hsq, hPJ, dotProduct_levelSiteBasis_equivFun, hg, Real.sq_sqrt (by positivity)]
    have := h0 ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g)
    rw [inv_mul_le_iff₀ ha0]
    calc _ ≤ _ := this
      _ = _ := by ring
  · rw [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsq, hXPJ, dotProduct_levelBasis_equivFun, hg, div_pow,
      Real.sq_sqrt (by positivity)]
    have := h1 ((levelSiteBasis (L := L) (N := N) b (K - k)).equivFun.symm g)
    rw [inv_mul_le_iff₀ ha0]
    calc _ ≤ _ := this
      _ = _ := by ring

end RightInverse

end LatticeGauge
