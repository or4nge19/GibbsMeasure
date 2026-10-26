/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal

/-!
# The single-layer comparison operators on the multiscale torus

On the torus `(ℤ/n)^ι`, `n = L^m N`, the block-mean form of blocks of side `L^m`
(`LatticeGauge.Abelian.meanForm`, with the weight `a L^{m(d-2)}`) read on `(ℤ/n)^ι`
(`layerForm`) is the operator

  `B_m = ∇ᵀ∇ + a L^{-m(2+d)} ∑_{blocks b of side L^m} 1_b 1_bᵀ`

(`layerForm_eq`): the flat multiscale operator of the single layer `m`. Its inverse
`layerGreen` (`layerGreen_mul_layerForm`) inherits the kernel bounds of
`LatticeGauge.Abelian.MeanScaleKernel` and `LatticeGauge.Abelian.MeanScaleDiff`:
`|G_m(z, y)| ≤ S₂(|z - y|)` and `|G_m(z + e_μ, y) - G_m(z, y)| ≤ S₁(|z - y|)`
(`abs_layerGreen_le`, `abs_layerGreen_add_single_sub_le`), `S_p = scaleSumBound ι L p K γ m`.

Two properties of the multiscale bound `S_p` of level `m`, `ℓ = L^m`, carry the local
comparison: its sum over the torus is at most `2 K E ℓ^p`, `E = (2 (1 + γ)/γ)^d`
(`sum_scaleSumBound_le`), and beyond distance `ℓ` it is at most `2 K d! γ^{-d} ℓ^{p-d}`
(`scaleSumBound_le_of_le`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

/-! ### The multiscale bound -/

section ScaleSum

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The sum of the multiscale bound over the torus**: `∑_z S_p(|x - z|) ≤ 2 K E (L^m)^p`. -/
theorem sum_scaleSumBound_le {L : ℕ} (hL : 2 ≤ L) {p : ℕ} (hp : 1 ≤ p) {K γ : ℝ} (hK : 0 ≤ K)
    (hγ : 0 < γ) (m : ℕ) {M : ℕ} [NeZero M] (x : ι → ZMod M) :
    ∑ z, scaleSumBound ι L p K γ m (torusDist x z) ≤
      2 * K * (2 * (1 + γ) / γ) ^ Fintype.card ι * ((L : ℝ) ^ m) ^ p := by
  have hL0 : (0 : ℝ) < L := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLp : (2 : ℝ) ≤ (L : ℝ) ^ p := by
    calc (2 : ℝ) ≤ L := by exact_mod_cast hL
      _ = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (L : ℝ) ^ p := pow_le_pow_right₀ hL1 hp
  set E := (2 * (1 + γ) / γ) ^ Fintype.card ι
  simp only [scaleSumBound]
  rw [sum_comm]
  calc ∑ j ∈ range (m + 1), ∑ z, K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
        Real.exp (-(γ / (L : ℝ) ^ j * torusDist x z))
      ≤ ∑ j ∈ range (m + 1), K * E * ((L : ℝ) ^ j) ^ p := sum_le_sum fun j _ ↦ by
        rw [← mul_sum]
        have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
        have hsum := sum_exp_neg_div_mul_torusDist_le x hγ hLj
        have hLjd : (0 : ℝ) < ((L : ℝ) ^ j) ^ Fintype.card ι := by positivity
        calc K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
              ∑ z, Real.exp (-(γ / (L : ℝ) ^ j * torusDist x z))
            ≤ K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ Fintype.card ι) *
              (E * ((L : ℝ) ^ j) ^ Fintype.card ι) := by gcongr
          _ = K * E * ((L : ℝ) ^ j) ^ p := by field_simp
    _ = K * E * ∑ j ∈ range (m + 1), ((L : ℝ) ^ j) ^ p := by rw [mul_sum]
    _ ≤ K * E * (2 * ((L : ℝ) ^ m) ^ p) :=
        mul_le_mul_of_nonneg_left (sum_range_pow_pow_le hL0.le hLp m) (by positivity)
    _ = 2 * K * E * ((L : ℝ) ^ m) ^ p := by ring

omit [LinearOrder ι] in
/-- **The multiscale bound beyond the range**: for `t ≥ L^m`,
`S_p(t) ≤ 2 K d! γ^{-d} (L^m)^p / (L^m)^d`. -/
theorem scaleSumBound_le_of_le {L : ℕ} (hL : 2 ≤ L) {p : ℕ} (hp : 1 ≤ p) {K γ : ℝ}
    (hK : 0 ≤ K) (hγ : 0 < γ) (m : ℕ) {t : ℝ} (ht : (L : ℝ) ^ m ≤ t) :
    scaleSumBound ι L p K γ m t ≤
      2 * K * (Fintype.card ι).factorial / γ ^ Fintype.card ι *
        (((L : ℝ) ^ m) ^ p / ((L : ℝ) ^ m) ^ Fintype.card ι) := by
  have hL0 : (0 : ℝ) < L := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLp : (2 : ℝ) ≤ (L : ℝ) ^ p := by
    calc (2 : ℝ) ≤ L := by exact_mod_cast hL
      _ = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (L : ℝ) ^ p := pow_le_pow_right₀ hL1 hp
  set d := Fintype.card ι
  have hLm : (0 : ℝ) < (L : ℝ) ^ m := pow_pos hL0 m
  have ht0 : 0 < t := hLm.trans_le ht
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hterm : ∀ j ∈ range (m + 1), K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ d) *
      Real.exp (-(γ / (L : ℝ) ^ j * t)) ≤
        K * d.factorial / γ ^ d / ((L : ℝ) ^ m) ^ d * ((L : ℝ) ^ j) ^ p := by
    intro j _
    have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
    set y := γ / (L : ℝ) ^ j * t
    have hy : 0 < y := by positivity
    have hexp : Real.exp (-y) ≤ d.factorial / y ^ d := by
      have h := Real.pow_div_factorial_le_exp y hy.le d
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity), inv_div]
      calc y ^ d / d.factorial ≤ Real.exp y := h
        _ = Real.exp y := rfl
    have hyd : y ^ d = γ ^ d * t ^ d / ((L : ℝ) ^ j) ^ d := by
      simp only [y]; rw [div_mul_eq_mul_div, div_pow, mul_pow]
    have htd : ((L : ℝ) ^ m) ^ d ≤ t ^ d := pow_le_pow_left₀ hLm.le ht d
    calc K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ d) * Real.exp (-y)
        ≤ K * (((L : ℝ) ^ j) ^ p / ((L : ℝ) ^ j) ^ d) * (d.factorial / y ^ d) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = K * d.factorial / γ ^ d / t ^ d * ((L : ℝ) ^ j) ^ p := by
          rw [hyd]; field_simp
      _ ≤ K * d.factorial / γ ^ d / ((L : ℝ) ^ m) ^ d * ((L : ℝ) ^ j) ^ p := by
          gcongr
  calc scaleSumBound ι L p K γ m t
      ≤ ∑ j ∈ range (m + 1), K * d.factorial / γ ^ d / ((L : ℝ) ^ m) ^ d * ((L : ℝ) ^ j) ^ p :=
        sum_le_sum hterm
    _ = K * d.factorial / γ ^ d / ((L : ℝ) ^ m) ^ d *
          ∑ j ∈ range (m + 1), ((L : ℝ) ^ j) ^ p := by rw [mul_sum]
    _ ≤ K * d.factorial / γ ^ d / ((L : ℝ) ^ m) ^ d * (2 * ((L : ℝ) ^ m) ^ p) :=
        mul_le_mul_of_nonneg_left (sum_range_pow_pow_le hL0.le hLp m) (by positivity)
    _ = 2 * K * d.factorial / γ ^ d * (((L : ℝ) ^ m) ^ p / ((L : ℝ) ^ m) ^ d) := by ring

end ScaleSum

/-! ### The comparison operators -/

section Penalty

variable (ι : Type*) [Fintype ι] (n : ℕ)

/-- The block penalty `a L^{-m(2+d)} ∑_b 1_b 1_bᵀ` of the blocks of side `L^m`. -/
noncomputable def layerPenalty (L m : ℕ) (a : ℝ) : Matrix (ι → ZMod n) (ι → ZMod n) ℝ :=
  of fun z y ↦ if blockCorner L m z = blockCorner L m y then
    a / ((L : ℝ) ^ m) ^ (2 + Fintype.card ι) else 0

end Penalty

section Comparison

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] [NeZero n] [NeZero L] in
theorem blockCorner_siteCast {M M' : ℕ} (h : M = M') (L j : ℕ) (x : ι → ZMod M) :
    blockCorner L j (siteCast h x) = siteCast h (blockCorner L j x) := by
  subst h
  rw [siteCast_rfl, siteCast_rfl]

variable (ι L) in
/-- **The single-layer comparison form** of blocks of side `L^m` on `(ℤ/n)^ι`, `n = L^m N`. -/
noncomputable def layerForm (m N : ℕ) [NeZero N] (h : n = L ^ m * N) (a : ℝ) :
    Matrix (ι → ZMod n) (ι → ZMod n) ℝ :=
  (meanForm (L ^ m) N ι (meanWeight ι a (L ^ m))).submatrix (siteCast h) (siteCast h)

variable (ι L) in
/-- **The single-layer comparison Green function** of blocks of side `L^m` on `(ℤ/n)^ι`. -/
noncomputable def layerGreen (m N : ℕ) [NeZero N] (h : n = L ^ m * N) (a : ℝ) :
    Matrix (ι → ZMod n) (ι → ZMod n) ℝ :=
  (meanForm (L ^ m) N ι (meanWeight ι a (L ^ m)))⁻¹.submatrix (siteCast h) (siteCast h)

variable {m N : ℕ} [NeZero N] {h : n = L ^ m * N} {a : ℝ}

theorem layerGreen_mul_layerForm (ha : 0 < a) :
    layerGreen ι L m N h a * layerForm ι L m N h a = 1 := by
  rw [layerGreen, layerForm, submatrix_mul_equiv, nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).1 (posDef_meanForm (n := L ^ m) (N := N) (ι := ι) ha).isUnit),
    submatrix_one_equiv]

/-- **The comparison form is the single-layer flat operator**:
`B_m = ∇ᵀ∇ + a L^{-m(2+d)} ∑_b 1_b 1_bᵀ`, `b` the blocks of side `L^m`. -/
theorem layerForm_eq :
    layerForm ι L m N h a =
      (torusGradient ι n)ᵀ * torusGradient ι n + layerPenalty ι n L m a := by
  have hn : NeZero (L ^ m * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne N)⟩
  ext z y
  have hgg := congrFun (congrFun (gradientGram_submatrix_siteCast (ι := ι) h) z) y
  simp only [submatrix_apply] at hgg
  simp only [layerForm, meanForm, submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, layerPenalty, of_apply]
  rw [hgg]
  congr 1
  rw [show (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ m) N))ᵀ *
      LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ m) N) =
        (meanMatrix (L ^ m) N ι)ᵀ * meanMatrix (L ^ m) N ι from rfl,
    transpose_mul_meanMatrix_apply]
  have hL0 : 0 < L := NeZero.pos L
  have hiff : torusBlockIndex (L ^ m) N (siteCast h y) =
      torusBlockIndex (L ^ m) N (siteCast h z) ↔ blockCorner L m z = blockCorner L m y := by
    rw [← blockCorner_eq_iff_torusBlockIndex_eq hL0, blockCorner_siteCast, blockCorner_siteCast,
      (siteCast h).injective.eq_iff, eq_comm]
  have hℓ : ((L ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases hb : blockCorner L m z = blockCorner L m y
  · simp only [hiff.2 hb, hb, ↓reduceIte]
    field_simp
    push_cast
    ring
  · have hb' : ¬ torusBlockIndex (L ^ m) N (siteCast h y) =
        torusBlockIndex (L ^ m) N (siteCast h z) := fun h' ↦ hb (hiff.1 h')
    simp only [hb, hb', ↓reduceIte, mul_zero]

variable {K γ : ℝ}

omit [NeZero n] in
/-- **The kernel bound of the comparison Green function.** -/
theorem abs_layerGreen_le (hb : IsScaleBounded ι a K γ L (L ^ m) m) (z y : ι → ZMod n) :
    |layerGreen ι L m N h a z y| ≤ scaleSumBound ι L 2 K γ m (torusDist z y) := by
  have := hb N (siteCast h z) (siteCast h y)
  rwa [torusDist_siteCast] at this

omit [NeZero n] in
/-- **The kernel bound of the fine difference of the comparison Green function.** -/
theorem abs_layerGreen_add_single_sub_le (hb : IsScaleDiffBounded ι a K γ L (L ^ m) m)
    (z y : ι → ZMod n) (μ : ι) :
    |layerGreen ι L m N h a (z + Pi.single μ 1) y - layerGreen ι L m N h a z y| ≤
      scaleSumBound ι L 1 K γ m (torusDist z y) := by
  have := hb N (siteCast h z) (siteCast h y) μ
  rw [torusDist_siteCast] at this
  simp only [layerGreen, submatrix_apply, siteCast_add_single]
  exact this

end Comparison

end LatticeGauge.Multiscale
