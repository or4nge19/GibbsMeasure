/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlockBloch
public import GibbsMeasure.Model.LatticeGauge.Abelian.Fourier
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFourier

/-!
# The symbols of the block averages and their uniform bounds

On the fine torus `(ℤ/M)^ι`, `d = #ι`, the plane wave `e_P` is an eigenvector of the lattice
gradient, of the sum along `ℓ` steps and of the block mean, with the symbols

* `gradSymbol P μ = σ_μ(P) = e^{2πi P_μ / M} - 1`;
* `segmentSymbol ℓ P μ = V_μ(P) = ∑_{t < ℓ} e^{2πi t P_μ / M}`, with
  `V_μ σ_μ = e^{2πi ℓ P_μ / M} - 1` (`segmentSymbol_mul_gradSymbol`);
* `boxSymbol ℓ P = U(P) = ∏_μ V_μ(P) / ℓ`, the mean of `e_P` over a block of side `ℓ`, also as
  the sum over the offsets from the centre of the block (`boxSymbol_eq_sum`).

For `M = ℓ N`, the fine momenta of the class of a coarse momentum `p` are `P(p, m)`,
`m ∈ (ℤ/ℓ)^ι` (`ZMod.classMomentum`). The integer `k_μ(m)` (`classShift`) is defined by
`P(p, m)_μ = p_μ + N k_μ(m)` on the representatives in `(-M/2, M/2]`
(`valMinAbs_classMomentum`); `m_μ ↦ k_μ(m)` is injective (`eq_of_classShift_eq`). Let `m₀` be
the class index of the minimal lift of `p`, so `k(m₀) = 0` (`classShift_eq_zero`), and let
`σ' = ℓ σ` be the gradient symbol in the units of the coarse lattice. Uniformly in `ℓ` and `N`:

* `sq_mul_sum_norm_gradSymbol_le`: `|σ'(m₀)|² ≤ d π²`;
* `two_div_pi_le_norm_segmentSymbol_div`: `2/π ≤ |V_μ(m₀) / ℓ| ≤ 1`, so `|U(m₀)| ≥ (2/π)^d`
  (`two_div_pi_pow_le_norm_boxSymbol`);
* `four_le_sq_mul_sum_norm_gradSymbol`: the gap `|σ'(m)|² ≥ 4` for `m ≠ m₀`, from
  `2 |k_μ(m)| ≤ ℓ |σ_μ(m)|` (`two_mul_abs_classShift_le`);
* `sq_norm_segmentSymbol_div_le`: `|V_μ(m) / ℓ|² ≤ ⟨k_μ(m)⟩^{-2}` (`aliasWeight`,
  `⟨k⟩ = max 1 |k|`);
* `sum_erase_sq_norm_boxSymbol_div_le`, `sum_erase_sq_norm_boxSymbol_mul_div_le`:
  `∑_{m ≠ m₀} |U|² / |σ'|⁴ ≤ K^d / 16` and `∑_{m ≠ m₀} |U|² ∑_μ |V_μ / ℓ|² / |σ'|² ≤ d K^d / 4`,
  `K = ∑_{k ∈ ℤ} ⟨k⟩^{-2}` (`aliasSum`);
* `boxSymbol_eq_zero_of_gradSymbol_eq_zero`: if `σ(P(p, m₀)) = 0`, then `U(P(p, m)) = 0` for
  `m ≠ m₀`.

These are the symbol estimates in the proof of T. Bałaban, CMP 95 (1984), 17, Proposition 1.1,
(1.83)–(1.88): `u(p) = ∏_μ ∂¹_μ(p′) / ∂_μ(p)` is `U` and `v_μ(p) = ∂¹_μ(p′) / ∂_μ(p)` is `V_μ / ℓ`.
-/

@[expose] public section

open Finset Complex ZMod
open scoped Real

namespace LatticeGauge.Abelian

variable {ι : Type*}

/-! ### The symbols -/

section Symbols

variable {M : ℕ} [NeZero M]

/-- The step of the plane wave `e_P` along `μ`: `e_P(e_μ) = e^{2πi P_μ / M}`. -/
theorem torusChar_single_one [Fintype ι] [DecidableEq ι] (P : ι → ZMod M) (μ : ι) :
    torusChar M P (Pi.single μ 1) = ((AddChar.zmod M (P μ) 1 : Circle) : ℂ) := by
  have h := torusChar_add_single P 0 μ
  rwa [zero_add, torusChar_zero_right, one_mul] at h

/-- `e_P` at an integer vector `n` is `∏_μ e^{2πi P_μ n_μ / M}`. -/
theorem torusChar_intCast [Fintype ι] (P : ι → ZMod M) (n : ι → ℤ) :
    torusChar M P (fun μ ↦ (n μ : ZMod M)) =
      ∏ μ, ((AddChar.zmod M (P μ) 1 : Circle) : ℂ) ^ n μ := by
  refine prod_congr rfl fun μ _ ↦ ?_
  rw [← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow, zsmul_one]

/-- **The gradient symbol** `σ_μ(P) = e^{2πi P_μ / M} - 1`. -/
noncomputable def gradSymbol (P : ι → ZMod M) (μ : ι) : ℂ :=
  ((AddChar.zmod M (P μ) 1 : Circle) : ℂ) - 1

theorem norm_gradSymbol_le (P : ι → ZMod M) (μ : ι) : ‖gradSymbol P μ‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  simp only [Circle.norm_coe, norm_one]
  norm_num

variable (ℓ : ℕ)

/-- **The path symbol** `V_μ(P) = ∑_{t < ℓ} e^{2πi t P_μ / M}`: the sum of `e_P` along `ℓ` steps
in the direction `μ`. -/
noncomputable def segmentSymbol (P : ι → ZMod M) (μ : ι) : ℂ :=
  ∑ t ∈ range ℓ, ((AddChar.zmod M (P μ) 1 : Circle) : ℂ) ^ t

/-- **The block symbol** `U(P) = ∏_μ V_μ(P) / ℓ`: the mean of `e_P` over the block `[0, ℓ)^ι`. -/
noncomputable def boxSymbol [Fintype ι] (P : ι → ZMod M) : ℂ :=
  ∏ μ, (segmentSymbol ℓ P μ / ℓ)

/-- `V_μ σ_μ = e^{2πi ℓ P_μ / M} - 1`. -/
theorem segmentSymbol_mul_gradSymbol (P : ι → ZMod M) (μ : ι) :
    segmentSymbol ℓ P μ * gradSymbol P μ = ((AddChar.zmod M (P μ) 1 : Circle) : ℂ) ^ ℓ - 1 := by
  rw [segmentSymbol, gradSymbol, geom_sum_mul]

theorem norm_segmentSymbol_le (P : ι → ZMod M) (μ : ι) : ‖segmentSymbol ℓ P μ‖ ≤ ℓ := by
  refine (norm_sum_le _ _).trans ?_
  simp

theorem norm_segmentSymbol_div_le (P : ι → ZMod M) (μ : ι) : ‖segmentSymbol ℓ P μ / ℓ‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    simp
  rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast hℓ)]
  exact norm_segmentSymbol_le ℓ P μ

/-- **The block symbol as the mean over the offsets from the centre of a block**:
`U(P) = ℓ^{-d} ∑_n e_P(⌊ℓ/2⌋ + n)`, `n ∈ blockOffsets ℓ`. -/
theorem boxSymbol_eq_sum [Fintype ι] [DecidableEq ι] (P : ι → ZMod M) :
    boxSymbol ℓ P = ((ℓ : ℂ) ^ Fintype.card ι)⁻¹ * ∑ n ∈ blockOffsets ℓ,
      torusChar M P ((fun _ ↦ ((ℓ / 2 : ℕ) : ZMod M)) + ∑ ν, n ν • Pi.single ν 1) := by
  have hpt (n : ι → ℤ) : ((fun _ ↦ ((ℓ / 2 : ℕ) : ZMod M)) +
      ∑ ν, n ν • Pi.single ν (1 : ZMod M)) = fun μ ↦ (((ℓ / 2 : ℕ) + n μ : ℤ) : ZMod M) := by
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
      smul_zero, sum_ite_eq, mem_univ, ↓reduceIte, zsmul_one]
    rw [Int.cast_add, Int.cast_natCast]
  rw [boxSymbol, prod_div_distrib, prod_const, card_univ, div_eq_inv_mul]
  congr 1
  simp only [hpt, torusChar_intCast]
  rw [blockOffsets, sum_prod_piFinset (Ico (-((ℓ / 2 : ℕ) : ℤ)) ((ℓ : ℤ) - (ℓ / 2 : ℕ)))
    (fun μ j ↦ ((AddChar.zmod M (P μ) 1 : Circle) : ℂ) ^ (((ℓ / 2 : ℕ) : ℤ) + j))]
  refine prod_congr rfl fun μ _ ↦ ?_
  rw [sum_Ico_segment_eq, segmentSymbol]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← zpow_natCast]
  congr 1
  ring

theorem norm_boxSymbol [Fintype ι] (P : ι → ZMod M) :
    ‖boxSymbol ℓ P‖ = ∏ μ, ‖segmentSymbol ℓ P μ / ℓ‖ := by
  rw [boxSymbol, norm_prod]

end Symbols

/-! ### The aliases of a coarse momentum -/

section Class

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N]

theorem two_mul_abs_cast_valMinAbs_le {n : ℕ} [NeZero n] (x : ZMod n) :
    2 * |(x.valMinAbs : ℝ)| ≤ n := by
  have h := ZMod.natAbs_valMinAbs_le x
  have h2 : 2 * x.valMinAbs.natAbs ≤ n := by omega
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast h2

/-- `|e^{2πi k / M} - 1| ≥ 4 |k| / M` for `2 |k| ≤ M` (Jordan's inequality). -/
theorem four_mul_abs_div_le_norm_zmod_intCast_sub_one {M : ℕ} [NeZero M] {k : ℤ}
    (hk : 2 * |(k : ℝ)| ≤ M) :
    4 * |(k : ℝ)| / M ≤ ‖((AddChar.zmod M (k : ZMod M) 1 : Circle) : ℂ) - 1‖ := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have hpi := Real.pi_pos
  have hn : ‖((AddChar.zmod M (k : ZMod M) 1 : Circle) : ℂ) - 1‖ =
      2 * |Real.sin (Real.pi / M * k)| := by
    rw [show (1 : ZMod M) = ((1 : ℤ) : ZMod M) by simp, AddChar.zmod_intCast, Circle.coe_exp,
      mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two,
      Real.norm_eq_abs]
    push_cast
    congr 3
    ring
  rw [hn]
  have hpos : (0 : ℝ) < Real.pi / M := by positivity
  have hy : |Real.pi / M * k| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpos]
    have h1 : |(k : ℝ)| / M ≤ 1 / 2 := by
      rw [div_le_iff₀ hM]
      linarith
    calc Real.pi / M * |(k : ℝ)| = Real.pi * (|(k : ℝ)| / M) := by ring
      _ ≤ Real.pi * (1 / 2) := by gcongr
      _ = Real.pi / 2 := by ring
  have h := two_div_pi_mul_abs_le_abs_sin hy
  rw [abs_mul, abs_of_pos hpos] at h
  have e : 4 * |(k : ℝ)| / M = 2 * (2 / Real.pi * (Real.pi / M * |(k : ℝ)|)) := by
    field_simp
    ring
  rw [e]
  gcongr

variable (ℓ N) in
/-- **The alias index** `k_μ(m)`: `P(p, m)_μ = p_μ + N k_μ(m)` on the representatives in
`(-M/2, M/2]` (`ZMod.valMinAbs`). -/
def classShift (p : ι → ZMod N) (m : ι → ZMod ℓ) (μ : ι) : ℤ :=
  ((classMomentum ℓ N p m μ).valMinAbs - (p μ).valMinAbs) / N

omit [NeZero ℓ] in
theorem valMinAbs_classMomentum (p : ι → ZMod N) (m : ι → ZMod ℓ) (μ : ι) :
    (classMomentum ℓ N p m μ).valMinAbs = (p μ).valMinAbs + N * classShift ℓ N p m μ := by
  have h1 : ((classMomentum ℓ N p m μ).valMinAbs : ZMod N) = p μ := by
    rw [← coarseMomentum_classMomentum p m μ, ← map_intCast (coarseMomentum ℓ N),
      coe_valMinAbs]
  have hdvd : (N : ℤ) ∣ (classMomentum ℓ N p m μ).valMinAbs - (p μ).valMinAbs :=
    (intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by rw [h1, coe_valMinAbs])
  rw [classShift, Int.mul_ediv_cancel' hdvd]
  ring

/-- **The alias index is injective**: `k_μ(m) = k_μ(m')` forces `m_μ = m'_μ`. -/
theorem eq_of_classShift_eq {p : ι → ZMod N} {m m' : ι → ZMod ℓ} {μ : ι}
    (h : classShift ℓ N p m μ = classShift ℓ N p m' μ) : m μ = m' μ := by
  have h1 : (classMomentum ℓ N p m μ).valMinAbs = (classMomentum ℓ N p m' μ).valMinAbs := by
    rw [valMinAbs_classMomentum, valMinAbs_classMomentum, h]
  have h2 : classMomentum ℓ N p m μ = classMomentum ℓ N p m' μ := by
    rw [← coe_valMinAbs (classMomentum ℓ N p m μ), h1, coe_valMinAbs]
  exact eq_of_classMomentum_apply_eq h2

/-- The alias index of the minimal lift vanishes. -/
theorem classShift_eq_zero {p : ι → ZMod N} {m₀ : ι → ZMod ℓ}
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p) (μ : ι) : classShift ℓ N p m₀ μ = 0 := by
  have hs := valMinAbs_mem_Ioc (p μ)
  have hN : (N : ℤ) ≤ ((ℓ * N : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_mul_of_pos_left N (NeZero.pos ℓ)
  have h : (classMomentum ℓ N p m₀ μ).valMinAbs = (p μ).valMinAbs := by
    rw [hm₀, minimalLift, valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
  rw [classShift, h, sub_self, Int.zero_ediv]

/-- **The gradient symbol controls the alias index**: `2 |k_μ(m)| ≤ ℓ |σ_μ(P(p, m))|`. -/
theorem two_mul_abs_classShift_le (p : ι → ZMod N) (m : ι → ZMod ℓ) (μ : ι) :
    2 * |(classShift ℓ N p m μ : ℝ)| ≤ ℓ * ‖gradSymbol (classMomentum ℓ N p m) μ‖ := by
  set t := (classMomentum ℓ N p m μ).valMinAbs
  set s := (p μ).valMinAbs
  set k := classShift ℓ N p m μ
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have ht : (t : ℝ) = s + N * k := by
    rw [show t = s + N * k from valMinAbs_classMomentum p m μ]
    push_cast
    ring
  have hs := two_mul_abs_cast_valMinAbs_le (p μ)
  have htM := two_mul_abs_cast_valMinAbs_le (classMomentum ℓ N p m μ)
  have hσ : 4 * |(t : ℝ)| / ((ℓ * N : ℕ) : ℝ) ≤ ‖gradSymbol (classMomentum ℓ N p m) μ‖ := by
    rw [gradSymbol]
    conv_rhs => rw [← coe_valMinAbs (classMomentum ℓ N p m μ)]
    exact four_mul_abs_div_le_norm_zmod_intCast_sub_one htM
  have hkt : N * |(k : ℝ)| ≤ 2 * |(t : ℝ)| := by
    rcases eq_or_ne k 0 with hk | hk
    · simp only [hk, Int.cast_zero, abs_zero, mul_zero]
      positivity
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      have h1 : N * |(k : ℝ)| - |(s : ℝ)| ≤ |(t : ℝ)| := by
        rw [ht]
        have := abs_sub_abs_le_abs_sub ((N : ℝ) * k) (-(s : ℝ))
        rw [abs_mul, abs_of_pos hN, abs_neg, sub_neg_eq_add, add_comm] at this
        exact this
      nlinarith
  push_cast at hσ
  rw [div_le_iff₀ (by positivity)] at hσ
  nlinarith [norm_nonneg (gradSymbol (classMomentum ℓ N p m) μ)]

/-- `e^{2πi ℓ P_μ / ℓN} = e^{2πi p_μ / N}`: the `ℓ`-th power of the fine step is the coarse
step. -/
theorem zmod_one_pow (P : ZMod (ℓ * N)) :
    ((AddChar.zmod (ℓ * N) P 1 : Circle) : ℂ) ^ ℓ =
      ((AddChar.zmod N (coarseMomentum ℓ N P) 1 : Circle) : ℂ) := by
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h1 : P = ((P.val : ℤ) : ZMod (ℓ * N)) := by simp
  have h2 : ((ℓ : ℕ) : ZMod (ℓ * N)) = ((ℓ * (1 : ℤ) : ℤ) : ZMod (ℓ * N)) := by simp
  have h3 : coarseMomentum ℓ N P = ((P.val : ℤ) : ZMod N) := by
    conv_lhs => rw [h1]
    exact map_intCast _ _
  rw [h2, h3]
  conv_lhs => rw [h1]
  rw [zmod_intCast_mul_intCast]
  simp

/-- **`V σ` is the coarse gradient symbol**: `V_μ(P(p, m)) σ_μ(P(p, m)) = σ_μ(p)` on `(ℤ/N)^ι`. -/
theorem segmentSymbol_mul_gradSymbol_classMomentum (p : ι → ZMod N) (m : ι → ZMod ℓ) (μ : ι) :
    segmentSymbol ℓ (classMomentum ℓ N p m) μ * gradSymbol (classMomentum ℓ N p m) μ =
      gradSymbol p μ := by
  rw [segmentSymbol_mul_gradSymbol, zmod_one_pow, coarseMomentum_classMomentum, gradSymbol]

/-- `|V_μ(m) / ℓ| |k_μ(m)| ≤ 1`. -/
theorem norm_segmentSymbol_div_mul_abs_classShift_le (p : ι → ZMod N) (m : ι → ZMod ℓ) (μ : ι) :
    ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖ * |(classShift ℓ N p m μ : ℝ)| ≤ 1 := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have h1 := two_mul_abs_classShift_le p m μ
  have h2 : ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ‖ *
      ‖gradSymbol (classMomentum ℓ N p m) μ‖ ≤ 2 := by
    rw [← norm_mul, segmentSymbol_mul_gradSymbol_classMomentum]
    exact norm_gradSymbol_le p μ
  rw [norm_div, Complex.norm_natCast]
  have h3 : 0 ≤ ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ‖ := norm_nonneg _
  rw [div_mul_eq_mul_div, div_le_one hℓ]
  nlinarith

/-- **The weight of an alias** `⟨k⟩^{-2}`, `⟨k⟩ = max 1 |k|`. -/
noncomputable def aliasWeight (k : ℤ) : ℝ :=
  (max 1 ((k : ℝ) ^ 2))⁻¹

theorem aliasWeight_pos (k : ℤ) : 0 < aliasWeight k :=
  inv_pos.2 (lt_max_of_lt_left one_pos)

theorem summable_aliasWeight : Summable aliasWeight := by
  have h1 : Summable (fun k : ℤ ↦ 1 / (k : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq 0 1).summable
  refine (h1.add h2).of_nonneg_of_le (fun k ↦ (aliasWeight_pos k).le) fun k ↦ ?_
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk, aliasWeight]
  · have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      nlinarith [abs_nonneg (k : ℝ), sq_abs (k : ℝ)]
    simp [aliasWeight, max_eq_right hk2, hk]

/-- **The alias sum** `K = ∑_{k ∈ ℤ} ⟨k⟩^{-2}`. -/
noncomputable def aliasSum : ℝ :=
  ∑' k : ℤ, aliasWeight k

theorem aliasSum_nonneg : 0 ≤ aliasSum :=
  tsum_nonneg fun k ↦ (aliasWeight_pos k).le

/-- `|V_μ(m) / ℓ|² ≤ ⟨k_μ(m)⟩^{-2}`. -/
theorem sq_norm_segmentSymbol_div_le (p : ι → ZMod N) (m : ι → ZMod ℓ) (μ : ι) :
    ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖ ^ 2 ≤ aliasWeight (classShift ℓ N p m μ) := by
  set x := ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖
  set k := classShift ℓ N p m μ
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := norm_segmentSymbol_div_le ℓ _ μ
  have hxk : x * |(k : ℝ)| ≤ 1 := norm_segmentSymbol_div_mul_abs_classShift_le p m μ
  have hpos : (0 : ℝ) < max 1 ((k : ℝ) ^ 2) := lt_max_of_lt_left one_pos
  refine le_of_mul_le_mul_right ?_ hpos
  rw [aliasWeight, inv_mul_cancel₀ hpos.ne']
  rcases le_total 1 ((k : ℝ) ^ 2) with h | h
  · rw [max_eq_right h, ← sq_abs (k : ℝ), ← mul_pow]
    nlinarith [mul_nonneg hx0 (abs_nonneg (k : ℝ))]
  · rw [max_eq_left h]
    nlinarith

/-- `|U(m)|² ≤ ∏_μ ⟨k_μ(m)⟩^{-2}`. -/
theorem sq_norm_boxSymbol_le [Fintype ι] (p : ι → ZMod N) (m : ι → ZMod ℓ) :
    ‖boxSymbol ℓ (classMomentum ℓ N p m)‖ ^ 2 ≤ ∏ μ, aliasWeight (classShift ℓ N p m μ) := by
  rw [norm_boxSymbol, ← prod_pow]
  exact prod_le_prod₀ (fun μ _ ↦ by positivity) fun μ _ ↦ sq_norm_segmentSymbol_div_le p m μ

/-- **The aliases are summable uniformly**: `∑_m ∏_μ ⟨k_μ(m)⟩^{-2} ≤ K^d`. -/
theorem sum_prod_aliasWeight_le [Fintype ι] [DecidableEq ι] (p : ι → ZMod N) :
    ∑ m : ι → ZMod ℓ, ∏ μ, aliasWeight (classShift ℓ N p m μ) ≤ aliasSum ^ Fintype.card ι := by
  have e : ∀ m : ι → ZMod ℓ, ∏ μ, aliasWeight (classShift ℓ N p m μ) =
      ∏ μ, aliasWeight (classShift ℓ N p (fun _ ↦ m μ) μ) := fun _ ↦ rfl
  simp only [e]
  rw [← Fintype.prod_sum (fun μ (j : ZMod ℓ) ↦ aliasWeight (classShift ℓ N p (fun _ ↦ j) μ)),
    ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun μ _ ↦ sum_nonneg fun j _ ↦ (aliasWeight_pos _).le) fun μ _ ↦ ?_
  have hinj : Set.InjOn (fun j : ZMod ℓ ↦ classShift ℓ N p (fun _ ↦ j) μ)
      ((univ : Finset (ZMod ℓ)) : Set (ZMod ℓ)) :=
    fun j _ j' _ h ↦ eq_of_classShift_eq (m := fun _ ↦ j) (m' := fun _ ↦ j') h
  rw [← sum_image (f := aliasWeight) hinj]
  exact summable_aliasWeight.sum_le_tsum _ fun k _ ↦ (aliasWeight_pos k).le

/-! ### The bounds at the minimal lift and the gap -/

variable {p : ι → ZMod N} {m₀ : ι → ZMod ℓ}

/-- `|σ'(m₀)|² = ℓ² |σ(P(p, m₀))|² ≤ d π²`. -/
theorem sq_mul_sum_norm_gradSymbol_le [Fintype ι]
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p) :
    (ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m₀) μ‖ ^ 2 ≤
      Fintype.card ι * Real.pi ^ 2 := by
  rw [hm₀]
  exact sq_mul_sum_norm_zmod_minimalLift_sub_one_sq_le p

/-- `2/π ≤ |V_μ(m₀) / ℓ|`. -/
theorem two_div_pi_le_norm_segmentSymbol_div
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p) (μ : ι) :
    2 / Real.pi ≤ ‖segmentSymbol ℓ (classMomentum ℓ N p m₀) μ / ℓ‖ := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hs := two_mul_abs_cast_valMinAbs_le (p μ)
  have hk : 2 * ℓ * |((p μ).valMinAbs : ℝ)| ≤ ((ℓ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h := two_mul_div_pi_le_norm_sum_zmod (L := ℓ) (M := ℓ * N) _ hk
  have e : ∑ t : Fin ℓ, ((AddChar.zmod (ℓ * N) (((p μ).valMinAbs : ℤ) : ZMod (ℓ * N))
      ((t : ℕ) : ZMod (ℓ * N)) : Circle) : ℂ) = segmentSymbol ℓ (classMomentum ℓ N p m₀) μ := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ ((AddChar.zmod (ℓ * N)
      (((p μ).valMinAbs : ℤ) : ZMod (ℓ * N)) ((t : ℕ) : ZMod (ℓ * N)) : Circle) : ℂ)) ℓ,
      segmentSymbol, hm₀]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one]
    rfl
  rw [e] at h
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ hℓ]
  calc 2 / Real.pi * ℓ = 2 * ℓ / Real.pi := by ring
    _ ≤ _ := h

/-- `|U(m₀)| ≥ (2/π)^d`. -/
theorem two_div_pi_pow_le_norm_boxSymbol [Fintype ι]
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p) :
    (2 / Real.pi) ^ Fintype.card ι ≤ ‖boxSymbol ℓ (classMomentum ℓ N p m₀)‖ := by
  rw [norm_boxSymbol, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun μ _ ↦ two_div_pi_le_norm_segmentSymbol_div hm₀ μ

/-- **The gap**: `ℓ² |σ(P(p, m))|² ≥ 4` for `m ≠ m₀`. -/
theorem four_le_sq_mul_sum_norm_gradSymbol [Fintype ι]
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p)
    {m : ι → ZMod ℓ} (hm : m ≠ m₀) :
    4 ≤ (ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2 := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hm
  have hk : classShift ℓ N p m μ ≠ 0 := fun h ↦
    hμ (eq_of_classShift_eq (h.trans (classShift_eq_zero hm₀ μ).symm))
  have hk1 : (1 : ℝ) ≤ |(classShift ℓ N p m μ : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  have h := two_mul_abs_classShift_le p m μ
  have hσ : 2 ≤ (ℓ : ℝ) * ‖gradSymbol (classMomentum ℓ N p m) μ‖ := by linarith
  have hle : ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2 ≤
      ∑ ν, ‖gradSymbol (classMomentum ℓ N p m) ν‖ ^ 2 :=
    single_le_sum (f := fun ν ↦ ‖gradSymbol (classMomentum ℓ N p m) ν‖ ^ 2)
      (fun ν _ ↦ by positivity) (mem_univ μ)
  have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle hℓ]

/-- **The first alias sum** (CMP 95 (1.86)): `∑_{m ≠ m₀} |U|² / (ℓ² |σ|²)² ≤ K^d / 16`. -/
theorem sum_erase_sq_norm_boxSymbol_div_le [Fintype ι] [DecidableEq ι]
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p) :
    ∑ m ∈ univ.erase m₀, ‖boxSymbol ℓ (classMomentum ℓ N p m)‖ ^ 2 /
        ((ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2) ^ 2 ≤
      aliasSum ^ Fintype.card ι / 16 := by
  calc ∑ m ∈ univ.erase m₀, ‖boxSymbol ℓ (classMomentum ℓ N p m)‖ ^ 2 /
        ((ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2) ^ 2
      ≤ ∑ m ∈ univ.erase m₀, (∏ μ, aliasWeight (classShift ℓ N p m μ)) / 16 := by
        refine sum_le_sum fun m hm ↦ ?_
        have hg := four_le_sq_mul_sum_norm_gradSymbol hm₀ (ne_of_mem_erase hm)
        have hU := sq_norm_boxSymbol_le p m
        have hw : 0 ≤ ∏ μ, aliasWeight (classShift ℓ N p m μ) :=
          prod_nonneg fun μ _ ↦ (aliasWeight_pos _).le
        calc ‖boxSymbol ℓ (classMomentum ℓ N p m)‖ ^ 2 /
              ((ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2) ^ 2
            ≤ (∏ μ, aliasWeight (classShift ℓ N p m μ)) / 4 ^ 2 :=
              div_le_div₀ hw hU (by norm_num) (pow_le_pow_left₀ (by norm_num) hg 2)
          _ = (∏ μ, aliasWeight (classShift ℓ N p m μ)) / 16 := by norm_num
    _ ≤ ∑ m, (∏ μ, aliasWeight (classShift ℓ N p m μ)) / 16 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun m _ _ ↦
          div_nonneg (prod_nonneg fun μ _ ↦ (aliasWeight_pos _).le) (by norm_num)
    _ ≤ aliasSum ^ Fintype.card ι / 16 := by
        rw [← sum_div]
        gcongr
        exact sum_prod_aliasWeight_le p

/-- **The second alias sum** (CMP 95 (1.87)):
`∑_{m ≠ m₀} |U|² ∑_μ |V_μ / ℓ|² / (ℓ² |σ|²) ≤ d K^d / 4`. -/
theorem sum_erase_sq_norm_boxSymbol_mul_div_le [Fintype ι] [DecidableEq ι]
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p) :
    ∑ m ∈ univ.erase m₀, ‖boxSymbol ℓ (classMomentum ℓ N p m)‖ ^ 2 *
        (∑ μ, ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖ ^ 2) /
        ((ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2) ≤
      Fintype.card ι * aliasSum ^ Fintype.card ι / 4 := by
  calc ∑ m ∈ univ.erase m₀, ‖boxSymbol ℓ (classMomentum ℓ N p m)‖ ^ 2 *
        (∑ μ, ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖ ^ 2) /
        ((ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2)
      ≤ ∑ m ∈ univ.erase m₀, Fintype.card ι * (∏ μ, aliasWeight (classShift ℓ N p m μ)) / 4 := by
        refine sum_le_sum fun m hm ↦ ?_
        have hg := four_le_sq_mul_sum_norm_gradSymbol hm₀ (ne_of_mem_erase hm)
        have hU := sq_norm_boxSymbol_le p m
        have hV : ∑ μ, ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖ ^ 2 ≤ Fintype.card ι := by
          calc ∑ μ, ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖ ^ 2 ≤ ∑ _μ : ι, (1 : ℝ) :=
                sum_le_sum fun μ _ ↦ by
                  have h1 := norm_segmentSymbol_div_le ℓ (classMomentum ℓ N p m) μ
                  have h0 := norm_nonneg (segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ)
                  nlinarith
            _ = Fintype.card ι := by simp
        have hw : 0 ≤ ∏ μ, aliasWeight (classShift ℓ N p m μ) :=
          prod_nonneg fun μ _ ↦ (aliasWeight_pos _).le
        calc ‖boxSymbol ℓ (classMomentum ℓ N p m)‖ ^ 2 *
              (∑ μ, ‖segmentSymbol ℓ (classMomentum ℓ N p m) μ / ℓ‖ ^ 2) /
              ((ℓ : ℝ) ^ 2 * ∑ μ, ‖gradSymbol (classMomentum ℓ N p m) μ‖ ^ 2)
            ≤ (∏ μ, aliasWeight (classShift ℓ N p m μ)) * Fintype.card ι / 4 :=
              div_le_div₀ (mul_nonneg hw (Nat.cast_nonneg _))
                (mul_le_mul hU hV (sum_nonneg fun μ _ ↦ by positivity) hw) (by norm_num) hg
          _ = Fintype.card ι * (∏ μ, aliasWeight (classShift ℓ N p m μ)) / 4 := by ring
    _ ≤ ∑ m, Fintype.card ι * (∏ μ, aliasWeight (classShift ℓ N p m μ)) / 4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun m _ _ ↦
          div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (prod_nonneg fun μ _ ↦ (aliasWeight_pos _).le)) (by norm_num)
    _ ≤ Fintype.card ι * aliasSum ^ Fintype.card ι / 4 := by
        rw [← sum_div, ← mul_sum]
        gcongr
        exact sum_prod_aliasWeight_le p

/-- **The zero mode**: if `σ(P(p, m₀)) = 0`, then `U(P(p, m)) = 0` for `m ≠ m₀`. -/
theorem boxSymbol_eq_zero_of_gradSymbol_eq_zero [Fintype ι]
    (hm₀ : classMomentum ℓ N p m₀ = minimalLift ℓ N p)
    (h0 : ∀ μ, gradSymbol (classMomentum ℓ N p m₀) μ = 0) {m : ι → ZMod ℓ} (hm : m ≠ m₀) :
    boxSymbol ℓ (classMomentum ℓ N p m) = 0 := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hm
  have hk : classShift ℓ N p m μ ≠ 0 := fun h ↦
    hμ (eq_of_classShift_eq (h.trans (classShift_eq_zero hm₀ μ).symm))
  have hk1 : (1 : ℝ) ≤ |(classShift ℓ N p m μ : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  have hσ : gradSymbol (classMomentum ℓ N p m) μ ≠ 0 := by
    intro h
    have := two_mul_abs_classShift_le p m μ
    rw [h, norm_zero, mul_zero] at this
    linarith
  have hb : gradSymbol p μ = 0 := by
    rw [← segmentSymbol_mul_gradSymbol_classMomentum p m₀ μ, h0 μ, mul_zero]
  have hV : segmentSymbol ℓ (classMomentum ℓ N p m) μ = 0 := by
    have := segmentSymbol_mul_gradSymbol_classMomentum p m μ
    rw [hb] at this
    exact (mul_eq_zero.1 this).resolve_right hσ
  rw [boxSymbol]
  exact prod_eq_zero (mem_univ μ) (by rw [hV, zero_div])

end Class

end LatticeGauge.Abelian
