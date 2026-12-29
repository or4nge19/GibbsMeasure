/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceForm
public import GibbsMeasure.Model.LatticeGauge.ParameterCube
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerLinear
public import GibbsMeasure.Model.LatticeGauge.CosCubePartition
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.CubicSmoothstep

/-!
# Weakened straight-line minimiser kernels

The weakened photon kernels of MBM1 §5, for one straight-line step of side `n` from the coarse
torus `(ℤ/N)^ι` to the fine torus `(ℤ/n N)^ι`, with parameter cubes of half-side `n M` (fine
units; `M` coarse units) about the cube centres `n M c + ⌊n M/2⌋` (`fineCenter`, MBM1's centres
`c ∈ M ℤ³`), `c ∈ (ℤ/K)^ι`, `N = M K`, `K ≥ 2`.

* **MBM1's row cutoff** `linkCutoff c b = χ_c(b) = ∏_ν φ((x_b - c)_ν / M)` (MBM1.tex:1131–1147):
  `φ(t) = ϑ(2(3/4 - |t|))` the cubic smoothstep bump (`Real.smoothstepBump`), `x_b` the midpoint
  of the fine link `b`. On the circle the bumps of the corners sum to `1`
  (`sum_smoothstepBump_valMinAbs_sub_cubeCorner_eq_one`, from `ϑ(r) + ϑ(1 - r) = 1`), so the
  cutoffs are nonnegative and sum to `1` (`sum_linkCutoff_eq_one`, `n M ≥ 2`; at most `1` always,
  `sum_linkCutoff_le_one`); if `χ_c(b) ≠ 0`, both ends of `b` lie in the parameter cube of `c`
  (`inParamCube_of_linkCutoff_ne_zero`). MBM1 (photon-cutoff-differences) at MBM1's constants,
  `n M ≥ 8`: `|∂χ_c| ≤ 3 / M` (`abs_linkCutoff_add_single_sub_le`), `|χ_c(b + r) - χ_c(b)| ≤
  3 |r|₁ / M` (`abs_linkCutoff_add_intCast_sub_le`), and `|∂_α χ_c(b + r) - ∂_α χ_c(b)| ≤
  (24 |r_α| + 9 ∑_{σ ≠ α} |r_σ|) / M²` (`abs_linkCutoff_add_single_sub_sub_le`), lengths in fine
  units with MBM1's `M` the fine half-side `n M`; for `d = 3` these give `9 |r| / M`, `42 |r| / M²`.
* **The parameters of a column** `minimizerParams c b'`: the parameter cubes met by the
  rectilinear paths from the centre `c` to the block centres of the two ends of the coarse link
  `b'`; when the cutoff of `c` does not vanish at `b`, there are at most
  `n_P (1 + d(b, b') / M)` of them (`card_minimizerParams_le`).
* **The weight** `w(b, b'; s) = ∑_c χ_c(b) ∏_{a ∈ P'(c, b')} s_a` (`minimizerWeight`): `1` at
  `s = 1`, and at most `exp (n_P log R (1 + d(z, z') / M))` on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`
  (`norm_minimizerWeight_le`).
* **The weakened kernel** `H(s)(b, b') = H(b, b') w(b, b'; s)` (`weakenedLineMinimizer`): at
  `s = 1` it is `H` (`weakenedLineMinimizer_one`), and on the polydisc with
  `n_P log R ≤ γ M / 2` it decays at half the rate `γ`, with the loss `R^{n_P}`, uniformly in the
  side and the torus (`exists_norm_weakenedLineMinimizer_le`; MBM1
  (photon-weakened-regularity), zeroth kernel).
* **Regularity** (MBM1 (photon-weakened-regularity)): for `n M ≥ 9` only the at most `3^d`
  parameter cubes of a site contribute (`mem_paramCubesMeeting_of_linkCutoff_ne_zero`,
  `card_paramCubesMeeting_singleton_le`); each column
  product is at most `R^{n_P} e^{γ d(z, z') / 2}` (`norm_prod_le_pow_mul_exp`,
  `norm_prod_minimizerParams_le`); the weight has first differences `O(1 / (n M))` and mixed
  second differences `O(1 / (n M)²)` times that loss
  (`exists_norm_minimizerWeight_add_single_sub_le`, `exists_norm_minimizerWeight_second_le`).
  With the discrete product rule (`mul_sub_weakenedLineMinimizer_eq`) and telescoping along unit
  steps (`norm_add_intCast_sub_le`), the first differences
  (`exists_norm_mul_sub_weakenedLineMinimizer_le`) and the `θ`-Hölder differences over one coarse
  unit (`exists_norm_sub_mul_sub_weakenedLineMinimizer_le`) of `H(s)` obey the bounds of `H`,
  with the loss `R^{n_P}` and half the rate.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section CircleCutoff

variable {s K m : ℕ}

/-- **The offsets from the cube corners** on the circle `ℤ/m`, `m = s K`: the offset of `x` from
the corner `s k` is `ρ + s j`, `ρ = x.val % s`, with `j ≡ ⌊x.val / s⌋ - k (mod K)`. -/
theorem exists_valMinAbs_sub_cubeCorner_eq [NeZero m] [NeZero K] (hm : s * K = m) (x : ZMod m)
    (k : ZMod K) : ∃ j : ℤ, (x - cubeCorner s m k).valMinAbs = ((x.val % s : ℕ) : ℤ) + s * j ∧
      (j : ZMod K) = ((x.val / s : ℕ) : ZMod K) - k := by
  have hxv : x.val = s * (x.val / s) + x.val % s := (Nat.div_add_mod _ _).symm
  generalize x.val / s = q at hxv ⊢
  generalize x.val % s = ρ at hxv ⊢
  have hx : x - cubeCorner s m k = ((((ρ : ℕ) : ℤ) + s * ((q : ℤ) - k.val) : ℤ) : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, hxv]
    rw [cubeCorner]
    push_cast
    ring
  have hV := (ZMod.coe_valMinAbs (x - cubeCorner s m k)).trans hx
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hV
  refine ⟨(q : ℤ) - k.val - K * l, ?_, ?_⟩
  · have hmZ : (m : ℤ) = s * K := by rw [← hm, Nat.cast_mul]
    rw [hmZ] at hl
    linear_combination -hl
  · have hk : ((k.val : ℤ) : ZMod K) = k := by simp
    push_cast [hk]
    rw [ZMod.natCast_self]
    ring

/-- **Only the two nearest corners carry the bump**: on the circle `ℤ/m`, `m = s K`, `K ≥ 2`,
`0 ≤ δ ≤ 1/2`, the bumps `φ((x - s k)_min + δ) / s)` sum to `φ(τ) + φ_{q+1}`, `τ = (ρ + δ)/s`,
`ρ = x.val % s`, `q = ⌊x.val / s⌋`, where the bump of `q + 1` is `φ(τ - 1)`, or else `0` at a
corner antipodal to `x` (`K = 2`, `ρ = 0`). -/
theorem sum_smoothstepBump_valMinAbs_sub_cubeCorner_eq_add [NeZero m] [NeZero K]
    (hm : s * K = m) (hK : 2 ≤ K) (x : ZMod m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ∑ k : ZMod K, Real.smoothstepBump ((((x - cubeCorner s m k).valMinAbs : ℝ) + δ) / s) =
      Real.smoothstepBump (((x.val % s : ℕ) + δ) / s) +
        Real.smoothstepBump ((((x - cubeCorner s m ((x.val / s : ℕ) + 1 : ZMod K)).valMinAbs : ℝ)
          + δ) / s) ∧
      (Real.smoothstepBump ((((x - cubeCorner s m ((x.val / s : ℕ) + 1 : ZMod K)).valMinAbs : ℝ)
          + δ) / s) = Real.smoothstepBump (((x.val % s : ℕ) + δ) / s - 1) ∨
        (Real.smoothstepBump ((((x - cubeCorner s m ((x.val / s : ℕ) + 1 : ZMod K)).valMinAbs :
          ℝ) + δ) / s) = 0 ∧ x.val % s = 0)) := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [← hm, h, zero_mul])
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hmZ : (m : ℤ) = s * K := by rw [← hm, Nat.cast_mul]
  have hρ : x.val % s < s := Nat.mod_lt _ hs
  have hρZ : ((x.val % s : ℕ) : ℤ) < s := by exact_mod_cast hρ
  have hρ0 : (0 : ℤ) ≤ ((x.val % s : ℕ) : ℤ) := Nat.cast_nonneg _
  have hm0 : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  have hK2 : (2 * s : ℤ) ≤ m := by rw [hmZ]; nlinarith
  set f : ZMod K → ℝ := fun k ↦
    Real.smoothstepBump ((((x - cubeCorner s m k).valMinAbs : ℝ) + δ) / s) with hf_def
  set τ : ℝ := ((x.val % s : ℕ) + δ) / s with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ < 1 := by
    rw [hτ, div_lt_one hsR]
    have : ((x.val % s : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast hρ
    linarith
  have hf : ∀ k, ∃ j : ℤ, f k = Real.smoothstepBump (τ + j) ∧
      (j : ZMod K) = ((x.val / s : ℕ) : ZMod K) - k ∧
      -(m : ℤ) < (((x.val % s : ℕ) : ℤ) + s * j) * 2 ∧ (((x.val % s : ℕ) : ℤ) + s * j) * 2 ≤ m :=
    fun k ↦ by
    obtain ⟨j, hj, hjk⟩ := exists_valMinAbs_sub_cubeCorner_eq hm x k
    have hb := ZMod.valMinAbs_mem_Ioc (x - cubeCorner s m k)
    rw [hj] at hb
    refine ⟨j, ?_, hjk, hb.1, hb.2⟩
    simp only [hf_def, hj, hτ]
    congr 1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  set k₁ : ZMod K := ((x.val / s : ℕ) : ZMod K)
  have h12 : k₁ ≠ k₁ + 1 := by
    have : Fact (1 < K) := ⟨by omega⟩
    simp
  have hrest : ∀ k, k ≠ k₁ ∧ k ≠ k₁ + 1 → f k = 0 := by
    rintro k ⟨h1, h2⟩
    obtain ⟨j, hfk, hjk, -, -⟩ := hf k
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact h1 (sub_eq_zero.1 (by simpa using hjk.symm)).symm
    have hj1 : j ≠ -1 := by
      rintro rfl
      apply h2
      have : (-1 : ZMod K) = k₁ - k := by simpa using hjk
      linear_combination this
    rw [hfk]
    refine Real.smoothstepBump_eq_zero ?_
    rcases (by omega : 1 ≤ j ∨ j ≤ -2) with h | h
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (j : ℝ) ≤ -2 := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
  have hk₁ : f k₁ = Real.smoothstepBump τ := by
    obtain ⟨j, hfk, hjk, hlo, hhi⟩ := hf k₁
    rw [sub_self] at hjk
    obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j K).1 hjk
    have hl : l = 0 := by
      rcases lt_trichotomy l 0 with h | h | h
      · have : (s : ℤ) * (K * l) ≤ -m := by rw [hmZ]; nlinarith
        linarith
      · exact h
      · have : (m : ℤ) ≤ s * (K * l) := by rw [hmZ]; nlinarith
        linarith
    simpa [hl] using hfk
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_eq_add k₁ (k₁ + 1) h12 hrest, hk₁]
  · obtain ⟨j, hfk, hjk, hlo, hhi⟩ := hf (k₁ + 1)
    have hjk' : ((j + 1 : ℤ) : ZMod K) = 0 := by push_cast; rw [hjk]; ring
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 hjk'
    rcases lt_trichotomy l 0 with h | h | h
    · exfalso
      have : (s : ℤ) * j ≤ -m - s := by
        have : j = K * l - 1 := by linarith
        rw [this, hmZ]; nlinarith
      linarith
    · left
      have : j = -1 := by rw [h, mul_zero] at hl; linarith
      change f (k₁ + 1) = _
      rw [hfk, this]
      congr 1
      simp only [Int.cast_neg, Int.cast_one]
      ring
    · right
      have hj : (s : ℤ) * j ≥ m - s := by
        have : j = K * l - 1 := by linarith
        rw [this, hmZ]; nlinarith
      have hρ' : ((x.val % s : ℕ) : ℤ) ≤ 0 := by linarith
      refine ⟨?_, by omega⟩
      change f (k₁ + 1) = 0
      rw [hfk]
      refine Real.smoothstepBump_eq_zero ?_
      have hj1 : (1 : ℤ) ≤ j := by
        by_contra hc
        have : (s : ℤ) * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsZ.le (by omega)
        linarith
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- **MBM1's bumps of the corners sum to at most `1`** on the circle `ℤ/m`, `m = s K`, `K ≥ 2`,
`0 ≤ δ ≤ 1/2`. -/
theorem sum_smoothstepBump_valMinAbs_sub_cubeCorner_le_one [NeZero m] [NeZero K]
    (hm : s * K = m) (hK : 2 ≤ K) (x : ZMod m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ∑ k : ZMod K, Real.smoothstepBump ((((x - cubeCorner s m k).valMinAbs : ℝ) + δ) / s) ≤ 1 := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [← hm, h, zero_mul])
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨h, h2⟩ := sum_smoothstepBump_valMinAbs_sub_cubeCorner_eq_add hm hK x hδ0 hδ1
  have hρ : ((x.val % s : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast Nat.mod_lt _ hs
  have hτ1 : ((x.val % s : ℕ) + δ) / s ≤ (1 : ℝ) := by rw [div_le_one hsR]; linarith
  have hsum := Real.smoothstepBump_add_smoothstepBump_sub_one (by positivity) hτ1
  rw [h]
  rcases h2 with h2 | ⟨h2, -⟩
  · rw [h2, hsum]
  · rw [h2]
    linarith [Real.smoothstepBump_nonneg (((x.val % s : ℕ) + δ) / s - 1)]

/-- **MBM1's partition of unity on the circle** (MBM1.tex:1137–1140, `∑_j φ(t - j) = 1`): on
`ℤ/m`, `m = s K`, `s, K ≥ 2`, the bumps `φ(((x - s k)_min + δ) / s)` of the corners `k`,
`0 ≤ δ ≤ 1/2`, sum to `1`. -/
theorem sum_smoothstepBump_valMinAbs_sub_cubeCorner_eq_one [NeZero m] [NeZero K]
    (hm : s * K = m) (hs : 2 ≤ s) (hK : 2 ≤ K) (x : ZMod m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    ∑ k : ZMod K, Real.smoothstepBump ((((x - cubeCorner s m k).valMinAbs : ℝ) + δ) / s) = 1 := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨h, h2⟩ := sum_smoothstepBump_valMinAbs_sub_cubeCorner_eq_add hm hK x hδ0 hδ1
  have hρ : ((x.val % s : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast Nat.mod_lt _ (by omega)
  have hτ1 : ((x.val % s : ℕ) + δ) / s ≤ (1 : ℝ) := by
    rw [div_le_one (by linarith)]; linarith
  have hsum := Real.smoothstepBump_add_smoothstepBump_sub_one (by positivity) hτ1
  rw [h]
  rcases h2 with h2 | ⟨h2, h0⟩
  · rw [h2, hsum]
  · have hz : Real.smoothstepBump (((x.val % s : ℕ) + δ) / s - 1) = 0 := by
      refine Real.smoothstepBump_eq_zero ?_
      rw [h0, Nat.cast_zero, zero_add]
      have : δ / s ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      rw [abs_of_neg (by linarith)]
      linarith
    rw [h2]
    linarith

/-- **Near the bump the representative does not matter**: on `ℤ/m`, `m ≥ 2 s`, `s ≥ 8`, for an
integer representative `z` of `Z` with `-m - 4 < 2 z ≤ m`, `φ((Z_min + δ)/s) = φ((z + δ)/s)`,
`0 ≤ δ ≤ 1/2` (the two representatives differ only where both bumps vanish). -/
theorem smoothstepBump_valMinAbs_eq_of_intCast_eq [NeZero m] (hsm : 2 * s ≤ m) (hs : 8 ≤ s)
    {Z : ZMod m} {z : ℤ} (hz : (z : ZMod m) = Z) (hlo : -(m : ℤ) - 4 < 2 * z) (hhi : 2 * z ≤ m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    Real.smoothstepBump (((Z.valMinAbs : ℝ) + δ) / s) =
      Real.smoothstepBump (((z : ℝ) + δ) / s) := by
  have hb := ZMod.valMinAbs_mem_Ioc Z
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z Z.valMinAbs m).1
    (hz.trans (ZMod.coe_valMinAbs Z).symm)
  have hsR : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hsm' : (2 * s : ℝ) ≤ m := by exact_mod_cast hsm
  have hm0 : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  rcases lt_trichotomy l 0 with h | h | h
  · exfalso
    have : (m : ℤ) * l ≤ -m := by nlinarith
    linarith [hb.1]
  · rw [h, mul_zero, sub_eq_zero] at hl
    rw [hl]
  · have hml : (m : ℤ) ≤ m * l := by nlinarith
    have h1 : 2 * z ≤ -(m : ℤ) := by linarith [hb.2]
    have h2 : (m : ℤ) - 4 < 2 * Z.valMinAbs := by linarith
    have h1' : (2 * z : ℝ) ≤ -m := by exact_mod_cast h1
    have h2' : (m : ℝ) - 4 < 2 * Z.valMinAbs := by exact_mod_cast h2
    have hsR0 : (0 : ℝ) < s := by linarith
    rw [Real.smoothstepBump_eq_zero, Real.smoothstepBump_eq_zero] <;>
      rw [abs_div, abs_of_pos hsR0, le_div_iff₀ hsR0]
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- **A common representative for three consecutive sites**: on `ℤ/m`, `m ≥ 2 s`, `s ≥ 8`, the
bumps at `W, W + 1, W + 2` are those of `z, z + 1, z + 2` for one integer `z`. -/
theorem exists_smoothstepBump_valMinAbs_add_natCast_eq [NeZero m] (hsm : 2 * s ≤ m) (hs : 8 ≤ s)
    (W : ZMod m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) : ∃ z : ℤ, ∀ k : ℕ, k ≤ 2 →
      Real.smoothstepBump ((((W + k).valMinAbs : ℝ) + δ) / s) =
        Real.smoothstepBump (((z : ℝ) + k + δ) / s) := by
  have hb := ZMod.valMinAbs_mem_Ioc W
  have hm4 : (16 : ℤ) ≤ m := by exact_mod_cast (by omega : 16 ≤ m)
  by_cases hc : 2 * (W.valMinAbs + 2) ≤ m
  · refine ⟨W.valMinAbs, fun k hk ↦ ?_⟩
    have hk' : (k : ℤ) ≤ 2 := by exact_mod_cast hk
    rw [smoothstepBump_valMinAbs_eq_of_intCast_eq (z := W.valMinAbs + k) hsm hs (by simp)
      (by linarith [hb.1]) (by linarith) hδ0 hδ1]
    congr 1
    push_cast
    ring
  · refine ⟨W.valMinAbs - m, fun k hk ↦ ?_⟩
    have hk' : (k : ℤ) ≤ 2 := by exact_mod_cast hk
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg _
    rw [smoothstepBump_valMinAbs_eq_of_intCast_eq (z := W.valMinAbs - m + k) hsm hs (by simp)
      (by linarith) (by linarith [hb.2]) hδ0 hδ1]
    congr 1
    push_cast
    ring

/-- **MBM1: `|φ'| ≤ 3`, on the lattice**: one unit step on `ℤ/m`, `m ≥ 2 s`, `s ≥ 8`, changes
the bump `φ((W_min + δ)/s)` by at most `3 / s`. -/
theorem abs_smoothstepBump_valMinAbs_add_one_sub_le [NeZero m] (hsm : 2 * s ≤ m) (hs : 8 ≤ s)
    (W : ZMod m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.smoothstepBump ((((W + 1).valMinAbs : ℝ) + δ) / s) -
      Real.smoothstepBump (((W.valMinAbs : ℝ) + δ) / s)| ≤ 3 / s := by
  obtain ⟨z, hz⟩ := exists_smoothstepBump_valMinAbs_add_natCast_eq hsm hs W hδ0 hδ1
  have h1 := hz 1 (by norm_num)
  have h0 := hz 0 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero, add_zero] at h1 h0
  rw [h1, h0]
  have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  calc _ ≤ 3 * |((z : ℝ) + 1 + δ) / s - ((z : ℝ) + δ) / s| := Real.abs_smoothstepBump_sub_le _ _
    _ = 3 / s := by
      rw [← sub_div, show (z : ℝ) + 1 + δ - (z + δ) = 1 by ring, abs_div, abs_one,
        abs_of_pos hsR]
      ring

/-- **MBM1: `φ'` is `24`-Lipschitz, on the lattice**: the second difference of the bump
`φ((W_min + δ)/s)` on `ℤ/m`, `m ≥ 2 s`, `s ≥ 8`, is at most `24 / s²`. -/
theorem abs_smoothstepBump_valMinAbs_second_le [NeZero m] (hsm : 2 * s ≤ m) (hs : 8 ≤ s)
    (W : ZMod m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.smoothstepBump ((((W + 1 + 1).valMinAbs : ℝ) + δ) / s) -
        Real.smoothstepBump ((((W + 1).valMinAbs : ℝ) + δ) / s) -
      (Real.smoothstepBump ((((W + 1).valMinAbs : ℝ) + δ) / s) -
        Real.smoothstepBump (((W.valMinAbs : ℝ) + δ) / s))| ≤ 24 / s ^ 2 := by
  obtain ⟨z, hz⟩ := exists_smoothstepBump_valMinAbs_add_natCast_eq hsm hs W hδ0 hδ1
  have h2 := hz 2 le_rfl
  have h1 := hz 1 (by norm_num)
  have h0 := hz 0 (by norm_num)
  rw [show W + ((2 : ℕ) : ZMod m) = W + 1 + 1 by push_cast; ring] at h2
  simp only [Nat.cast_one, Nat.cast_zero, add_zero] at h1 h0
  rw [h2, h1, h0]
  have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have e2 : ((z : ℝ) + (2 : ℕ) + δ) / s = ((z : ℝ) + 1 + δ) / s + 1 / s := by push_cast; ring
  have e1 : ((z : ℝ) + 1 + δ) / s = ((z : ℝ) + δ) / s + 1 / s := by ring
  have h := Real.abs_smoothstepBump_sub_sub_le (((z : ℝ) + 1 + δ) / s) (((z : ℝ) + δ) / s) (1 / s)
  rw [← e2, ← e1] at h
  refine h.trans (le_of_eq ?_)
  rw [← sub_div, show (z : ℝ) + 1 + δ - (z + δ) = 1 by ring, abs_div, abs_one, abs_of_pos hsR]
  ring

/-- **Telescoping along unit steps**: if `|f (z + 1) - f z| ≤ B` for all `z`, then
`|f (z + k) - f z| ≤ |k| B` for every integer `k`. -/
theorem abs_add_intCast_sub_le_of_abs_add_one_sub_le {G : Type*} [AddGroupWithOne G]
    {f : G → ℝ} {B : ℝ} (hB : ∀ z, |f (z + 1) - f z| ≤ B) (z : G) (k : ℤ) :
    |f (z + k) - f z| ≤ |(k : ℝ)| * B := by
  have hnat : ∀ (z : G) (k : ℕ), |f (z + k) - f z| ≤ k * B := by
    intro z k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← add_assoc]
      calc |f (z + k + 1) - f z| ≤ |f (z + k + 1) - f (z + k)| + |f (z + k) - f z| :=
            abs_sub_le _ _ _
        _ ≤ B + k * B := add_le_add (hB _) ih
        _ = (k + 1) * B := by ring
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using hnat z k
  · have := hnat (z - k) k
    rw [sub_add_cancel, abs_sub_comm] at this
    simpa [sub_eq_add_neg] using this

end CircleCutoff

section Cutoff

variable {n N M K : ℕ}

variable (n M) in
/-- The centre `n M c + ⌊n M / 2⌋` of the cube `c` on the fine torus: the centre of the parameter
cube of `c` (`InParamCube`), MBM1's centre `c ∈ M ℤ³` in the carrier's grid. -/
def fineCenter (c : ι → ZMod K) : ι → ZMod (n * N) :=
  fun ν ↦ cubeCorner (n * M) (n * N) (c ν) + ((n * M / 2 : ℕ) : ZMod (n * N))

omit [Fintype ι] [LinearOrder ι] in
theorem sub_fineCenter_apply (x : ι → ZMod (n * N)) (c : ι → ZMod K) (ν : ι) :
    x ν - fineCenter n M c ν =
      x ν - ((n * M / 2 : ℕ) : ZMod (n * N)) - cubeCorner (n * M) (n * N) (c ν) := by
  rw [fineCenter, sub_sub, add_comm (cubeCorner _ _ _)]

omit [Fintype ι] in
/-- The coordinates of the midpoint shift `e_μ / 2` lie in `[0, 1/2]`. -/
theorem single_half_mem_Icc (μ ν : ι) :
    (Pi.single μ (1 / 2) : ι → ℝ) ν ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rcases eq_or_ne ν μ with rfl | h <;> norm_num [Pi.single_apply, *]

variable (n M) in
/-- **MBM1's row cutoff** `χ_c(b) = ∏_ν φ((x_b - c)_ν / M)` (MBM1.tex:1131–1141): `φ` the bump
`Real.smoothstepBump`, `x_b = b.site + e_{b.dir} / 2` the midpoint of the fine link `b`, `c` the
centre `fineCenter n M c`, the site offset `b.site - c` represented by `valMinAbs` (modulus at
most half the side), lengths in units of the half-side `n M` of the parameter cubes (MBM1's
`M`). -/
noncomputable def linkCutoff (c : ι → ZMod K) (b : LatticeLink (ι → ZMod (n * N)) ι) : ℝ :=
  ∏ ν, Real.smoothstepBump ((((b.site ν - fineCenter n M c ν).valMinAbs : ℝ) +
    (Pi.single b.dir (1 / 2) : ι → ℝ) ν) / (n * M : ℕ))

theorem linkCutoff_nonneg (c : ι → ZMod K) (b : LatticeLink (ι → ZMod (n * N)) ι) :
    0 ≤ linkCutoff n M c b :=
  prod_nonneg fun _ _ ↦ Real.smoothstepBump_nonneg _

theorem linkCutoff_le_one (c : ι → ZMod K) (b : LatticeLink (ι → ZMod (n * N)) ι) :
    linkCutoff n M c b ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ Real.smoothstepBump_nonneg _) fun _ _ ↦ Real.smoothstepBump_le_one _

/-- **The row cutoffs factor over the coordinates**: `∑_c χ_c(b) = ∏_ν ∑_{c_ν} φ(t_ν(c_ν))`. -/
theorem sum_linkCutoff_eq_prod [NeZero K] (b : LatticeLink (ι → ZMod (n * N)) ι) :
    ∑ c : ι → ZMod K, linkCutoff n M c b = ∏ ν, ∑ k : ZMod K, Real.smoothstepBump
      ((((b.site ν - ((n * M / 2 : ℕ) : ZMod (n * N)) - cubeCorner (n * M) (n * N) k).valMinAbs :
        ℝ) + (Pi.single b.dir (1 / 2) : ι → ℝ) ν) / (n * M : ℕ)) := by
  simp only [linkCutoff, sub_fineCenter_apply, Fintype.prod_sum]

/-- **The row cutoffs sum to at most `1`.** -/
theorem sum_linkCutoff_le_one [NeZero n] [NeZero N] [NeZero K] (hN : M * K = N) (hK : 2 ≤ K)
    (b : LatticeLink (ι → ZMod (n * N)) ι) : ∑ c : ι → ZMod K, linkCutoff n M c b ≤ 1 := by
  have hn : (n * M) * K = n * N := by rw [mul_assoc, hN]
  rw [sum_linkCutoff_eq_prod]
  exact prod_le_one₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ Real.smoothstepBump_nonneg _) fun ν _ ↦
    sum_smoothstepBump_valMinAbs_sub_cubeCorner_le_one hn hK _ (single_half_mem_Icc _ _).1
      (single_half_mem_Icc _ _).2

/-- **MBM1: the row cutoffs sum to `1`** (`∑_c χ_c = 1` on the torus, MBM1.tex:1137–1140), for
`n M ≥ 2` (at `n M = 1`, `K = 2` the midpoint of a link is antipodal to both centres). -/
theorem sum_linkCutoff_eq_one [NeZero n] [NeZero N] [NeZero K] (hN : M * K = N)
    (h2 : 2 ≤ n * M) (hK : 2 ≤ K) (b : LatticeLink (ι → ZMod (n * N)) ι) :
    ∑ c : ι → ZMod K, linkCutoff n M c b = 1 := by
  have hn : (n * M) * K = n * N := by rw [mul_assoc, hN]
  rw [sum_linkCutoff_eq_prod]
  exact prod_eq_one fun ν _ ↦ sum_smoothstepBump_valMinAbs_sub_cubeCorner_eq_one hn h2 hK _
    (single_half_mem_Icc _ _).1 (single_half_mem_Icc _ _).2

/-- **The offsets under a cutoff that does not vanish**: if `χ_c(b) ≠ 0`, then
`|4 ((b.site - c)_ν + e)| < 3 n M + 2` for every integer `e` within `1/2` of the midpoint
shift `(e_{b.dir} / 2)_ν`. -/
theorem neg_lt_and_lt_of_linkCutoff_ne_zero [NeZero n] (hM : 0 < M) {c : ι → ZMod K}
    {b : LatticeLink (ι → ZMod (n * N)) ι} (h : linkCutoff n M c b ≠ 0) (ν : ι) {e : ℤ}
    (he : |(e : ℝ) - (Pi.single b.dir (1 / 2) : ι → ℝ) ν| ≤ 1 / 2) :
    -(3 * ((n * M : ℕ) : ℤ) + 2) < 4 * ((b.site ν - fineCenter n M c ν).valMinAbs + e) ∧
      4 * ((b.site ν - fineCenter n M c ν).valMinAbs + e) < 3 * ((n * M : ℕ) : ℤ) + 2 := by
  have hs : (0 : ℝ) < (n * M : ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos n) hM
  have ht : |(((b.site ν - fineCenter n M c ν).valMinAbs : ℝ) +
      (Pi.single b.dir (1 / 2) : ι → ℝ) ν) / (n * M : ℕ)| < 3 / 4 := by
    by_contra hc
    exact (prod_ne_zero_iff.1 h) ν (mem_univ ν) (Real.smoothstepBump_eq_zero (not_lt.1 hc))
  rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs] at ht
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  obtain ⟨h3, h4⟩ := abs_le.1 he
  constructor
  · have : ((-(3 * ((n * M : ℕ) : ℤ) + 2) : ℤ) : ℝ) <
        ((4 * ((b.site ν - fineCenter n M c ν).valMinAbs + e) : ℤ) : ℝ) := by
      push_cast at h1 ⊢
      linarith
    exact_mod_cast this
  · have : ((4 * ((b.site ν - fineCenter n M c ν).valMinAbs + e) : ℤ) : ℝ) <
        ((3 * ((n * M : ℕ) : ℤ) + 2 : ℤ) : ℝ) := by
      push_cast at h2 ⊢
      linarith
    exact_mod_cast this

/-- **MBM1: if `χ_c(b) ≠ 0`, both ends of `b` belong to the cube centred at `c`**
(MBM1.tex:1146–1147), the parameter cube of half-side `n M`. -/
theorem inParamCube_of_linkCutoff_ne_zero [NeZero n] [NeZero N] (hM : 0 < M) {c : ι → ZMod K}
    {b : LatticeLink (ι → ZMod (n * N)) ι} (h : linkCutoff n M c b ≠ 0) :
    InParamCube (n * M) c b.site ∧ InParamCube (n * M) c (b.site + Pi.single b.dir 1) := by
  have key : ∀ ν (e : ℤ), |(e : ℝ) - (Pi.single b.dir (1 / 2) : ι → ℝ) ν| ≤ 1 / 2 →
      circleDist (b.site ν - fineCenter n M c ν + (e : ZMod (n * N))) ≤ n * M := fun ν e he ↦ by
    obtain ⟨h1, h2⟩ := neg_lt_and_lt_of_linkCutoff_ne_zero hM h ν he
    have := natAbs_valMinAbs_le_of_intCast_eq (M := n * N)
      (a := b.site ν - fineCenter n M c ν + (e : ZMod (n * N)))
      (k := (b.site ν - fineCenter n M c ν).valMinAbs + e)
      (by rw [Int.cast_add, ZMod.coe_valMinAbs])
    rw [circleDist]
    generalize n * M = s at h1 h2 ⊢
    omega
  have he0 : ∀ ν, |((0 : ℤ) : ℝ) - (Pi.single b.dir (1 / 2) : ι → ℝ) ν| ≤ 1 / 2 := fun ν ↦ by
    obtain ⟨h0, h1⟩ := single_half_mem_Icc b.dir ν
    rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg h0]
    exact h1
  refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
  · have := key ν 0 (he0 ν)
    rw [Int.cast_zero, add_zero] at this
    exact this
  · change circleDist ((b.site + Pi.single b.dir 1 : ι → ZMod (n * N)) ν - fineCenter n M c ν) ≤
      n * M
    rcases eq_or_ne ν b.dir with rfl | hν
    · have := key b.dir 1 (by norm_num [Pi.single_eq_same])
      rw [Pi.add_apply, Pi.single_eq_same, add_sub_right_comm]
      simpa using this
    · have := key ν 0 (he0 ν)
      rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
      simpa using this

/-- **The cutoff localises**: if `χ_c(b) ≠ 0`, the centre is within `d n M` of the link. -/
theorem torusDist_le_of_linkCutoff_ne_zero [NeZero n] [NeZero N] (hM : 0 < M)
    {c : ι → ZMod K} {b : LatticeLink (ι → ZMod (n * N)) ι} (h : linkCutoff n M c b ≠ 0) :
    torusDist b.site (fineCenter n M c) ≤ Fintype.card ι * (n * M) := by
  rw [torusDist, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun ν _ ↦ ?_
  have : (circleDist (b.site ν - fineCenter n M c ν) : ℝ) ≤ ((n * M : ℕ) : ℝ) := by
    exact_mod_cast (inParamCube_of_linkCutoff_ne_zero hM h).1 ν
  simpa [circleDist] using this

end Cutoff

section Params

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

variable (n M K) in
/-- **The parameters of a column** `P'(c, b')`: the parameter cubes met by the rectilinear paths
from the centre `c` to the block centres of the two ends of the coarse link `b'` (MBM1
`P'(c, b') = Cub_M(Pth(c, p'_1) ∪ Pth(c, p'_2))`). -/
noncomputable def minimizerParams (c : ι → ZMod K) (b' : LatticeLink (ι → ZMod N) ι) :
    Finset (ι → ZMod K) :=
  paramCubesMeeting (n * M) K
    (rectilinearPath (fineCenter (N := N) n M c)
        (fun ν ↦ (torusBlockCenter n N b'.site ν - fineCenter (N := N) n M c ν).valMinAbs) ∪
      rectilinearPath (fineCenter (N := N) n M c)
        (fun ν ↦ (torusBlockCenter n N (b'.site + Pi.single b'.dir 1) ν -
          fineCenter (N := N) n M c ν).valMinAbs))

variable (ι) in
/-- The parameter count `n_P = 2 · 3^{d-1} (5 d + 2)` (`306` at `d = 3`, below MBM1's printed
`n_P = 402`, MBM1.tex:1209–1215). -/
def minimizerParamCount : ℕ := 2 * 3 ^ (Fintype.card ι - 1) * (5 * Fintype.card ι + 2)

omit [LinearOrder ι] in
/-- The fine distance from a fine site to the centre of a coarse block. -/
theorem torusDist_torusBlockCenter_le_mul (x : ι → ZMod (n * N)) (z' : ι → ZMod N) :
    torusDist x (torusBlockCenter n N z') ≤
      Fintype.card ι * n + n * torusDist (torusBlockIndex n N x) z' := by
  have h1 := torusDist_torusBlockCenter_le (L := n) (N := N) x
  have h2 := LatticeGauge.torusDist_torusBlockCenter_le (L := n) (N := N) (ι := ι)
    (torusBlockIndex n N x) z'
  linarith [torusDist_triangle x (torusBlockCenter n N (torusBlockIndex n N x))
    (torusBlockCenter n N z')]

/-- **Few parameters per column, sharp form**: if the centre `c` is within `d n M + 1` of the fine
site `x`, the parameters of the column `b'` are at most `2 · 3^{d-1} (5 d + 2 + d(z, z') / M)`
(two rectilinear paths, each meeting `3^{d-1} (ℓ / (n M) + 3 d)` cubes), `z` the block of `x`,
`z'` the initial site of `b'`, `d(z, z')` the `ℓ¹` distance. -/
theorem card_minimizerParams_le_add_of_torusDist_le (hN : M * K = N) (hM : 0 < M)
    {c : ι → ZMod K} {x : ι → ZMod (n * N)}
    (hcorner : torusDist x (fineCenter n M c) ≤ Fintype.card ι * (n * M) + 1)
    (b' : LatticeLink (ι → ZMod N) ι) :
    ((minimizerParams n M K c b').card : ℝ) ≤ 2 * 3 ^ (Fintype.card ι - 1) *
      (5 * Fintype.card ι + 2 + torusDist (torusBlockIndex n N x) b'.site / M) := by
  have hn' : (n * M) * K = n * N := by rw [mul_assoc, hN]
  have hs : 0 < n * M := Nat.mul_pos (NeZero.pos n) hM
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set d := Fintype.card ι
  set δ := torusDist (torusBlockIndex n N x) b'.site
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  set corner := fineCenter (N := N) n M c
  -- the two path lengths
  have hD1 : torusDist (torusBlockCenter n N b'.site) corner ≤
      d * n + n * δ + d * (n * M) + 1 := by
    have := torusDist_torusBlockCenter_le_mul (n := n) x b'.site
    rw [torusDist_comm] at this
    linarith [torusDist_triangle (torusBlockCenter n N b'.site) x corner]
  have hD2 : torusDist (torusBlockCenter n N (b'.site + Pi.single b'.dir 1)) corner ≤
      d * n + n * δ + d * (n * M) + 1 + n := by
    have := LatticeGauge.torusDist_torusBlockCenter_add_single_le (L := n) b'.site b'.dir
    linarith [torusDist_triangle (torusBlockCenter n N (b'.site + Pi.single b'.dir 1))
      (torusBlockCenter n N b'.site) corner]
  have hcount : ∀ z : ι → ZMod N, ((paramCubesMeeting (n * M) K (rectilinearPath corner
      (fun ν ↦ (torusBlockCenter n N z ν - corner ν).valMinAbs))).card : ℝ) ≤
      3 ^ (d - 1) * (torusDist (torusBlockCenter n N z) corner / (n * M) + 3 * d) := fun z ↦ by
    have h := card_paramCubesMeeting_rectilinearPath_le hn' hs corner
      (fun ν ↦ (torusBlockCenter n N z ν - corner ν).valMinAbs)
    rw [sum_abs_valMinAbs_eq_torusDist] at h
    push_cast at h
    exact h
  have hsplit := card_union_le
    (paramCubesMeeting (n * M) K (rectilinearPath corner
      (fun ν ↦ (torusBlockCenter n N b'.site ν - corner ν).valMinAbs)))
    (paramCubesMeeting (n * M) K (rectilinearPath corner
      (fun ν ↦ (torusBlockCenter n N (b'.site + Pi.single b'.dir 1) ν - corner ν).valMinAbs)))
  rw [← paramCubesMeeting_union] at hsplit
  have hsplit' : ((minimizerParams n M K c b').card : ℝ) ≤
      3 ^ (d - 1) * (torusDist (torusBlockCenter n N b'.site) corner / (n * M) + 3 * d) +
      3 ^ (d - 1) * (torusDist (torusBlockCenter n N (b'.site + Pi.single b'.dir 1)) corner /
        (n * M) + 3 * d) := by
    have := (Nat.cast_le (α := ℝ)).2 hsplit
    push_cast at this
    exact this.trans (add_le_add (hcount b'.site) (hcount (b'.site + Pi.single b'.dir 1)))
  have hnM : (1 : ℝ) ≤ n * M := by nlinarith
  have hpos : (0 : ℝ) < n * M := by linarith
  have hnnM : (n : ℝ) ≤ n * M := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (sub_nonneg.2 hMR)]
  have hq1 : torusDist (torusBlockCenter n N b'.site) corner / (n * M) ≤ 2 * d + 2 + δ / M := by
    rw [div_le_iff₀ hpos]
    have e1 : (d : ℝ) * n ≤ d * (n * M) := mul_le_mul_of_nonneg_left hnnM (Nat.cast_nonneg _)
    have e2 : (n : ℝ) * δ = δ / M * (n * M) := by field_simp
    nlinarith
  have hq2 : torusDist (torusBlockCenter n N (b'.site + Pi.single b'.dir 1)) corner / (n * M) ≤
      2 * d + 2 + δ / M := by
    rw [div_le_iff₀ hpos]
    have e1 : (d : ℝ) * n ≤ d * (n * M) := mul_le_mul_of_nonneg_left hnnM (Nat.cast_nonneg _)
    have e2 : (n : ℝ) * δ = δ / M * (n * M) := by field_simp
    nlinarith
  calc ((minimizerParams n M K c b').card : ℝ)
      ≤ 3 ^ (d - 1) * ((2 * d + 2 + δ / M) + 3 * d) +
          3 ^ (d - 1) * ((2 * d + 2 + δ / M) + 3 * d) :=
        hsplit'.trans (add_le_add (by gcongr) (by gcongr))
    _ = 2 * 3 ^ (d - 1) * (5 * d + 2 + δ / M) := by ring

/-- **Few parameters per column**: if the centre `c` is within `d n M + 1` of the fine site `x`,
the parameters of the column `b'` are at most `n_P (1 + d(z, z') / M)`, `z` the block of `x`,
`z'` the initial site of `b'`. -/
theorem card_minimizerParams_le_of_torusDist_le (hN : M * K = N) (hM : 0 < M)
    {c : ι → ZMod K} {x : ι → ZMod (n * N)}
    (hcorner : torusDist x (fineCenter n M c) ≤ Fintype.card ι * (n * M) + 1)
    (b' : LatticeLink (ι → ZMod N) ι) :
    ((minimizerParams n M K c b').card : ℝ) ≤ minimizerParamCount ι *
      (1 + torusDist (torusBlockIndex n N x) b'.site / M) := by
  refine (card_minimizerParams_le_add_of_torusDist_le hN hM hcorner b').trans ?_
  have h4 : (0 : ℝ) ≤ 3 ^ (Fintype.card ι - 1) := by positivity
  have hδM : 0 ≤ torusDist (torusBlockIndex n N x) b'.site / M := by
    have := torusDist_nonneg' (torusBlockIndex n N x) b'.site
    positivity
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  simp only [minimizerParamCount]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg h4 hδM) hd0]

/-- **Few parameters per column**: if the cutoff of `c` does not vanish at the fine link `b`, the
parameters of the column `b'` are at most `n_P (1 + d(z, z') / M)`, `z` the block of `b`,
`z'` the initial site of `b'`. -/
theorem card_minimizerParams_le (hN : M * K = N) (hM : 0 < M)
    {c : ι → ZMod K} {b : LatticeLink (ι → ZMod (n * N)) ι} (h : linkCutoff n M c b ≠ 0)
    (b' : LatticeLink (ι → ZMod N) ι) :
    ((minimizerParams n M K c b').card : ℝ) ≤ minimizerParamCount ι *
      (1 + torusDist (torusBlockIndex n N b.site) b'.site / M) :=
  card_minimizerParams_le_of_torusDist_le hN hM
    ((torusDist_le_of_linkCutoff_ne_zero hM h).trans (le_add_of_nonneg_right zero_le_one)) b'

/-- At `d = 3` the parameter count is `n_P = 306`. -/
theorem minimizerParamCount_fin_three : minimizerParamCount (Fin 3) = 306 := by
  simp [minimizerParamCount]

omit [NeZero n] [NeZero N] [NeZero K] in
/-- **MBM1's printed count for the row smoothing** (MBM1.tex:1209–1215, `d = 3`): if the cutoff
of `c` does not vanish at `b`, `#P'(c, b') ≤ n_P (1 + d(z, z') / M)` with `n_P = 402`. -/
theorem card_minimizerParams_le_fin_three {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]
    (hN : M * K = N) (hM : 0 < M) {c : Fin 3 → ZMod K}
    {b : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3)} (h : linkCutoff n M c b ≠ 0)
    (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    ((minimizerParams n M K c b').card : ℝ) ≤
      402 * (1 + torusDist (torusBlockIndex n N b.site) b'.site / M) := by
  refine (card_minimizerParams_le hN hM h b').trans ?_
  rw [minimizerParamCount_fin_three]
  have : 0 ≤ torusDist (torusBlockIndex n N b.site) b'.site / M := by
    have := torusDist_nonneg' (torusBlockIndex n N b.site) b'.site
    positivity
  push_cast
  nlinarith

end Params

section Weight

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

variable (n M K) in
/-- **The weight of the row smoothing** `w(b, b'; s) = ∑_c χ_c(b) ∏_{a ∈ P'(c, b')} s_a`. -/
noncomputable def minimizerWeight (s : (ι → ZMod K) → ℂ) (b : LatticeLink (ι → ZMod (n * N)) ι)
    (b' : LatticeLink (ι → ZMod N) ι) : ℂ :=
  ∑ c, (linkCutoff n M c b : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a

theorem minimizerWeight_one (hN : M * K = N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerWeight n M K 1 b b' = 1 := by
  simp only [minimizerWeight, Pi.one_apply, prod_const_one, mul_one]
  rw [← Complex.ofReal_sum, sum_linkCutoff_eq_one hN h2 hK, Complex.ofReal_one]

/-- **The weight on the polydisc**: for `‖s_a‖ ≤ R`, `R ≥ 1`,
`‖w(b, b'; s)‖ ≤ exp (n_P log R (1 + d(z, z') / M))`. -/
theorem norm_minimizerWeight_le (hN : M * K = N) (hM : 0 < M) (hK : 2 ≤ K) {R : ℝ}
    (hR : 1 ≤ R) {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    ‖minimizerWeight n M K s b b'‖ ≤ Real.exp (minimizerParamCount ι * Real.log R *
      (1 + torusDist (torusBlockIndex n N b.site) b'.site / M)) := by
  set E := Real.exp (minimizerParamCount ι * Real.log R *
    (1 + torusDist (torusBlockIndex n N b.site) b'.site / M))
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hterm : ∀ c, ‖(linkCutoff n M c b : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a‖ ≤
      linkCutoff n M c b * E := fun c ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (linkCutoff_nonneg c b)]
    by_cases h0 : linkCutoff n M c b = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (linkCutoff_nonneg c b)
    calc ‖∏ a ∈ minimizerParams n M K c b', s a‖
        ≤ R ^ (minimizerParams n M K c b').card := by
          rw [norm_prod]
          exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hs a).trans
            (le_of_eq (prod_const R))
      _ = Real.exp ((minimizerParams n M K c b').card * Real.log R) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
      _ ≤ E := by
          refine Real.exp_le_exp.2 ?_
          have hc := card_minimizerParams_le hN hM h0 b'
          calc ((minimizerParams n M K c b').card : ℝ) * Real.log R
              ≤ (minimizerParamCount ι * (1 + torusDist (torusBlockIndex n N b.site) b'.site / M))
                  * Real.log R := mul_le_mul_of_nonneg_right hc hlogR
            _ = _ := by ring
  calc ‖minimizerWeight n M K s b b'‖
      ≤ ∑ c, ‖(linkCutoff n M c b : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a‖ :=
        norm_sum_le _ _
    _ ≤ ∑ c, linkCutoff n M c b * E := sum_le_sum fun c _ ↦ hterm c
    _ ≤ E := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (sum_linkCutoff_le_one hN hK b)

end Weight

section Telescope

/-- **Telescoping along unit steps**: if every unit step from a site within `∑ |r_σ|` of `x`
changes `f` by at most `B`, then `‖f (x + r) - f x‖ ≤ (∑ |r_σ|) B`. -/
theorem norm_add_intCast_sub_le {E : Type*} [SeminormedAddCommGroup E] {m : ℕ} [NeZero m]
    (f : (ι → ZMod m) → E) (x : ι → ZMod m) (r : ι → ℤ) {B : ℝ}
    (hB : ∀ y ν, torusDist y x ≤ ∑ σ, ((r σ).natAbs : ℝ) → ‖f (y + Pi.single ν 1) - f y‖ ≤ B) :
    ‖f (x + fun σ ↦ (r σ : ZMod m)) - f x‖ ≤ (∑ σ, ((r σ).natAbs : ℝ)) * B := by
  induction hk : ∑ σ, (r σ).natAbs generalizing r with
  | zero =>
    have hr : ∀ σ, r σ = 0 := fun σ ↦ by
      have := (Finset.sum_eq_zero_iff.1 hk) σ (mem_univ σ)
      omega
    have h0 : (fun σ ↦ (r σ : ZMod m)) = 0 := funext fun σ ↦ by simp [hr σ]
    have h1 : ∑ σ, ((r σ).natAbs : ℝ) = 0 := by simp [hr]
    rw [h0, add_zero, sub_self, norm_zero, h1, zero_mul]
  | succ k ih =>
    obtain ⟨ν, hν⟩ : ∃ ν, r ν ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hk
    have hcast : ∑ σ, ((r σ).natAbs : ℝ) = k + 1 := by exact_mod_cast hk
    -- the step `r ↦ r'` changes the length by one
    have hstep : ∀ r' : ι → ℤ, (∀ σ, σ ≠ ν → r' σ = r σ) → (r' ν).natAbs + 1 = (r ν).natAbs →
        ∑ σ, (r' σ).natAbs = k := fun r' hr' hν' ↦ by
      have h1 := Fintype.sum_eq_add_sum_compl ν (fun σ ↦ (r' σ).natAbs)
      have h2 := Fintype.sum_eq_add_sum_compl ν (fun σ ↦ (r σ).natAbs)
      have h3 : ∑ σ ∈ ({ν}ᶜ : Finset ι), (r' σ).natAbs = ∑ σ ∈ ({ν}ᶜ : Finset ι), (r σ).natAbs :=
        sum_congr rfl fun σ hσ ↦ by
          rw [mem_compl, mem_singleton] at hσ
          rw [hr' σ hσ]
      omega
    have hcast' : ∀ r' : ι → ℤ, ∑ σ, (r' σ).natAbs = k → ∑ σ, ((r' σ).natAbs : ℝ) = k :=
      fun r' h ↦ by exact_mod_cast h
    have hB' : ∀ r' : ι → ℤ, ∑ σ, (r' σ).natAbs = k → ∀ y ν,
        torusDist y x ≤ ∑ σ, ((r' σ).natAbs : ℝ) → ‖f (y + Pi.single ν 1) - f y‖ ≤ B :=
      fun r' h y ν hy ↦ hB y ν (by rw [hcast' r' h] at hy; rw [hcast]; linarith)
    have hBnn : 0 ≤ B := (norm_nonneg _).trans (hB x ν (by
      rw [torusDist_self, hcast]; positivity))
    rcases lt_or_gt_of_ne hν with hneg | hpos
    · set r' : ι → ℤ := r + Pi.single ν 1
      have hk' := hstep r' (fun σ hσ ↦ by simp [r', Pi.single_eq_of_ne hσ])
        (by simp only [r', Pi.add_apply, Pi.single_eq_same]; omega)
      have hx : (x + fun σ ↦ (r' σ : ZMod m)) = (x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1 := by
        funext σ
        by_cases hσ : σ = ν
        · subst hσ; simp [r', add_assoc]
        · simp [r', Pi.single_eq_of_ne hσ]
      have h1 := hB (x + fun σ ↦ (r σ : ZMod m)) ν (torusDist_add_intCast_le x r)
      have h2 := ih r' (hB' r' hk') hk'
      rw [hcast' r' hk', hx] at h2
      calc ‖f (x + fun σ ↦ (r σ : ZMod m)) - f x‖
          ≤ ‖f (x + fun σ ↦ (r σ : ZMod m)) - f ((x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1)‖ +
            ‖f ((x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1) - f x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + k * B := by rw [norm_sub_rev]; exact add_le_add h1 h2
        _ = (∑ σ, ((r σ).natAbs : ℝ)) * B := by rw [hcast]; ring
    · set r' : ι → ℤ := r - Pi.single ν 1
      have hk' := hstep r' (fun σ hσ ↦ by simp [r', Pi.single_eq_of_ne hσ])
        (by simp only [r', Pi.sub_apply, Pi.single_eq_same]; omega)
      have hx : (x + fun σ ↦ (r σ : ZMod m)) = (x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1 := by
        funext σ
        by_cases hσ : σ = ν
        · subst hσ; simp [r', add_assoc]
        · simp [r', Pi.single_eq_of_ne hσ]
      have h1 := hB (x + fun σ ↦ (r' σ : ZMod m)) ν ((torusDist_add_intCast_le x r').trans
        (by rw [hcast' r' hk', hcast]; linarith))
      have h2 := ih r' (hB' r' hk') hk'
      rw [hcast' r' hk'] at h2
      rw [hx]
      calc ‖f ((x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1) - f x‖
          ≤ ‖f ((x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1) - f (x + fun σ ↦ (r' σ : ZMod m))‖ +
            ‖f (x + fun σ ↦ (r' σ : ZMod m)) - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + k * B := add_le_add h1 h2
        _ = (∑ σ, ((r σ).natAbs : ℝ)) * B := by rw [hcast]; ring

omit [LinearOrder ι] in
/-- **Blocking contracts distances**: `n d(⌊x⌋, ⌊y⌋) ≤ d(x, y) + d (n - 1)`. -/
theorem mul_torusDist_torusBlockIndex_le {n N : ℕ} [NeZero n] [NeZero N]
    (x y : ι → ZMod (n * N)) :
    n * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) ≤
      torusDist x y + Fintype.card ι * (n - 1) := by
  rw [torusDist, torusDist, mul_sum, ← nsmul_eq_mul (Fintype.card ι), ← card_univ, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  have h := mul_natAbs_valMinAbs_torusBlockIndex_sub_le (L := n) (N := N) x y μ
  have hn : 1 ≤ n := NeZero.pos n
  have h' : ((n * (torusBlockIndex n N x μ - torusBlockIndex n N y μ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      (((x μ - y μ).valMinAbs.natAbs + (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hn] at h'
  exact h'

end Telescope

omit [LinearOrder ι] in
/-- The sup-norm decay dominates the `ℓ¹` decay at the rate divided by `d + 1`. -/
theorem exp_neg_mul_norm_le_exp_neg_mul_torusDist {M : ℕ} {γ γ' : ℝ} (hγ : 0 ≤ γ)
    (hγγ' : γ * (Fintype.card ι + 1) ≤ γ') (x y : ι → ZMod M) :
    Real.exp (-(γ' * ‖fun σ ↦ (x σ - y σ).valMinAbs‖)) ≤ Real.exp (-(γ * torusDist x y)) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 := torusDist_le_card_mul_norm x y
  have h2 : 0 ≤ ‖fun σ ↦ (x σ - y σ).valMinAbs‖ := norm_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc γ * torusDist x y ≤ γ * (Fintype.card ι * ‖fun σ ↦ (x σ - y σ).valMinAbs‖) :=
        mul_le_mul_of_nonneg_left h1 hγ
    _ ≤ γ' * ‖fun σ ↦ (x σ - y σ).valMinAbs‖ := by nlinarith

omit [LinearOrder ι] in
/-- **Blocks of nearby sites are near**: `d(⌊p⌋, z') ≤ d(⌊y⌋, z') + d(p, y) / n + d`. -/
theorem torusDist_torusBlockIndex_le_add {n N : ℕ} [NeZero n] [NeZero N]
    (p y : ι → ZMod (n * N)) (z' : ι → ZMod N) :
    torusDist (torusBlockIndex n N p) z' ≤
      torusDist (torusBlockIndex n N y) z' + torusDist p y / n + Fintype.card ι := by
  have h := mul_torusDist_torusBlockIndex_le p y
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have htri := torusDist_triangle (torusBlockIndex n N p) (torusBlockIndex n N y) z'
  have hD : torusDist (torusBlockIndex n N p) (torusBlockIndex n N y) ≤
      torusDist p y / n + Fintype.card ι := by
    rw [div_add' _ _ _ hn.ne', le_div_iff₀ hn]
    nlinarith
  linarith

section WeightRegularity

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

omit [NeZero N] in
/-- **A cube whose row cutoff does not vanish at a link based within sup distance `t` of `x`
contains `x`** (`4 t ≤ n M + 2`): `c ∈ Cub_{n M}({x})`, the parameter cubes of the site `x`
(MBM1.tex:1205–1206). -/
theorem mem_paramCubesMeeting_of_linkCutoff_ne_zero_of_le {t : ℕ} (ht : 4 * t ≤ n * M + 2)
    (hM : 0 < M) {x y : ι → ZMod (n * N)} (hxy : ∀ ν, (x ν - y ν).valMinAbs.natAbs ≤ t)
    {c : ι → ZMod K} {μ : ι} (h : linkCutoff n M c ⟨y, μ⟩ ≠ 0) :
    c ∈ paramCubesMeeting (n * M) K {x} := by
  refine mem_paramCubesMeeting.2 ⟨x, mem_singleton_self x, fun ν ↦ ?_⟩
  change circleDist (x ν - fineCenter n M c ν) ≤ n * M
  obtain ⟨h1, h2⟩ := neg_lt_and_lt_of_linkCutoff_ne_zero (b := ⟨y, μ⟩) hM h ν (e := 0) (by
    obtain ⟨h0, h1⟩ := single_half_mem_Icc μ ν
    rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg h0]
    exact h1)
  dsimp only at h1 h2
  rw [add_zero] at h1 h2
  have hxy' := hxy ν
  have htri : circleDist (x ν - fineCenter n M c ν) ≤
      circleDist (x ν - y ν) + circleDist (y ν - fineCenter n M c ν) := by
    have h := ZMod.natAbs_valMinAbs_add_le (x ν - y ν) (y ν - fineCenter n M c ν)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  simp only [circleDist] at htri ⊢
  generalize n * M = s at h1 h2 ht ⊢
  omega

omit [NeZero N] in
/-- **A cube whose row cutoff does not vanish at a link based within `2` of `x` contains `x`**
(`n M ≥ 6`): `c ∈ Cub_{n M}({x})`, the parameter cubes of the site `x` (MBM1.tex:1205–1206). -/
theorem mem_paramCubesMeeting_of_linkCutoff_ne_zero (h6 : 6 ≤ n * M) {x y : ι → ZMod (n * N)}
    (hxy : torusDist y x ≤ 2) {c : ι → ZMod K} {μ : ι} (h : linkCutoff n M c ⟨y, μ⟩ ≠ 0) :
    c ∈ paramCubesMeeting (n * M) K {x} := by
  refine mem_paramCubesMeeting_of_linkCutoff_ne_zero_of_le (t := 2) (by omega)
    (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h6) (fun ν ↦ ?_) h
  have : ((circleDist (y ν - x ν) : ℕ) : ℝ) ≤ torusDist y x :=
    single_le_sum (f := fun ν ↦ ((y ν - x ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ ν)
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  change circleDist (y ν - x ν) ≤ 2
  exact_mod_cast this.trans hxy

/-- **The product bound** (MBM1 (photon-weakening-product-bound)): on the polydisc `‖s_a‖ ≤ R`,
`R ≥ 1`, a product over at most `m (1 + δ / M)` parameters is at most `R^m e^{γ δ / 2}` when
`m log R ≤ γ M / 2`. -/
theorem norm_prod_le_pow_mul_exp {α : Type*} {P : Finset α} {s : α → ℂ} {R γ δ : ℝ} {m : ℕ}
    (hR : 1 ≤ R) (hs : ∀ a ∈ P, ‖s a‖ ≤ R) (hM : 0 < M) (hδ : 0 ≤ δ)
    (hRγ : m * Real.log R ≤ γ / 2 * M) (hP : (#P : ℝ) ≤ m * (1 + δ / M)) :
    ‖∏ a ∈ P, s a‖ ≤ R ^ m * Real.exp (γ / 2 * δ) := by
  have hR0 : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : ∀ k : ℕ, R ^ k = Real.exp (k * Real.log R) := fun k ↦ by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hR0, mul_comm]
  calc ‖∏ a ∈ P, s a‖ ≤ R ^ #P := by
        rw [norm_prod]
        exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hs).trans (le_of_eq (prod_const R))
    _ = Real.exp (#P * Real.log R) := hpow _
    _ ≤ Real.exp (m * Real.log R + γ / 2 * δ) := by
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_right hP hlogR
        have h2 : m * Real.log R * (δ / M) ≤ γ / 2 * δ := by
          calc m * Real.log R * (δ / M) ≤ γ / 2 * M * (δ / M) :=
                mul_le_mul_of_nonneg_right hRγ (div_nonneg hδ hMR.le)
            _ = γ / 2 * δ := by field_simp
        nlinarith
    _ = R ^ m * Real.exp (γ / 2 * δ) := by rw [Real.exp_add, hpow]

/-- **The column products near a site**: for a cube near `x`, the product over the parameters
of the column `b'` is at most `R^{n_P} e^{γ d(z, z') / 2}`, `z` the block of `x`. -/
theorem norm_prod_minimizerParams_le (hN : M * K = N) (hM : 0 < M) {R γ : ℝ} (hR : 1 ≤ R)
    {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : minimizerParamCount ι * Real.log R ≤ γ / 2 * M) {x : ι → ZMod (n * N)}
    {c : ι → ZMod K} (hc : c ∈ paramCubesMeeting (n * M) K {x})
    (b' : LatticeLink (ι → ZMod N) ι) :
    ‖∏ a ∈ minimizerParams n M K c b', s a‖ ≤ R ^ minimizerParamCount ι *
      Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site) := by
  have hcx : InParamCube (n * M) c x := by
    obtain ⟨y, hy, hcy⟩ := mem_paramCubesMeeting.1 hc
    rwa [mem_singleton.1 hy] at hcy
  have hcorner : torusDist x (fineCenter n M c) ≤ Fintype.card ι * (n * M) + 1 := by
    rw [torusDist]
    have : ∑ ν, (((x ν - fineCenter n M c ν).valMinAbs.natAbs : ℕ) : ℝ) ≤
        ∑ _ν : ι, ((n * M : ℕ) : ℝ) :=
      sum_le_sum fun ν _ ↦ by exact_mod_cast hcx ν
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    push_cast at this
    linarith
  exact norm_prod_le_pow_mul_exp hR (fun a _ ↦ hs a) hM (torusDist_nonneg' _ _) hRγ
    (card_minimizerParams_le_of_torusDist_le hN hM hcorner b')

omit [NeZero n] [NeZero N] in
/-- The weight at `b` is a sum over any set of cubes containing every cube whose cutoff does not
vanish at `b`. -/
theorem minimizerWeight_eq_sum_of_linkCutoff_ne_zero {S : Finset (ι → ZMod K)}
    {b : LatticeLink (ι → ZMod (n * N)) ι} (hS : ∀ c, linkCutoff n M c b ≠ 0 → c ∈ S)
    (s : (ι → ZMod K) → ℂ) (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerWeight n M K s b b' =
      ∑ c ∈ S, (linkCutoff n M c b : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a := by
  rw [minimizerWeight]
  refine (sum_subset (subset_univ _) fun c _ hc ↦ ?_).symm
  have h0 : linkCutoff n M c b = 0 := by
    by_contra h0
    exact hc (hS c h0)
  rw [h0, Complex.ofReal_zero, zero_mul]

omit [NeZero N] in
/-- Near `x`, the weight is a sum over the cubes near `x`. -/
theorem minimizerWeight_eq_sum_paramCubesMeeting (h6 : 6 ≤ n * M) {x y : ι → ZMod (n * N)}
    (hxy : torusDist y x ≤ 2) (s : (ι → ZMod K) → ℂ) (μ : ι) (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerWeight n M K s ⟨y, μ⟩ b' = ∑ c ∈ paramCubesMeeting (n * M) K {x},
      (linkCutoff n M c ⟨y, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a :=
  minimizerWeight_eq_sum_of_linkCutoff_ne_zero
    (fun _ h0 ↦ mem_paramCubesMeeting_of_linkCutoff_ne_zero h6 hxy h0) s b'

/-- **The weight near a site**: at links based within `2` of `x`, the weight is at most
`R^{n_P} e^{γ d(z, z') / 2}`. -/
theorem norm_minimizerWeight_le_of_torusDist_le (hN : M * K = N) (h6 : 6 ≤ n * M) (hM : 0 < M)
    (hK : 2 ≤ K) {R γ : ℝ} (hR : 1 ≤ R) {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : minimizerParamCount ι * Real.log R ≤ γ / 2 * M) {x y : ι → ZMod (n * N)}
    (hxy : torusDist y x ≤ 2) (μ : ι) (b' : LatticeLink (ι → ZMod N) ι) :
    ‖minimizerWeight n M K s ⟨y, μ⟩ b'‖ ≤ R ^ minimizerParamCount ι *
      Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site) := by
  set P := R ^ minimizerParamCount ι * Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)
  rw [minimizerWeight_eq_sum_paramCubesMeeting h6 hxy]
  calc ‖∑ c ∈ paramCubesMeeting (n * M) K {x},
        (linkCutoff n M c ⟨y, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a‖
      ≤ ∑ c ∈ paramCubesMeeting (n * M) K {x}, linkCutoff n M c ⟨y, μ⟩ * P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (linkCutoff_nonneg c _)]
        exact mul_le_mul_of_nonneg_left (norm_prod_minimizerParams_le hN hM hR hs hRγ hc b')
          (linkCutoff_nonneg c _)
    _ ≤ ∑ c, linkCutoff n M c ⟨y, μ⟩ * P :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦
          mul_nonneg (linkCutoff_nonneg c _) (by positivity)
    _ ≤ P := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) (sum_linkCutoff_le_one hN hK _)

omit [NeZero K] in
/-- **MBM1 (photon-cutoff-differences), second bound**: `|χ_c(b + r) - χ_c(b)| ≤ 3 |r|₁ / (n M)`
for every lattice translation `r`, `n M ≥ 8` (for `d = 3`, `3 |r|₁ ≤ 9 |r|`: MBM1's `9 |r| / M`,
`r` and `M` in coarse units). -/
theorem abs_linkCutoff_add_intCast_sub_le (hN : M * K = N) (hK : 2 ≤ K)
    (h8 : 8 ≤ n * M) (c : ι → ZMod K) (x : ι → ZMod (n * N)) (r : ι → ℤ) (μ : ι) :
    |linkCutoff n M c ⟨x + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ - linkCutoff n M c ⟨x, μ⟩| ≤
      3 * (∑ σ, |(r σ : ℝ)|) / (n * M : ℕ) := by
  have hsm : 2 * (n * M) ≤ n * N := by rw [← hN, ← mul_assoc]; nlinarith
  set g : ι → ZMod (n * N) → ℝ := fun σ W ↦ Real.smoothstepBump
    ((((W - fineCenter n M c σ).valMinAbs : ℝ) + (Pi.single μ (1 / 2) : ι → ℝ) σ) /
      (n * M : ℕ)) with hg
  have hχ : ∀ y : ι → ZMod (n * N), linkCutoff n M c ⟨y, μ⟩ = ∏ σ, g σ (y σ) := fun _ ↦ rfl
  have hstep : ∀ σ W, |g σ (W + 1) - g σ W| ≤ 3 / (n * M : ℕ) := fun σ W ↦ by
    obtain ⟨hδ0, hδ1⟩ := single_half_mem_Icc μ σ
    simp only [hg]
    rw [add_sub_right_comm]
    exact abs_smoothstepBump_valMinAbs_add_one_sub_le hsm h8 _ hδ0 hδ1
  rw [hχ, hχ]
  refine (abs_prod_sub_prod_le_sum _ (fun _ _ ↦ Real.smoothstepBump_nonneg _)
    (fun _ _ ↦ Real.smoothstepBump_le_one _) (fun _ _ ↦ Real.smoothstepBump_nonneg _)
    (fun _ _ ↦ Real.smoothstepBump_le_one _)).trans ?_
  calc ∑ σ, |g σ (x σ + r σ) - g σ (x σ)| ≤ ∑ σ, |(r σ : ℝ)| * (3 / (n * M : ℕ)) :=
        sum_le_sum fun σ _ ↦ abs_add_intCast_sub_le_of_abs_add_one_sub_le (hstep σ) (x σ) (r σ)
    _ = _ := by rw [← sum_mul]; ring

omit [NeZero K] in
/-- **MBM1 (photon-cutoff-differences), first bound** `|∂_ν χ_c(b)| ≤ 3 / M`:
`|χ_c(b + e_α) - χ_c(b)| ≤ 3 / (n M)`, `n M ≥ 8`. -/
theorem abs_linkCutoff_add_single_sub_le (hN : M * K = N) (hK : 2 ≤ K)
    (h8 : 8 ≤ n * M) (c : ι → ZMod K) (x : ι → ZMod (n * N)) (μ α : ι) :
    |linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ - linkCutoff n M c ⟨x, μ⟩| ≤ 3 / (n * M : ℕ) := by
  have e : (fun σ ↦ (((Pi.single α 1 : ι → ℤ) σ : ℤ) : ZMod (n * N))) = Pi.single α 1 := by
    funext σ
    rcases eq_or_ne σ α with rfl | h <;> simp [*]
  have h := abs_linkCutoff_add_intCast_sub_le hN hK h8 c x (Pi.single α 1) μ
  rw [e, Fintype.sum_eq_single α fun σ h ↦ by simp [h]] at h
  simpa using h

omit [NeZero K] in
/-- **MBM1 (photon-cutoff-differences), third bound** `|∂_ν χ_c(b̃) - ∂_ν χ_c(b)| ≤ 42 |r| / M²`:
for `b̃ = b + r` the first differences in the direction `α` change by at most
`(24 |r_α| + 9 ∑_{σ ≠ α} |r_σ|) / (n M)²` (MBM1's derivative factor `24` and the remaining
factors `9` each; for `d = 3` at most `42 max_σ |r_σ| / (n M)²`), `n M ≥ 8`. -/
theorem abs_linkCutoff_add_single_sub_sub_le (hN : M * K = N) (hK : 2 ≤ K)
    (h8 : 8 ≤ n * M) (c : ι → ZMod K) (x : ι → ZMod (n * N)) (r : ι → ℤ) (μ α : ι) :
    |linkCutoff n M c ⟨x + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ -
        linkCutoff n M c ⟨x + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ -
      (linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ - linkCutoff n M c ⟨x, μ⟩)| ≤
      (24 * |(r α : ℝ)| + 9 * ∑ σ ∈ univ.erase α, |(r σ : ℝ)|) / (n * M : ℕ) ^ 2 := by
  have hsm : 2 * (n * M) ≤ n * N := by rw [← hN, ← mul_assoc]; nlinarith
  have hsR : (0 : ℝ) < (n * M : ℕ) := by exact_mod_cast (by omega : 0 < n * M)
  set g : ι → ZMod (n * N) → ℝ := fun σ W ↦ Real.smoothstepBump
    ((((W - fineCenter n M c σ).valMinAbs : ℝ) + (Pi.single μ (1 / 2) : ι → ℝ) σ) / (n * M : ℕ))
    with hg
  have hχ : ∀ y : ι → ZMod (n * N), linkCutoff n M c ⟨y, μ⟩ = ∏ σ, g σ (y σ) := fun _ ↦ rfl
  have hstep : ∀ σ W, |g σ (W + 1) - g σ W| ≤ 3 / (n * M : ℕ) := fun σ W ↦ by
    obtain ⟨hδ0, hδ1⟩ := single_half_mem_Icc μ σ
    simp only [hg]
    rw [add_sub_right_comm]
    exact abs_smoothstepBump_valMinAbs_add_one_sub_le hsm h8 _ hδ0 hδ1
  have hstep2 : ∀ σ W, |g σ (W + 1 + 1) - g σ (W + 1) - (g σ (W + 1) - g σ W)| ≤
      24 / (n * M : ℕ) ^ 2 := fun σ W ↦ by
    obtain ⟨hδ0, hδ1⟩ := single_half_mem_Icc μ σ
    simp only [hg]
    rw [add_sub_right_comm (W + 1), add_sub_right_comm W]
    exact abs_smoothstepBump_valMinAbs_second_le hsm h8 _ hδ0 hδ1
  set P : (ι → ZMod (n * N)) → ℝ := fun y ↦ ∏ σ ∈ univ.erase α, g σ (y σ) with hP
  have hsplit : ∀ y : ι → ZMod (n * N), linkCutoff n M c ⟨y + Pi.single α 1, μ⟩ -
      linkCutoff n M c ⟨y, μ⟩ = (g α (y α + 1) - g α (y α)) * P y := fun y ↦ by
    rw [hχ, hχ, ← mul_prod_erase univ _ (mem_univ α), ← mul_prod_erase univ _ (mem_univ α)]
    have : ∏ σ ∈ univ.erase α, g σ ((y + Pi.single α 1 : ι → ZMod (n * N)) σ) = P y :=
      prod_congr rfl fun σ hσ ↦ by
        rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hσ), add_zero]
    rw [this, Pi.add_apply, Pi.single_eq_same]
    ring
  set r' : ι → ZMod (n * N) := fun σ ↦ (r σ : ZMod (n * N)) with hr'
  have hA : |g α (x α + r α + 1) - g α (x α + r α) - (g α (x α + 1) - g α (x α))| ≤
      |(r α : ℝ)| * (24 / (n * M : ℕ) ^ 2) :=
    abs_add_intCast_sub_le_of_abs_add_one_sub_le (f := fun W ↦ g α (W + 1) - g α W)
      (fun W ↦ hstep2 α W) (x α) (r α)
  have hP1 : |P (x + r')| ≤ 1 := by
    rw [abs_of_nonneg (prod_nonneg fun _ _ ↦ Real.smoothstepBump_nonneg _)]
    exact prod_le_one₀ (fun _ _ ↦ Real.smoothstepBump_nonneg _) fun _ _ ↦
      Real.smoothstepBump_le_one _
  have hPd : |P (x + r') - P x| ≤ ∑ σ ∈ univ.erase α, |(r σ : ℝ)| * (3 / (n * M : ℕ)) :=
    (abs_prod_sub_prod_le_sum _ (fun _ _ ↦ Real.smoothstepBump_nonneg _)
      (fun _ _ ↦ Real.smoothstepBump_le_one _) (fun _ _ ↦ Real.smoothstepBump_nonneg _)
      (fun _ _ ↦ Real.smoothstepBump_le_one _)).trans (sum_le_sum fun σ _ ↦
        abs_add_intCast_sub_le_of_abs_add_one_sub_le (hstep σ) (x σ) (r σ))
  rw [hsplit, hsplit]
  have e : (g α ((x + r') α + 1) - g α ((x + r') α)) * P (x + r') -
      (g α (x α + 1) - g α (x α)) * P x =
      (g α (x α + r α + 1) - g α (x α + r α) - (g α (x α + 1) - g α (x α))) * P (x + r') +
        (g α (x α + 1) - g α (x α)) * (P (x + r') - P x) := by
    simp only [Pi.add_apply, hr']
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ |(r α : ℝ)| * (24 / (n * M : ℕ) ^ 2) * 1 +
        3 / (n * M : ℕ) * ∑ σ ∈ univ.erase α, |(r σ : ℝ)| * (3 / (n * M : ℕ)) :=
        add_le_add (mul_le_mul hA hP1 (abs_nonneg _) (by positivity))
          (mul_le_mul (hstep α (x α)) hPd (abs_nonneg _) (by positivity))
    _ = _ := by
        rw [← sum_mul]
        field_simp
        ring

omit [NeZero K] in
/-- **The mixed second differences of the row cutoffs** are at most `24 / (n M)²`, `n M ≥ 8`. -/
theorem abs_linkCutoff_second_le (hN : M * K = N) (hK : 2 ≤ K)
    (h8 : 8 ≤ n * M) (c : ι → ZMod K) (x : ι → ZMod (n * N)) (μ α β : ι) :
    |linkCutoff n M c ⟨x + Pi.single α 1 + Pi.single β 1, μ⟩ -
        linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ - linkCutoff n M c ⟨x + Pi.single β 1, μ⟩ +
        linkCutoff n M c ⟨x, μ⟩| ≤ 24 / (n * M : ℕ) ^ 2 := by
  have e : (fun σ ↦ (((Pi.single β 1 : ι → ℤ) σ : ℤ) : ZMod (n * N))) = Pi.single β 1 := by
    funext σ
    rcases eq_or_ne σ β with rfl | h <;> simp [*]
  have h := abs_linkCutoff_add_single_sub_sub_le hN hK h8 c x (Pi.single β 1) μ α
  rw [e, add_right_comm x (Pi.single β 1)] at h
  have hsum : |(((Pi.single β 1 : ι → ℤ) α : ℤ) : ℝ)| +
      ∑ σ ∈ univ.erase α, |(((Pi.single β 1 : ι → ℤ) σ : ℤ) : ℝ)| = 1 := by
    rw [add_sum_erase univ (fun σ ↦ |(((Pi.single β 1 : ι → ℤ) σ : ℤ) : ℝ)|) (mem_univ α),
      Fintype.sum_eq_single β fun σ h ↦ by simp [h]]
    simp
  have hnn : 0 ≤ ∑ σ ∈ univ.erase α, |(((Pi.single β 1 : ι → ℤ) σ : ℤ) : ℝ)| :=
    sum_nonneg fun _ _ ↦ abs_nonneg _
  calc _ = |linkCutoff n M c ⟨x + Pi.single α 1 + Pi.single β 1, μ⟩ -
        linkCutoff n M c ⟨x + Pi.single β 1, μ⟩ -
        (linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ - linkCutoff n M c ⟨x, μ⟩)| := by
        congr 1
        ring
    _ ≤ _ := h
    _ ≤ _ := by
        gcongr
        linarith [abs_nonneg (((Pi.single β 1 : ι → ℤ) α : ℤ) : ℝ)]

omit [LinearOrder ι] in
theorem torusDist_add_single_add_single_le {m : ℕ} [NeZero m] (x : ι → ZMod m) (α β : ι)
    [DecidableEq ι] : torusDist (x + Pi.single α 1 + Pi.single β 1) x ≤ 2 := by
  have h1 := torusDist_add_single_le x α
  have h2 := torusDist_add_single_le (x + Pi.single α 1) β
  rw [torusDist_comm] at h1 h2
  linarith [torusDist_triangle (x + Pi.single α 1 + Pi.single β 1) (x + Pi.single α 1) x]

/-- **The weight is Lipschitz near a site**:
`‖w(b + e_α) - w(b)‖ ≤ C / (n M) · R^{n_P} e^{γ d(z, z') / 2}`. -/
theorem exists_norm_minimizerWeight_add_single_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K], M * K = N → 9 ≤ n * M → 2 ≤ K →
      ∀ {R γ : ℝ}, 1 ≤ R → ∀ {s : (ι → ZMod K) → ℂ}, (∀ a, ‖s a‖ ≤ R) →
      minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ (x : ι → ZMod (n * N)) (μ α : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖minimizerWeight n M K s ⟨x + Pi.single α 1, μ⟩ b' - minimizerWeight n M K s ⟨x, μ⟩ b'‖ ≤
          C / (n * M) * (R ^ minimizerParamCount ι *
            Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)) := by
  refine ⟨3 ^ Fintype.card ι * 3, by positivity,
    fun {n N M K} _ _ _ hN h9 hK R γ hR s hs hRγ x μ α b' ↦ ?_⟩
  have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
  set P := R ^ minimizerParamCount ι *
    Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)
  have hP : 0 ≤ P := by have : (0 : ℝ) ≤ R := by linarith
                        positivity
  have hd1 : torusDist (x + Pi.single α 1) x ≤ 2 := by
    have := torusDist_add_single_le x α
    rw [torusDist_comm] at this
    linarith
  have hd0 : torusDist x x ≤ 2 := by rw [torusDist_self]; norm_num
  rw [minimizerWeight_eq_sum_paramCubesMeeting (by omega) hd1,
    minimizerWeight_eq_sum_paramCubesMeeting (by omega) hd0, ← sum_sub_distrib]
  have hnM : (0 : ℝ) < n * M := by
    have : (0 : ℝ) < ((n * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n * M)
    simpa using this
  have hn' : (n * M) * K = n * N := by rw [mul_assoc, hN]
  calc ‖∑ c ∈ paramCubesMeeting (n * M) K {x}, ((linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ : ℂ) *
        ∏ a ∈ minimizerParams n M K c b', s a -
        (linkCutoff n M c ⟨x, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a)‖
      ≤ ∑ c ∈ paramCubesMeeting (n * M) K {x}, 3 / (n * M) * P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1 := abs_linkCutoff_add_single_sub_le hN hK (by omega) c x μ α
        push_cast at h1
        exact mul_le_mul h1 (norm_prod_minimizerParams_le hN hM hR hs hRγ hc b') (norm_nonneg _)
          (div_nonneg (by norm_num) hnM.le)
    _ = #(paramCubesMeeting (n * M) K {x}) * (3 / (n * M) * P) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 ^ Fintype.card ι * (3 / (n * M) * P) := by
        gcongr
        exact_mod_cast card_paramCubesMeeting_singleton_le hn' (by omega) x
    _ = 3 ^ Fintype.card ι * 3 / (n * M) * P := by ring

/-- **The mixed second differences of the weight** are at most
`C / (n M)² · R^{n_P} e^{γ d(z, z') / 2}`. -/
theorem exists_norm_minimizerWeight_second_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K], M * K = N → 9 ≤ n * M → 2 ≤ K →
      ∀ {R γ : ℝ}, 1 ≤ R → ∀ {s : (ι → ZMod K) → ℂ}, (∀ a, ‖s a‖ ≤ R) →
      minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ (x : ι → ZMod (n * N)) (μ α β : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖minimizerWeight n M K s ⟨x + Pi.single α 1 + Pi.single β 1, μ⟩ b' -
            minimizerWeight n M K s ⟨x + Pi.single α 1, μ⟩ b' -
            minimizerWeight n M K s ⟨x + Pi.single β 1, μ⟩ b' +
            minimizerWeight n M K s ⟨x, μ⟩ b'‖ ≤
          C / (n * M) ^ 2 * (R ^ minimizerParamCount ι *
            Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)) := by
  refine ⟨3 ^ Fintype.card ι * 24, by positivity,
    fun {n N M K} _ _ _ hN h9 hK R γ hR s hs hRγ x μ α β b' ↦ ?_⟩
  have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
  set P := R ^ minimizerParamCount ι *
    Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)
  have hdist : ∀ γ' : ι, torusDist (x + Pi.single γ' 1) x ≤ 2 := fun γ' ↦ by
    have := torusDist_add_single_le x γ'
    rw [torusDist_comm] at this
    linarith
  have hd0 : torusDist x x ≤ 2 := by rw [torusDist_self]; norm_num
  have h6 : 6 ≤ n * M := by omega
  rw [minimizerWeight_eq_sum_paramCubesMeeting h6 (torusDist_add_single_add_single_le x α β),
    minimizerWeight_eq_sum_paramCubesMeeting h6 (hdist α),
    minimizerWeight_eq_sum_paramCubesMeeting h6 (hdist β),
    minimizerWeight_eq_sum_paramCubesMeeting h6 hd0,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  have hnM : (0 : ℝ) < n * M := by
    have : (0 : ℝ) < ((n * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n * M)
    simpa using this
  have hn' : (n * M) * K = n * N := by rw [mul_assoc, hN]
  calc _ ≤ ∑ c ∈ paramCubesMeeting (n * M) K {x}, 24 / (n * M) ^ 2 * P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        have e : ∀ a b c d Q : ℂ, a * Q - b * Q - c * Q + d * Q = (a - b - c + d) * Q :=
          fun _ _ _ _ _ ↦ by ring
        rw [e, norm_mul]
        have h1 := abs_linkCutoff_second_le hN hK (by omega) c x μ α β
        push_cast at h1
        refine mul_le_mul ?_ (norm_prod_minimizerParams_le hN hM hR hs hRγ hc b') (norm_nonneg _)
          (div_nonneg (by norm_num) (by positivity))
        push_cast [← Complex.ofReal_sub, ← Complex.ofReal_add]
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact h1
    _ = #(paramCubesMeeting (n * M) K {x}) * (24 / (n * M) ^ 2 * P) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 ^ Fintype.card ι * (24 / (n * M) ^ 2 * P) := by
        gcongr
        exact_mod_cast card_paramCubesMeeting_singleton_le hn' (by omega) x
    _ = 3 ^ Fintype.card ι * 24 / (n * M) ^ 2 * P := by ring

end WeightRegularity

section Kernel

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

variable (n M K) in
/-- **The weakened straight-line minimiser** `H(s)(b, b') = H(b, b') w(b, b'; s)`: the kernel of
`H = lineLandauMinimizer n N 1` from the coarse link `b'` to the fine link `b`, weakened in the row
variable (MBM1 (photon-weakened-definitions)). -/
noncomputable def weakenedLineMinimizer (s : (ι → ZMod K) → ℂ) :
    Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℂ :=
  fun b b' ↦ ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
    LatticeLink (ι → ZMod (n * N)) ι → ℝ) b : ℂ) * minimizerWeight n M K s b b'

/-- At `s = 1` the weakened kernel is the kernel of `H`. -/
theorem weakenedLineMinimizer_one (hN : M * K = N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    weakenedLineMinimizer n M K 1 b b' = ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) b : ℂ) := by
  rw [weakenedLineMinimizer, minimizerWeight_one hN h2 hK, mul_one]

/-- **The weakened kernel decays, uniformly in the block side and the torus**: there are
`C` and `γ > 0` such that on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, `n_P log R ≤ γ M`,
`|H(s)(b, b')| ≤ C n⁻¹ R^{n_P} e^{-γ d(z, z') / 2}`, `z` the block of `b`, `z'` the initial site
of `b'`. -/
theorem exists_norm_weakenedLineMinimizer_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], M * K = N →
      0 < M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖weakenedLineMinimizer n M K s b b'‖ ≤ C * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
          Real.exp (-(γ / 2 * torusDist (torusBlockIndex n N b.site) b'.site)) := by
  obtain ⟨C, γ₀, hγ₀, hH⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  refine ⟨max C 0, γ₀ / (Fintype.card ι + 1), by positivity,
    fun n N M K _ _ _ hN hM hK R hR hRγ s hs b b' ↦ ?_⟩
  set γ := γ₀ / (Fintype.card ι + 1)
  set δ := torusDist (torusBlockIndex n N b.site) b'.site
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hd1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  -- the kernel of `H` in the torus distance
  have hker : |(lineLandauMinimizer n N 1 (Pi.single b' 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) b| ≤ max C 0 * (n : ℝ)⁻¹ * Real.exp (-(γ * δ)) := by
    have h := hH n N b'.site b'.dir b.site b.dir
    have hdist : γ * δ ≤ γ₀ * ‖fun σ ↦ (torusBlockIndex n N b.site σ - b'.site σ).valMinAbs‖ := by
      have h1 := torusDist_le_card_mul_norm (torusBlockIndex n N b.site) b'.site
      have h2 : 0 ≤ ‖fun σ ↦ (torusBlockIndex n N b.site σ - b'.site σ).valMinAbs‖ := norm_nonneg _
      simp only [γ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
      nlinarith
    calc _ ≤ C * (n : ℝ)⁻¹ * Real.exp (-(γ₀ *
          ‖fun σ ↦ (torusBlockIndex n N b.site σ - b'.site σ).valMinAbs‖)) := h
      _ ≤ max C 0 * (n : ℝ)⁻¹ * Real.exp (-(γ * δ)) := by
          gcongr
          · exact le_max_left _ _
  have hw := norm_minimizerWeight_le hN hM hK hR hs b b'
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hexp : Real.exp (minimizerParamCount ι * Real.log R * (1 + δ / M)) *
      Real.exp (-(γ * δ)) ≤ R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ)) := by
    rw [← Real.exp_add]
    have hRp : R ^ minimizerParamCount ι = Real.exp (minimizerParamCount ι * Real.log R) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
    rw [hRp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : minimizerParamCount ι * Real.log R * (δ / M) ≤ γ / 2 * δ := by
      have := mul_le_mul_of_nonneg_right hRγ (div_nonneg hδ hMR.le)
      calc minimizerParamCount ι * Real.log R * (δ / M) ≤ γ / 2 * M * (δ / M) := this
        _ = γ / 2 * δ := by field_simp
    nlinarith
  rw [weakenedLineMinimizer, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |(lineLandauMinimizer n N 1 (Pi.single b' 1) : LatticeLink (ι → ZMod (n * N)) ι → ℝ) b| *
        ‖minimizerWeight n M K s b b'‖
      ≤ (max C 0 * (n : ℝ)⁻¹ * Real.exp (-(γ * δ))) *
          Real.exp (minimizerParamCount ι * Real.log R * (1 + δ / M)) :=
        mul_le_mul hker hw (norm_nonneg _) (by positivity)
    _ = max C 0 * (n : ℝ)⁻¹ * (Real.exp (minimizerParamCount ι * Real.log R * (1 + δ / M)) *
          Real.exp (-(γ * δ))) := by ring
    _ ≤ max C 0 * (n : ℝ)⁻¹ * (R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

end Kernel

section KernelRegularity

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

/-- The discrete product rule for the weakened kernel:
`n (H(s)(b + e) - H(s)(b)) = n (H(b + e) - H(b)) w(b + e) + H(b) n (w(b + e) - w(b))`. -/
theorem mul_sub_weakenedLineMinimizer_eq (s : (ι → ZMod K) → ℂ) (y y' : ι → ZMod (n * N))
    (μ : ι) (b' : LatticeLink (ι → ZMod N) ι) :
    (n : ℂ) * (weakenedLineMinimizer n M K s ⟨y', μ⟩ b' - weakenedLineMinimizer n M K s ⟨y, μ⟩ b') =
      ((n * ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y', μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single b' 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩) : ℝ) : ℂ) *
        minimizerWeight n M K s ⟨y', μ⟩ b' +
      ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩ : ℂ) *
        ((n : ℂ) * (minimizerWeight n M K s ⟨y', μ⟩ b' - minimizerWeight n M K s ⟨y, μ⟩ b')) := by
  have e : ∀ x : ι → ZMod (n * N), weakenedLineMinimizer n M K s ⟨x, μ⟩ b' =
      ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨x, μ⟩ : ℂ) * minimizerWeight n M K s ⟨x, μ⟩ b' :=
    fun _ ↦ rfl
  rw [e, e]
  push_cast
  ring

/-- **The first differences of the weakened kernel decay**, uniformly in the side and the
torus (MBM1 (photon-weakened-regularity), first kernel): on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`,
`n_P log R ≤ γ M / 2`, `n M ≥ 9`,
`‖n (H(s)(b + e_α, b') - H(s)(b, b'))‖ ≤ C n⁻¹ R^{n_P} e^{-γ d(z, z') / 2}`. -/
theorem exists_norm_mul_sub_weakenedLineMinimizer_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], M * K = N →
      9 ≤ n * M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (y : ι → ZMod (n * N)) (μ α : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖(n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ b' -
            weakenedLineMinimizer n M K s ⟨y, μ⟩ b')‖ ≤
          C * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ / 2 * torusDist (torusBlockIndex n N y) b'.site)) := by
  obtain ⟨C₀, γ₀, hγ₀, hH⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, hD⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨Cw, hCw0, hW⟩ := exists_norm_minimizerWeight_add_single_sub_le (ι := ι)
  have hd1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  set γ := min γ₀ γ₁ / (Fintype.card ι + 1)
  have hγ : 0 < γ := div_pos (lt_min hγ₀ hγ₁) hd1
  have hγ₀' : γ * (Fintype.card ι + 1) ≤ γ₀ := by
    simp only [γ]; rw [div_mul_cancel₀ _ hd1.ne']; exact min_le_left _ _
  have hγ₁' : γ * (Fintype.card ι + 1) ≤ γ₁ := by
    simp only [γ]; rw [div_mul_cancel₀ _ hd1.ne']; exact min_le_right _ _
  refine ⟨max C₁ 0 + max C₀ 0 * Cw, γ, hγ,
    fun n N M K _ _ _ hN h9 hK R hR hRγ s hs y μ α b' ↦ ?_⟩
  obtain ⟨z', ν⟩ := b'
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
    exact_mod_cast this
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set δ := torusDist (torusBlockIndex n N y) z'
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  set P := R ^ minimizerParamCount ι * Real.exp (γ / 2 * δ)
  have hR0 : 0 ≤ R := by linarith
  have hP : 0 ≤ P := by positivity
  set E := Real.exp (-(γ * δ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  -- the four factors
  have hDb : |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y + Pi.single α 1, μ⟩ -
      (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤ max C₁ 0 * (n : ℝ)⁻¹ * E :=
    (hD n N z' ν y μ α).trans (by
      gcongr
      · exact le_max_left _ _
      · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₁' _ _)
  have hHb : |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤ max C₀ 0 * (n : ℝ)⁻¹ * E :=
    (hH n N z' ν y μ).trans (by
      gcongr
      · exact le_max_left _ _
      · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₀' _ _)
  have hwb : ‖minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩‖ ≤ P := by
    refine norm_minimizerWeight_le_of_torusDist_le hN (by omega)
      (Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9) hK hR hs hRγ (x := y) ?_ μ ⟨z', ν⟩
    have := torusDist_add_single_le y α
    rw [torusDist_comm] at this
    linarith
  have hdw : ‖(n : ℂ) * (minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
      minimizerWeight n M K s ⟨y, μ⟩ ⟨z', ν⟩)‖ ≤ Cw * P := by
    rw [norm_mul, Complex.norm_natCast]
    have h := hW hN h9 hK hR hs hRγ y μ α ⟨z', ν⟩
    calc (n : ℝ) * ‖minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
          minimizerWeight n M K s ⟨y, μ⟩ ⟨z', ν⟩‖ ≤ n * (Cw / (n * M) * P) :=
          mul_le_mul_of_nonneg_left h hnR.le
      _ = Cw / M * P := by field_simp
      _ ≤ Cw * P := by
          gcongr
          exact div_le_self hCw0 hM1
  rw [mul_sub_weakenedLineMinimizer_eq]
  have hexp : E * P = R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ)) := by
    simp only [E, P]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  calc _ ≤ ‖((n * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y + Pi.single α 1, μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩) : ℝ) : ℂ) *
        minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩‖ +
      ‖((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩ : ℂ) *
        ((n : ℂ) * (minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
          minimizerWeight n M K s ⟨y, μ⟩ ⟨z', ν⟩))‖ := norm_add_le _ _
    _ ≤ (max C₁ 0 * (n : ℝ)⁻¹ * E) * P + (max C₀ 0 * (n : ℝ)⁻¹ * E) * (Cw * P) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        exact add_le_add (mul_le_mul hDb hwb (norm_nonneg _) (by positivity))
          (mul_le_mul hHb hdw (norm_nonneg _) (by positivity))
    _ = (max C₁ 0 + max C₀ 0 * Cw) * (n : ℝ)⁻¹ * (E * P) := by ring
    _ = _ := by rw [hexp]; ring

/-- **The Hölder differences of the weakened kernel decay**, uniformly in the side and the
torus (MBM1 (photon-weakened-regularity), Hölder kernel): for `0 ≤ θ < 1` and a displacement `r`
of length `|r| ≤ n` (one coarse unit), on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`,
`n_P log R ≤ γ M / 2`, `n M ≥ 9`,
`‖n (H(s)(b + r + e_α) - H(s)(b + r)) - n (H(s)(b + e_α) - H(s)(b))‖ ≤
C n⁻¹ (|r| / n)^θ R^{n_P} e^{-γ d(z, z') / 2}`. -/
theorem exists_norm_sub_mul_sub_weakenedLineMinimizer_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], M * K = N →
      9 ≤ n * M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (y : ι → ZMod (n * N)) (r : ι → ℤ), ∑ σ, |(r σ : ℝ)| ≤ n →
      ∀ (μ α : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖(n : ℂ) * (weakenedLineMinimizer n M K s
              ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ b' -
            weakenedLineMinimizer n M K s ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ b') -
          (n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ b' -
            weakenedLineMinimizer n M K s ⟨y, μ⟩ b')‖ ≤
          C * (n : ℝ)⁻¹ * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ * R ^ minimizerParamCount ι *
            Real.exp (-(γ / 2 * torusDist (torusBlockIndex n N y) b'.site)) := by
  obtain ⟨C₀, γ₀, hγ₀, hH⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, hD⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, hHo⟩ :=
    exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le (ι := ι) hθ0 hθ1
  obtain ⟨Cw, hCw0, hW⟩ := exists_norm_minimizerWeight_add_single_sub_le (ι := ι)
  obtain ⟨Cw2, hCw20, hW2⟩ := exists_norm_minimizerWeight_second_le (ι := ι)
  have hd1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  set γ := min (min γ₀ γ₁) (min γ₂ 1) / (Fintype.card ι + 1)
  have hγm : 0 < min (min γ₀ γ₁) (min γ₂ 1) := lt_min (lt_min hγ₀ hγ₁) (lt_min hγ₂ one_pos)
  have hγ : 0 < γ := div_pos hγm hd1
  have hγ' : γ * (Fintype.card ι + 1) = min (min γ₀ γ₁) (min γ₂ 1) := by
    simp only [γ]; rw [div_mul_cancel₀ _ hd1.ne']
  have hγ₀' : γ * (Fintype.card ι + 1) ≤ γ₀ := by
    rw [hγ']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hγ₁' : γ * (Fintype.card ι + 1) ≤ γ₁ := by
    rw [hγ']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hγ₂' : γ * (Fintype.card ι + 1) ≤ γ₂ := by
    rw [hγ']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 := by
    have : γ * (Fintype.card ι + 1) ≤ 1 := by
      rw [hγ']; exact (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  set F := Real.exp (Fintype.card ι + 2)
  have hF1 : 1 ≤ F := Real.one_le_exp (by positivity)
  refine ⟨F ^ 2 * (max C₂ 0 + max C₁ 0 * Cw + max C₁ 0 * Cw + max C₀ 0 * Cw2), γ, hγ,
    fun n N M K _ _ _ hN h9 hK R hR hRγ s hs y r hr μ α b' ↦ ?_⟩
  obtain ⟨z', ν⟩ := b'
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hnM : (0 : ℝ) < n * M := by positivity
  set rZ : ι → ZMod (n * N) := fun σ ↦ (r σ : ZMod (n * N))
  set ℓ := ∑ σ, |(r σ : ℝ)|
  have hℓ0 : 0 ≤ ℓ := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hℓnat : ∑ σ, ((r σ).natAbs : ℝ) = ℓ := by
    simp only [ℓ, Nat.cast_natAbs, Int.cast_abs]
  set ρ := ℓ / n
  have hρ0 : 0 ≤ ρ := div_nonneg hℓ0 hnR.le
  have hρ1 : ρ ≤ 1 := by rw [div_le_one hnR]; exact hr
  have hρθ : ρ ≤ ρ ^ θ := Real.self_le_rpow_of_le_one hρ0 hρ1 hθ1.le
  have hρθ0 : 0 ≤ ρ ^ θ := Real.rpow_nonneg hρ0 _
  have hR0 : 0 ≤ R := by linarith
  set δ := torusDist (torusBlockIndex n N y) z'
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  set P := R ^ minimizerParamCount ι * Real.exp (γ / 2 * δ)
  have hP : 0 ≤ P := by positivity
  set E := Real.exp (-(γ * δ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  -- shifting the base point by at most `n + 1`
  have hshift : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 →
      torusDist (torusBlockIndex n N p) z' ≤ δ + (Fintype.card ι + 2) ∧
        δ ≤ torusDist (torusBlockIndex n N p) z' + (Fintype.card ι + 2) := fun p hp ↦ by
    have h1 := torusDist_torusBlockIndex_le_add p y z'
    have h2 := torusDist_torusBlockIndex_le_add y p z'
    rw [torusDist_comm y p] at h2
    have h3 : torusDist p y / n ≤ 2 := by
      rw [div_le_iff₀ hnR]; linarith
    constructor <;> linarith
  have hPp : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 →
      R ^ minimizerParamCount ι * Real.exp (γ / 2 * torusDist (torusBlockIndex n N p) z') ≤
        F * P := fun p hp ↦ by
    have h := (hshift p hp).1
    simp only [P, F]
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith
  have hEp : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 →
      Real.exp (-(γ * torusDist (torusBlockIndex n N p) z')) ≤ F * E := fun p hp ↦ by
    have h := (hshift p hp).2
    simp only [E, F]
    rw [← Real.exp_add]
    gcongr
    nlinarith
  -- the kernel and the weight
  set H : LatticeLink (ι → ZMod (n * N)) ι → ℝ :=
    (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) : LatticeLink (ι → ZMod (n * N)) ι → ℝ)
  set w : (ι → ZMod (n * N)) → ℂ := fun p ↦ minimizerWeight n M K s ⟨p, μ⟩ ⟨z', ν⟩
  have hHp : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 → ∀ μ' α' : ι,
      |(n : ℝ) * (H ⟨p + Pi.single α' 1, μ'⟩ - H ⟨p, μ'⟩)| ≤ max C₁ 0 * (n : ℝ)⁻¹ * (F * E) :=
    fun p hp μ' α' ↦ (hD n N z' ν p μ' α').trans (by
      gcongr
      · exact le_max_left _ _
      · exact (exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₁' _ _).trans (hEp p hp))
  have hy0 : torusDist y y ≤ n + 1 := by rw [torusDist_self]; positivity
  have hy'y : torusDist (y + rZ) y ≤ ℓ := by
    have := torusDist_add_intCast_le y r
    rw [hℓnat] at this
    exact this
  have hy' : torusDist (y + rZ) y ≤ n + 1 := by linarith
  have hstep1 : ∀ x : ι → ZMod (n * N), ∀ α' : ι, torusDist (x + Pi.single α' 1) x ≤ 2 :=
    fun x α' ↦ by
      have := torusDist_add_single_le x α'
      rw [torusDist_comm] at this
      linarith
  have hwP : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 → ∀ q : ι → ZMod (n * N),
      torusDist q p ≤ 2 → ‖w q‖ ≤ F * P := fun p hp q hq ↦
    (norm_minimizerWeight_le_of_torusDist_le hN (by omega) hM0 hK hR hs hRγ hq μ ⟨z', ν⟩).trans
      (hPp p hp)
  have hdwP : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 → ∀ α' : ι,
      ‖w (p + Pi.single α' 1) - w p‖ ≤ Cw / (n * M) * (F * P) := fun p hp α' ↦
    (hW hN h9 hK hR hs hRγ p μ α' ⟨z', ν⟩).trans
      (mul_le_mul_of_nonneg_left (hPp p hp) (div_nonneg hCw0 hnM.le))
  -- the decomposition
  rw [mul_sub_weakenedLineMinimizer_eq, mul_sub_weakenedLineMinimizer_eq]
  change ‖((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) : ℝ) : ℂ) *
      w (y + rZ + Pi.single α 1) + (H ⟨y + rZ, μ⟩ : ℂ) *
      ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ))) -
    ((((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + Pi.single α 1) +
      (H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * (w (y + Pi.single α 1) - w y))))‖ ≤ _
  have e : ((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) : ℝ) : ℂ) *
      w (y + rZ + Pi.single α 1) + (H ⟨y + rZ, μ⟩ : ℂ) *
      ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ))) -
    ((((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + Pi.single α 1) +
      (H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * (w (y + Pi.single α 1) - w y)))) =
    (((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) -
        n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + rZ + Pi.single α 1) +
      ((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) *
        (w (y + rZ + Pi.single α 1) - w (y + Pi.single α 1))) +
    ((((H ⟨y + rZ, μ⟩ - H ⟨y, μ⟩ : ℝ) : ℂ) *
        ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ)))) +
      (H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * ((w (y + rZ + Pi.single α 1) - w (y + rZ)) -
        (w (y + Pi.single α 1) - w y)))) := by
    push_cast
    ring
  rw [e]
  -- the four bounds
  have hT1 : ‖((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) -
        n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + rZ + Pi.single α 1)‖ ≤
      (max C₂ 0 * (n : ℝ)⁻¹ * ρ ^ θ * E) * (F * P) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((hHo n N z' ν y r hr μ α).trans ?_) (hwP _ hy' _ (hstep1 _ _))
      (norm_nonneg _) (by positivity)
    gcongr
    · exact le_max_left _ _
    · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₂' _ _
  have hT2 : ‖((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) *
        (w (y + rZ + Pi.single α 1) - w (y + Pi.single α 1))‖ ≤
      (max C₁ 0 * (n : ℝ)⁻¹ * (F * E)) * (ρ * (Cw * (F * P))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hHp y hy0 μ α) ?_ (norm_nonneg _) (by positivity)
    rw [add_right_comm y rZ]
    have h := norm_add_intCast_sub_le w (y + Pi.single α 1) r (B := Cw / (n * M) * (F * P))
      fun p ν' hp ↦ by
        refine hdwP p ?_ ν'
        rw [hℓnat] at hp
        have := torusDist_add_single_le y α
        rw [torusDist_comm] at this
        linarith [torusDist_triangle p (y + Pi.single α 1) y]
    rw [hℓnat] at h
    refine h.trans ?_
    calc ℓ * (Cw / (n * M) * (F * P)) = ρ * (Cw / M * (F * P)) := by
          simp only [ρ]; field_simp
      _ ≤ ρ * (Cw * (F * P)) := by
          gcongr
          exact div_le_self hCw0 hM1
  have hT3 : ‖((H ⟨y + rZ, μ⟩ - H ⟨y, μ⟩ : ℝ) : ℂ) *
        ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ)))‖ ≤
      (ρ * (max C₁ 0 * (n : ℝ)⁻¹ * (F * E))) * (Cw * (F * P)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · have h := norm_add_intCast_sub_le (fun p ↦ H ⟨p, μ⟩) y r
        (B := max C₁ 0 * (n : ℝ)⁻¹ * (F * E) / n) fun p ν' hp ↦ by
          rw [hℓnat] at hp
          have h1 := hHp p (by linarith) μ ν'
          rw [abs_mul, abs_of_pos hnR] at h1
          rw [Real.norm_eq_abs, le_div_iff₀ hnR, mul_comm]
          exact h1
      rw [hℓnat, Real.norm_eq_abs] at h
      refine h.trans (le_of_eq ?_)
      simp only [ρ]
      ring
    · rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖w (y + rZ + Pi.single α 1) - w (y + rZ)‖
          ≤ n * (Cw / (n * M) * (F * P)) :=
            mul_le_mul_of_nonneg_left (hdwP _ hy' α) hnR.le
        _ = Cw / M * (F * P) := by field_simp
        _ ≤ Cw * (F * P) := by
            gcongr
            exact div_le_self hCw0 hM1
  have hT4 : ‖(H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * ((w (y + rZ + Pi.single α 1) - w (y + rZ)) -
        (w (y + Pi.single α 1) - w y)))‖ ≤
      (max C₀ 0 * (n : ℝ)⁻¹ * E) * (ρ * (Cw2 * (F * P))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((hH n N z' ν y μ).trans ?_) ?_ (norm_nonneg _) (by positivity)
    · gcongr
      · exact le_max_left _ _
      · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₀' _ _
    · rw [norm_mul, Complex.norm_natCast]
      have h := norm_add_intCast_sub_le (fun p ↦ w (p + Pi.single α 1) - w p) y r
        (B := Cw2 / (n * M) ^ 2 * (F * P)) fun p ν' hp ↦ by
          rw [hℓnat] at hp
          have h2 := hW2 hN h9 hK hR hs hRγ p μ α ν' ⟨z', ν⟩
          have e2 : w (p + Pi.single ν' 1 + Pi.single α 1) - w (p + Pi.single ν' 1) -
              (w (p + Pi.single α 1) - w p) =
              w (p + Pi.single α 1 + Pi.single ν' 1) - w (p + Pi.single α 1) -
                w (p + Pi.single ν' 1) + w p := by
            rw [add_right_comm p (Pi.single ν' 1)]
            ring
          change ‖w (p + Pi.single ν' 1 + Pi.single α 1) - w (p + Pi.single ν' 1) -
              (w (p + Pi.single α 1) - w p)‖ ≤ _
          rw [e2]
          exact h2.trans (mul_le_mul_of_nonneg_left (hPp p (by linarith))
            (div_nonneg hCw20 (by positivity)))
      rw [hℓnat] at h
      calc (n : ℝ) * ‖w (y + rZ + Pi.single α 1) - w (y + rZ) - (w (y + Pi.single α 1) - w y)‖
          ≤ n * (ℓ * (Cw2 / (n * M) ^ 2 * (F * P))) := mul_le_mul_of_nonneg_left h hnR.le
        _ = ρ * (Cw2 / M ^ 2 * (F * P)) := by simp only [ρ]; field_simp
        _ ≤ ρ * (Cw2 * (F * P)) := by
            gcongr
            exact div_le_self hCw20 (one_le_pow₀ hM1)
  have hexp : E * P = R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ)) := by
    simp only [E, P]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hC₀ : 0 ≤ max C₀ 0 := le_max_right _ _
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hF : F ≤ F ^ 2 := le_self_pow₀ hF1 two_ne_zero
  set X := (n : ℝ)⁻¹ * (E * P)
  have hX : 0 ≤ X := by positivity
  calc _ ≤ ((max C₂ 0 * (n : ℝ)⁻¹ * ρ ^ θ * E) * (F * P) +
          (max C₁ 0 * (n : ℝ)⁻¹ * (F * E)) * (ρ * (Cw * (F * P)))) +
        ((ρ * (max C₁ 0 * (n : ℝ)⁻¹ * (F * E))) * (Cw * (F * P)) +
          (max C₀ 0 * (n : ℝ)⁻¹ * E) * (ρ * (Cw2 * (F * P)))) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hT1 hT2)) ((norm_add_le _ _).trans (add_le_add hT3 hT4)))
    _ = F * (max C₂ 0 * ρ ^ θ * X) + F ^ 2 * (max C₁ 0 * Cw * ρ * X) +
          F ^ 2 * (max C₁ 0 * Cw * ρ * X) + F * (max C₀ 0 * Cw2 * ρ * X) := by
        simp only [X]; ring
    _ ≤ F ^ 2 * (max C₂ 0 * ρ ^ θ * X) + F ^ 2 * (max C₁ 0 * Cw * ρ ^ θ * X) +
          F ^ 2 * (max C₁ 0 * Cw * ρ ^ θ * X) + F ^ 2 * (max C₀ 0 * Cw2 * ρ ^ θ * X) := by
        gcongr
    _ = _ := by simp only [X, hexp]; ring

end KernelRegularity

end LatticeGauge.Abelian
