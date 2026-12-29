/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette

/-!
# The coarse plaquette of the block average to first order

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, (47)–(50): the
derivative of the double-contour average (0.4) of CMP 109 at the identity is the linearised average
`Q₁ = linearAverageC`, and its coarse curl is the block average `Q₂` of the fine curls over the
`L × L` squares, `d Q₁ = Q₂ d` ((48), `curlC_linearAverageC`). This file states the same identity
for the **actual** (nonlinear) average at the level of the group, with an explicit second-order
remainder, and the masses of the kernel `Q₂`.

## Main results

* `norm_plaquetteHolonomy_sub_one_sub_curlC_le`: (49) before norms, `V(∂p) = 1 + i curl Z(p)` up
  to `¾ (4 s)²` for `V = exp (i Z)`, `‖Z‖ ≤ s ≤ 1/4` on the links of `p`;
  `norm_plaquetteHolonomy_sub_one_sub_curlC_le_of_le`: the same up to `429 t²` for links
  `1 + i m` up to `42 t²` with `‖m‖ ≤ 2 t`.
* `norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_sub_sum_le`: **the coarse plaquette of the
  average to first order**. If `V = exp (i Z)` with `‖Z‖ ≤ s` on the links within `(2 d + 3) L` of
  the centre `y` of the block `z` and `42 t ≤ 1`, `t = (2 d L + 2 L) s`, the coarse plaquette
  `(z; μ ν)` of `M V` is `1 + ∑_n L^{-d} ∑_{s', t' < L} (V(∂p_{n s' t'}) - 1)` up to `430 t²`,
  `p_{n s' t'}` the fine plaquette `(y + n + s' e_μ + t' e_ν; μ ν)`.
* `norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_sub_sum_baseAxial_le`: **CMP 98
  Proposition 1 to first order**: for a field `U` whose plaquettes within `(2 d + 3) L + 1` of `y`
  are within `δ` of `1`, the coarse plaquette of `M U` is
  `1 + ∑_n L^{-d} ∑_{s', t'} (V(∂p_{n s' t'}) - 1)`, `V = baseAxial U y` the axial gauge from `y`,
  up to `430 κ² (L² δ)²`, `κ = π (d + 1) (2 d + 3)`, under the hypotheses of
  `norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near` (which it refines: the leading
  term there is the norm bound `L² δ` of the sum).
* `norm_sum_blockOffsets_smul_sum_range_sum_range_le`: the kernel `Q₂` has total mass `L²`.
* `sum_blockOffsets_mul_sum_range_sum_range_corner`: **the corner masses of `Q₂`** for odd
  `L = 2 h + 1`: the fine plaquettes `y + n + s' e_μ + t' e_ν` with `n_μ + s' ≥ h` and
  `n_ν + t' ≥ h` (the fine plaquettes at or beyond the far corner `y + h (e_μ + e_ν)` of the
  block) carry the mass `(h + 1)²`; `le_sum_blockOffsets_mul_sum_range_sum_range_corner`:
  a function `≥ a` off this quadrant and `≥ -b` on it has kernel average
  `≥ (L² - (h + 1)²) a - (h + 1)² b`. For `L = 3` (`h = 1`) the masses are `4` and `5`
  (`five_mul_sub_four_mul_le_sum_blockOffsets_corner`): research note rs31 §2.2, the kernel
  masses on which its counterexample to the same-parameter preparation of CMP 102b (1985), 277,
  Appendix A, (11) rests (the negated theorem is
  `not_forall_exists_mixedCurvatureSmall_preparation`, LargeField/PreparationCounterexample).
* `le_map_plaquetteHolonomy_torusBlockAverageMap_sub_one`: **the coarse plaquette of a field with
  a positive side**: for `L = 3`, `‖φ‖ ≤ 1` and plaquettes within `δ` of `1` near the block, a
  lower bound `a` for `φ (V(∂p) - 1)` on the side cells of the kernel gives
  `φ (M U(∂p) - 1) ≥ 5 a - 4 δ - 430 κ² (9 δ)²` (the certificate on the previous result).
* `exists_curl_eq_planar`: **a planar curvature of total sum zero is exact on the torus**
  (rs31 (2.7)): the curl of a link field depending on the `μ`, `ν` coordinates only and `0` in
  the other directions, bounded by `2 ∑ |g|`; `sum_filter_val_lt_add_one_sub`: the first
  difference of the partial sums of a zero-sum function on `ℤ/P`;
  `exists_curl_eq_planar_sub_reflect`: the same for the reflection-odd curvature
  `g₀(x, y) - g₀(x, c - y)`. The data of that counterexample start from it.
* `sum_sum_blockOffsets_smul_sum_range_sum_range_eq_zero`: **the kernel `Q₂` of a reflection-odd
  function has zero sum over reflection-closed rows** (rs31 §2.3, the reflection `x_ν ↦ c - x_ν`
  of one coordinate); `sum_curlC_linearAverageC_eq_zero`: the same for the coarse curls of
  `Q₁ Z` (`curlC_linearAverageC`); `curlC_linearAverageC_congr`: planar fine curls have planar
  coarse curls.
* `curl_add_sum_range_min_eq_zero`: **column-flat data**: adding the partial column sums of the
  curl to the `μ` links flattens the `μ ν` plaquettes of `m` rows; the coarse data of the
  counterexample (one reflection, no boundary potential); `curl_add_sum_range_min_of_ne`: the
  other plaquettes keep the curl of the field when its `μ ν` curls are planar.
* `plaquetteHolonomy_baseAxial_of_forall_box`: **the axial gauge keeps a plaquette whose box
  commutes with it**: `V(∂p) = U(∂p)`, `V = baseAxial U y`, when `U` commutes with `U(∂p)` on the
  links of the box between `y` and `p` (the side cells of the counterexample, where `U` is
  diagonal); `plaquetteHolonomy_baseAxial_of_commute`, `pathHolonomy_mem_of_forall_mem_pathLinks`.

## References

* T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, (47)–(51).
* T. Bałaban, *The variational problem and background fields in renormalization group method for
  lattice gauge theories*, CMP 102 (1985), 277, Appendix A.
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

variable {ι : Type*}

/-! ### The plaquette of `exp (i Z)` -/

section Plaquette

variable [LinearOrder ι] {A : Type*} [CStarAlgebra A] {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **The plaquette of `exp (i Z)` is `1 + i curl Z` to first order** (T. Bałaban, CMP 98
(1985), 17, (49) before norms): `‖V(∂p) - 1 - i curl Z(p)‖ ≤ ¾ (4 s)²` if `V = exp (i Z)` with
`‖Z‖ ≤ s ≤ 1/4` on the links of `p`. -/
theorem norm_plaquetteHolonomy_sub_one_sub_curlC_le (V : LatticeLink X ι → unitary A)
    (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) {s : ℝ}
    (hV : ∀ l ∈ pathLinks e p.site (plaquetteWord p),
      (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s) (hs : 4 * s ≤ 1) :
    ‖((plaquetteHolonomy e V p : unitary A) : A) - 1 - I • curlC e Z p‖ ≤
      3 / 4 * (4 * s) ^ 2 := by
  have hP : ((plaquetteHolonomy e V p : unitary A) : A) =
      ((pathGens e Z p.site (plaquetteWord p)).map NormedSpace.exp).prod := by
    rw [plaquetteHolonomy_eq_pathHolonomy]
    exact coe_pathHolonomy_eq_prod_exp e V Z _ _ fun l hl ↦ (hV l hl).1
  have hσ := sum_norm_pathGens_le e Z p.site (plaquetteWord p) fun l hl ↦ (hV l hl).2
  have hlen : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
  rw [hlen] at hσ
  have hcurl : I • curlC e Z p = (pathGens e Z p.site (plaquetteWord p)).sum := by
    rw [curlC_eq_pathGens, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rw [hcurl, hP]
  set G := pathGens e Z p.site (plaquetteWord p)
  have hσ0 : 0 ≤ (G.map (‖·‖)).sum := List.sum_nonneg (by simp)
  have hq := NormedSpace.norm_prod_exp_sub_one_sub_sum_le G
  have hq' := real_exp_sub_one_sub_le hσ0 (hσ.trans hs)
  have hsq := pow_le_pow_left₀ hσ0 hσ 2
  linarith

/-- **A plaquette whose links are `1 + i m` to second order is `1 + i curl m`**
(`norm_mul_mul_inv_mul_inv_sub_le_of_le`): if `‖W l - 1 - i m(l)‖ ≤ 42 t²` and `‖m(l)‖ ≤ 2 t` on
the four links of `p`, `0 ≤ t` and `42 t ≤ 1`, then `‖W(∂p) - 1 - i curl m(p)‖ ≤ 429 t²`. The
coarse mixed plaquettes of the counterexample: exact data links `exp (i m)` and averaged links
`1 + i Q₁ Z` (`norm_torusBlockAverageMap_sub_one_sub_le`), with `curl m = 0`. -/
theorem norm_plaquetteHolonomy_sub_one_sub_curlC_le_of_le (W : LatticeLink X ι → unitary A)
    (m : LatticeLink X ι → A) (p : LatticePlaquette X ι) {t : ℝ} (ht0 : 0 ≤ t) (ht : 42 * t ≤ 1)
    (hW : ∀ l ∈ ({⟨p.site, p.dir1⟩, ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩,
        ⟨p.site, p.dir2⟩} : Set (LatticeLink X ι)),
      ‖(W l : A) - 1 - I • m l‖ ≤ 42 * t ^ 2 ∧ ‖m l‖ ≤ 2 * t) :
    ‖((plaquetteHolonomy e W p : unitary A) : A) - 1 - I • curlC e m p‖ ≤ 429 * t ^ 2 := by
  have hn (l : LatticeLink X ι) (h : ‖m l‖ ≤ 2 * t) : ‖I • m l‖ ≤ 2 * t := by
    rwa [norm_smul, Complex.norm_I, one_mul]
  obtain ⟨h₁, a₁⟩ := hW ⟨p.site, p.dir1⟩ (by simp)
  obtain ⟨h₂, a₂⟩ := hW ⟨p.site + e p.dir1, p.dir2⟩ (by simp)
  obtain ⟨h₃, a₃⟩ := hW ⟨p.site + e p.dir2, p.dir1⟩ (by simp)
  obtain ⟨h₄, a₄⟩ := hW ⟨p.site, p.dir2⟩ (by simp)
  have hsq := norm_mul_mul_inv_mul_inv_sub_le_of_le _ _ _ _ _ _ _ _ ht0 ht h₁ h₂ h₃ h₄
    (hn _ a₁) (hn _ a₂) (hn _ a₃) (hn _ a₄)
  rw [curlC_eq_sub]
  simp only [smul_sub, smul_add]
  exact hsq

end Plaquette

/-! ### The mass of the kernel -/

section Mass

variable [Fintype ι] [DecidableEq ι] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The kernel `Q₂` has total mass `L²`**: if `‖F n s t‖ ≤ B` on the `L ^ (d + 2)` terms, the
kernel average `∑_n L^{-d} ∑_{s, t < L} F n s t` is at most `L² B`. -/
theorem norm_sum_blockOffsets_smul_sum_range_sum_range_le {L : ℕ} (hL : 0 < L)
    (F : (ι → ℤ) → ℕ → ℕ → E) {B : ℝ}
    (hF : ∀ n ∈ blockOffsets (ι := ι) L, ∀ s ∈ range L, ∀ t ∈ range L, ‖F n s t‖ ≤ B) :
    ‖∑ n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ s ∈ range L, ∑ t ∈ range L, F n s t‖ ≤ L ^ 2 * B := by
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have hrow (n : ι → ℤ) (hn : n ∈ blockOffsets (ι := ι) L) :
      ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s ∈ range L, ∑ t ∈ range L, F n s t‖ ≤
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * (L * B)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    have hin (s : ℕ) (hs : s ∈ range L) : ‖∑ t ∈ range L, F n s t‖ ≤ L * B := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun t ht ↦ hF n hn s hs t ht).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    refine (sum_le_sum hin).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum hrow).trans (le_of_eq ?_))
  rw [sum_const, card_blockOffsets, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
    mul_inv_cancel₀ hLd.ne', one_mul]
  ring

/-! ### The corner masses of the kernel -/

/-- The offsets of a block of odd side `2 h + 1` from its centre: `-h ≤ n κ ≤ h`. -/
theorem blockOffsets_two_mul_add_one (h : ℕ) :
    (blockOffsets (2 * h + 1) : Finset (ι → ℤ)) =
      Fintype.piFinset fun _ ↦ Ico (-(h : ℤ)) (h + 1) := by
  ext n
  simp only [mem_blockOffsets, Fintype.mem_piFinset, mem_Ico]
  refine forall_congr' fun κ ↦ ?_
  push_cast
  omega

/-- **The one-dimensional corner count**: the pairs `(m, s)`, `-h ≤ m ≤ h`, `0 ≤ s ≤ 2 h`, with
`m + s ≥ h` are `(2 h + 1) (h + 1)`, the mass `h + 1` of the tent `w` of the kernel on the half-line
`m + s ≥ h` times `L = 2 h + 1`. -/
theorem sum_Ico_sum_range_ite_le_add (h : ℕ) :
    ∑ m ∈ Ico (-(h : ℤ)) (h + 1), ∑ s ∈ range (2 * h + 1),
      (if (h : ℤ) ≤ m + s then 1 else 0 : ℝ) = (2 * h + 1) * (h + 1) := by
  rw [sum_comm]
  have h1 : ∀ s ∈ range (2 * h + 1), ∑ m ∈ Ico (-(h : ℤ)) (h + 1),
      (if (h : ℤ) ≤ m + s then 1 else 0 : ℝ) = s + 1 := by
    intro s hs
    have hs' := mem_range.1 hs
    rw [sum_boole]
    have hf : {m ∈ Ico (-(h : ℤ)) (h + 1) | (h : ℤ) ≤ m + s} = Ico ((h : ℤ) - s) (h + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      omega
    rw [hf, Int.card_Ico]
    have : ((h : ℤ) + 1 - (h - s)).toNat = s + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [sum_congr rfl h1]
  clear h1
  induction h with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    push_cast
    ring

/-- **The corner mass of the kernel `Q₂`** (research note rs31 (2.4)): for odd `L = 2 h + 1` and
`μ ≠ ν`, the terms `(n, s, t)` of `∑_n L^{-d} ∑_{s, t < L}` with `n_μ + s ≥ h` and `n_ν + t ≥ h`
(the fine plaquettes `y + n + s e_μ + t e_ν` at or beyond the far corner `y + h (e_μ + e_ν)` of
the block of centre `y`) carry the mass `(h + 1)²` of the total mass `L²`. -/
theorem sum_blockOffsets_mul_sum_range_sum_range_corner (h : ℕ) {μ ν : ι} (hμν : μ ≠ ν) :
    ∑ n ∈ blockOffsets (ι := ι) (2 * h + 1), (((2 * h + 1 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
        (if (h : ℤ) ≤ n μ + s ∧ (h : ℤ) ≤ n ν + t then 1 else 0 : ℝ) = (h + 1) ^ 2 := by
  set c : ℤ → ℝ := fun m ↦ ∑ s ∈ range (2 * h + 1), (if (h : ℤ) ≤ m + s then 1 else 0 : ℝ)
    with hc
  have hinner (n : ι → ℤ) : ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
      (if (h : ℤ) ≤ n μ + s ∧ (h : ℤ) ≤ n ν + t then 1 else 0 : ℝ) = c (n μ) * c (n ν) := by
    rw [eq_comm]
    simp only [hc, sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
  simp only [hinner, ← mul_sum]
  set f : ι → ℤ → ℝ := fun κ m ↦ (if κ = μ then c m else 1) * (if κ = ν then c m else 1)
    with hf
  have hprod (n : ι → ℤ) : ∏ κ, f κ (n κ) = c (n μ) * c (n ν) := by
    simp only [hf, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have hcol (κ : ι) : ∑ m ∈ Ico (-(h : ℤ)) (h + 1), f κ m =
      (2 * h + 1) * ((if κ = μ then (h : ℝ) + 1 else 1) * (if κ = ν then (h : ℝ) + 1 else 1)) := by
    by_cases hκμ : κ = μ
    · subst hκμ
      simp only [hf, hc, ite_true, hμν, ite_false, mul_one]
      exact sum_Ico_sum_range_ite_le_add h
    by_cases hκν : κ = ν
    · subst hκν
      simp only [hf, hc, ite_true, hκμ, ite_false, one_mul]
      exact sum_Ico_sum_range_ite_le_add h
    simp only [hf, hκμ, hκν, ite_false, mul_one, sum_const, Int.card_Ico, nsmul_eq_mul]
    have : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [blockOffsets_two_mul_add_one, ← sum_congr rfl fun n _ ↦ hprod n, ← prod_univ_sum]
  simp only [hcol, prod_mul_distrib, prod_const, card_univ, prod_ite_eq', mem_univ, ite_true]
  have hL : (0 : ℝ) < 2 * h + 1 := by positivity
  push_cast
  field_simp

/-- **The corner certificate** (research note rs31 (2.4), (2.10), (2.13)): for odd
`L = 2 h + 1` and `μ ≠ ν`, a function `F` with `F ≥ -b` on the terms `n_μ + s ≥ h`,
`n_ν + t ≥ h` of the kernel `Q₂` and `F ≥ a` on the others has kernel average at least
`(L² - (h + 1)²) a - (h + 1)² b`. -/
theorem le_sum_blockOffsets_mul_sum_range_sum_range_corner (h : ℕ) {μ ν : ι} (hμν : μ ≠ ν)
    (F : (ι → ℤ) → ℕ → ℕ → ℝ) {a b : ℝ}
    (hin : ∀ n ∈ blockOffsets (ι := ι) (2 * h + 1), ∀ s ∈ range (2 * h + 1),
      ∀ t ∈ range (2 * h + 1), (h : ℤ) ≤ n μ + s → (h : ℤ) ≤ n ν + t → -b ≤ F n s t)
    (hout : ∀ n ∈ blockOffsets (ι := ι) (2 * h + 1), ∀ s ∈ range (2 * h + 1),
      ∀ t ∈ range (2 * h + 1), ¬((h : ℤ) ≤ n μ + s ∧ (h : ℤ) ≤ n ν + t) → a ≤ F n s t) :
    (((2 * h + 1 : ℕ) : ℝ) ^ 2 - (h + 1) ^ 2) * a - (h + 1) ^ 2 * b ≤
      ∑ n ∈ blockOffsets (ι := ι) (2 * h + 1), (((2 * h + 1 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1), F n s t := by
  set L : ℕ := 2 * h + 1 with hLdef
  set c : ℝ := ((L : ℝ) ^ Fintype.card ι)⁻¹ with hcdef
  have hL : (0 : ℝ) < L := by rw [hLdef]; positivity
  have hc0 : 0 ≤ c := by positivity
  have hc1 : ∑ _n ∈ blockOffsets (ι := ι) L, c = 1 := by
    rw [sum_const, card_blockOffsets, nsmul_eq_mul, hcdef, Nat.cast_pow]
    exact mul_inv_cancel₀ (by positivity)
  have hmass := sum_blockOffsets_mul_sum_range_sum_range_corner (ι := ι) h hμν
  rw [← hLdef, ← hcdef] at hmass
  set X : (ι → ℤ) → ℕ → ℕ → ℝ :=
    fun n s t ↦ if (h : ℤ) ≤ n μ + s ∧ (h : ℤ) ≤ n ν + t then 1 else 0 with hX
  have hG : ∀ n ∈ blockOffsets (ι := ι) L, ∀ s ∈ range L, ∀ t ∈ range L,
      a - (a + b) * X n s t ≤ F n s t := by
    intro n hn s hs t ht
    by_cases hP : (h : ℤ) ≤ n μ + s ∧ (h : ℤ) ≤ n ν + t
    · have := hin n hn s hs t ht hP.1 hP.2
      simp only [hX, hP, and_self, ite_true]
      linarith
    · simp only [hX, hP, ite_false, mul_zero, sub_zero]
      exact hout n hn s hs t ht hP
  have hsum : ∑ n ∈ blockOffsets (ι := ι) L, c * ∑ s ∈ range L, ∑ t ∈ range L,
      (a - (a + b) * X n s t) = ((L : ℝ) ^ 2 - (h + 1) ^ 2) * a - (h + 1) ^ 2 * b := by
    have e (n : ι → ℤ) : c * ∑ s ∈ range L, ∑ t ∈ range L, (a - (a + b) * X n s t) =
        (L : ℝ) ^ 2 * a * c - (a + b) * (c * ∑ s ∈ range L, ∑ t ∈ range L, X n s t) := by
      simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    have h1 : ∑ _n ∈ blockOffsets (ι := ι) L, (L : ℝ) ^ 2 * a * c = (L : ℝ) ^ 2 * a := by
      rw [← mul_sum, hc1, mul_one]
    have h2 : ∑ n ∈ blockOffsets (ι := ι) L,
        (a + b) * (c * ∑ s ∈ range L, ∑ t ∈ range L, X n s t) = (a + b) * (h + 1) ^ 2 := by
      rw [← mul_sum, hmass]
    rw [sum_congr rfl fun n _ ↦ e n, sum_sub_distrib, h1, h2]
    ring
  rw [← hsum]
  exact sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun s hs ↦ sum_le_sum fun t ht ↦ hG n hn s hs t ht) hc0

/-- **The `L = 3` corner certificate** (research note rs31 (2.5), (2.13)): the kernel `Q₂` of the
blocks of side `3` has corner mass `4` and outer mass `5`, so a function `≥ -b` on the corner
terms and `≥ a` on the others has kernel average at least `5 a - 4 b`. -/
theorem five_mul_sub_four_mul_le_sum_blockOffsets_corner {μ ν : ι} (hμν : μ ≠ ν)
    (F : (ι → ℤ) → ℕ → ℕ → ℝ) {a b : ℝ}
    (hin : ∀ n ∈ blockOffsets (ι := ι) 3, ∀ s ∈ range 3, ∀ t ∈ range 3,
      1 ≤ n μ + s → 1 ≤ n ν + t → -b ≤ F n s t)
    (hout : ∀ n ∈ blockOffsets (ι := ι) 3, ∀ s ∈ range 3, ∀ t ∈ range 3,
      ¬(1 ≤ n μ + s ∧ 1 ≤ n ν + t) → a ≤ F n s t) :
    5 * a - 4 * b ≤
      ∑ n ∈ blockOffsets (ι := ι) 3, ((3 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ s ∈ range 3, ∑ t ∈ range 3, F n s t := by
  have key := le_sum_blockOffsets_mul_sum_range_sum_range_corner (ι := ι) 1 hμν F
    (a := a) (b := b) (by exact_mod_cast hin) (by exact_mod_cast hout)
  norm_num at key
  linarith

end Mass

/-! ### The coarse plaquette of the average -/

section Step

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The coarse plaquette of the actual average to first order** (T. Bałaban, CMP 98 (1985), 17,
(47)–(50), at the level of the group): if `V = exp (i Z)` with `‖Z‖ ≤ s` on the links within
`(2 d + 3) L` of the centre `y` of the block `z` and `42 t ≤ 1`, `t = (2 d L + 2 L) s`, the coarse
plaquette `(z; μ ν)` of the double-contour average `M V` is
`1 + ∑_n L^{-d} ∑_{s', t' < L} (V(∂p) - 1)`, `p = (y + n + s' e_μ + t' e_ν; μ ν)`, up to `430 t²`:
the four coarse links are `1 + i Q₁ Z` to second order (`norm_torusBlockAverageMap_sub_one_sub_le`),
`d Q₁ = Q₂ d` (`curlC_linearAverageC`), and the fine plaquettes are `1 + i curl Z`
(`norm_plaquetteHolonomy_sub_one_sub_curlC_le`). -/
theorem norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_sub_sum_le
    (V : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν) {s : ℝ}
    (hZ : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site (torusBlockCenter L N z) ≤ (2 * Fintype.card ι + 3) * L →
        (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s)
    (hs : 42 * ((2 * Fintype.card ι * L + 2 * L) * s) ≤ 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N V) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1 -
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s' ∈ range L, ∑ t' ∈ range L,
        (((plaquetteHolonomy (Pi.single · 1) V
          ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 +
            t' • Pi.single ν 1, μ, ν, hμν⟩ : unitary A) : A) - 1)‖ ≤
      430 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2 := by
  set y := torusBlockCenter L N z with hy
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd2 : (2 : ℝ) ≤ Fintype.card ι := by
    have h := Finset.card_le_univ ({μ, ν} : Finset ι)
    rw [Finset.card_pair hμν.ne] at h
    exact_mod_cast h
  have hs0 : 0 ≤ s := by
    obtain ⟨-, h⟩ := hZ ⟨y, μ⟩ (by rw [torusDist_self]; positivity)
    exact (norm_nonneg _).trans h
  set t : ℝ := (2 * Fintype.card ι * L + 2 * L) * s with ht
  have ht0 : 0 ≤ t := by positivity
  have hLs : 6 * (L * s) ≤ t := by
    have h6 : (6 : ℝ) * L ≤ 2 * Fintype.card ι * L + 2 * L := by nlinarith
    have := mul_le_mul_of_nonneg_right h6 hs0
    rw [ht]
    linarith
  have hπt : Real.pi * t ≤ 1 := by nlinarith [Real.pi_le_four]
  -- the coarse links to first order
  have hlink : ∀ c : LatticeLink (ι → ZMod N) ι, torusDist (torusBlockCenter L N c.site) y ≤ L →
      ‖((torusBlockAverageMap L N V c : unitary A) : A) - 1 - I • linearAverageC L N Z c‖ ≤
        42 * t ^ 2 ∧ ‖I • linearAverageC L N Z c‖ ≤ 2 * t := by
    intro c hc
    have hnear : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
        torusDist l.site y ≤ (2 * Fintype.card ι + 3) * L := fun l hl ↦ by
      linarith [torusDist_triangle l.site (torusBlockCenter L N c.site) y]
    refine ⟨norm_torusBlockAverageMap_sub_one_sub_le V Z c (s := s)
      (fun l hl ↦ hZ l (hnear l hl)) hπt, ?_⟩
    rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_linearAverageC_le Z c hs0 (fun l hl ↦ (hZ l (hnear l hl)).2)
  have hc₁ : torusDist (torusBlockCenter L N z) y ≤ L := by
    rw [← hy, torusDist_self]; positivity
  have hc₂ (κ : ι) : torusDist (torusBlockCenter L N (z + Pi.single κ 1)) y ≤ L := by
    rw [torusBlockCenter_add_single]
    exact Abelian.torusDist_add_nsmul_single_le y L κ
  obtain ⟨h₁, a₁⟩ := hlink ⟨z, μ⟩ hc₁
  obtain ⟨h₂, a₂⟩ := hlink ⟨z + Pi.single μ 1, ν⟩ (hc₂ μ)
  obtain ⟨h₃, a₃⟩ := hlink ⟨z + Pi.single ν 1, μ⟩ (hc₂ ν)
  obtain ⟨h₄, a₄⟩ := hlink ⟨z, ν⟩ hc₁
  have hsq := norm_mul_mul_inv_mul_inv_sub_le_of_le _ _ _ _ _ _ _ _ ht0 hs h₁ h₂ h₃ h₄
    a₁ a₂ a₃ a₄
  have hcurl : I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩ =
      I • curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩ := by
    rw [curlC_eq_sub]
    simp only [smul_sub, smul_add]
  have hcoarse : ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N V)
      ⟨z, μ, ν, hμν⟩ : unitary A) : A) - 1 -
      I • curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩‖ ≤ 429 * t ^ 2 := by
    rw [← hcurl]
    exact hsq
  -- the fine plaquettes to first order
  have hfine : ∀ n ∈ blockOffsets (ι := ι) L, ∀ s' ∈ range L, ∀ t' ∈ range L,
      ‖I • curlC (Pi.single · 1) Z ⟨y + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 +
          t' • Pi.single ν 1, μ, ν, hμν⟩ -
        (((plaquetteHolonomy (Pi.single · 1) V ⟨y + ∑ κ, n κ • Pi.single κ 1 +
          s' • Pi.single μ 1 + t' • Pi.single ν 1, μ, ν, hμν⟩ : unitary A) : A) - 1)‖ ≤
        12 * s ^ 2 := by
    intro n hn s' hs' t' ht'
    have hsite := torusDist_blockOffset_add_le y hn s' t' μ ν
    have hs'L : (s' : ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hs')
    have ht'L : (t' : ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 ht')
    have h := norm_plaquetteHolonomy_sub_one_sub_curlC_le (Pi.single · 1) V Z
      ⟨y + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 + t' • Pi.single ν 1, μ, ν, hμν⟩
      (s := s) (fun l hl ↦ hZ l (by
        have h4 := torusDist_le_of_mem_pathLinks hl
        have hl4 : ((plaquetteWord (⟨y + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 +
          t' • Pi.single ν 1, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (L * N)) ι)).length :
            ℝ) = 4 := by simp [plaquetteWord]
        rw [hl4] at h4
        have hdL : (2 : ℝ) ≤ (Fintype.card ι + 1) * L := by nlinarith
        linarith [torusDist_triangle l.site (y + ∑ κ, n κ • Pi.single κ 1 +
          s' • Pi.single μ 1 + t' • Pi.single ν 1) y])) (by nlinarith)
    rw [norm_sub_rev]
    exact h.trans (le_of_eq (by ring))
  have hdiff : ‖I • curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩ -
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s' ∈ range L, ∑ t' ∈ range L,
        (((plaquetteHolonomy (Pi.single · 1) V
          ⟨y + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 +
            t' • Pi.single ν 1, μ, ν, hμν⟩ : unitary A) : A) - 1)‖ ≤ L ^ 2 * (12 * s ^ 2) := by
    have heq : I • curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩ =
        ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s' ∈ range L, ∑ t' ∈ range L,
          I • curlC (Pi.single · 1) Z ⟨y + ∑ κ, n κ • Pi.single κ 1 + s' • Pi.single μ 1 +
            t' • Pi.single ν 1, μ, ν, hμν⟩ := by
      rw [curlC_linearAverageC Z z hμν, smul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [smul_comm, smul_sum]
      simp only [smul_sum]
      rfl
    rw [heq, ← sum_sub_distrib]
    simp only [← smul_sub, ← sum_sub_distrib]
    exact norm_sum_blockOffsets_smul_sum_range_sum_range_le (NeZero.pos L) _ hfine
  have hLs2 : (L : ℝ) ^ 2 * (12 * s ^ 2) ≤ t ^ 2 := by
    have h1 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 6 * (L * s)) hLs
    nlinarith
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (I • curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩) _).trans ?_
  linarith [hcoarse, hdiff]

/-- **CMP 98 Proposition 1 to first order** (T. Bałaban, CMP 98 (1985), 17, (46)–(51)): if the
plaquettes of `U` within `(2 d + 3) L + 1` of the centre `y` of the block `z` are within `δ` of
`1`, `42 κ L² δ ≤ 1` and the torus has side `L N ≥ 2 ((2 d + 3) L + 1)`, the coarse plaquette
`(z; μ ν)` of the average `M U` is `1 + ∑_n L^{-d} ∑_{s, t < L} (V(∂p) - 1)`,
`p = (y + n + s e_μ + t e_ν; μ ν)`, `V = baseAxial U y` the axial gauge from `y`, up to
`430 κ² (L² δ)²`, `κ = π (d + 1) (2 d + 3)`. The plaquettes of `V` are those of `U` conjugated
by the frames `baseFrame U y` (`plaquetteHolonomy_gaugeTransform`); the coarse plaquette is that
of `M V` (the frame at `y` is `1`). Refines
`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`, whose leading term `L² δ`
bounds the sum. -/
theorem norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_sub_sum_baseAxial_le
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν)
    {δ : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N z) ≤ (2 * Fintype.card ι + 3) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ) ≤ 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1 -
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s ∈ range L, ∑ t ∈ range L,
        (((plaquetteHolonomy (Pi.single · 1) (baseAxial U (torusBlockCenter L N z))
          ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
            t • Pi.single ν 1, μ, ν, hμν⟩ : unitary A) : A) - 1)‖ ≤
      430 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * δ) ^ 2 := by
  set y := torusBlockCenter L N z with hy
  have hπ2 : 2 ≤ Real.pi := Real.two_le_pi
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg _).trans (hp ⟨y, μ, ν, hμν⟩ (by rw [torusDist_self]; positivity))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.pi / 2 * ((2 * Fintype.card ι + 3) * L * δ) := ⟨_, rfl⟩
  have hR0 : 0 ≤ (2 * Fintype.card ι + 3) * L * δ := by positivity
  set V := baseAxial U y with hVdef
  have hV : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site y ≤ (2 * Fintype.card ι + 3) * L →
      ‖((V l : unitary A) : A) - 1‖ ≤ (2 * Fintype.card ι + 3) * L * δ := fun l hl ↦ by
    have h := norm_baseAxial_sub_one_le_of_le (U := U) hδ0 y
      (R := (2 * Fintype.card ι + 3) * L) hN
      (fun p hp' ↦ hp p (by push_cast at hp'; exact hp')) l (by push_cast; exact hl)
    push_cast at h
    exact h
  set Z : LatticeLink (ι → ZMod (L * N)) ι → A :=
    fun l ↦ (Unitary.argSelfAdjoint (V l) : A) with hZdef
  have hZ : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site y ≤ (2 * Fintype.card ι + 3) * L →
      (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s := by
    intro l hl
    have h1 := hV l hl
    have h2 : ‖((V l : unitary A) : A) - 1‖ < 2 := by
      have hδ' : (2 * Fintype.card ι + 3) * L * δ ≤ 1 / 2 := by
        have h42 : 42 * (Real.pi * (Fintype.card ι + 1)) *
            ((2 * Fintype.card ι + 3) * L * δ) ≤ 1 := by
          have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
          have : (2 * Fintype.card ι + 3) * L * δ ≤ (2 * Fintype.card ι + 3) * (L ^ 2 * δ) := by
            have := mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 two_ne_zero)
              (by positivity : (0 : ℝ) ≤ (2 * Fintype.card ι + 3) * δ)
            nlinarith
          nlinarith
        have : (1 : ℝ) ≤ 42 * (Real.pi * (Fintype.card ι + 1)) := by nlinarith
        nlinarith
      linarith
    refine ⟨?_, ?_⟩
    · have h := congrArg Subtype.val (expUnitary_argSelfAdjoint h2)
      rw [selfAdjoint.expUnitary_coe] at h
      exact h.symm
    · have h3 := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (V l)
      change ‖Unitary.argSelfAdjoint (V l)‖ ≤ s
      rw [hs]
      exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hts : (2 * (Fintype.card ι : ℝ) * L + 2 * L) * s =
      Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) * (L ^ 2 * δ) := by
    rw [hs]; ring
  have hstep := norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_sub_sum_le V Z z hμν hZ
    (by rw [hts]; linarith)
  rw [hts] at hstep
  -- the coarse plaquette is unchanged by the axial gauge
  have hframe : baseFrame U y y = 1 := by
    rw [baseFrame, Abelian.torusOffset_self, axialWord_zero, pathHolonomy_nil]
  have hgauge : plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N V) ⟨z, μ, ν, hμν⟩ =
      plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) ⟨z, μ, ν, hμν⟩ := by
    rw [hVdef, baseAxial, torusBlockAverageMap_gaugeTransform, plaquetteHolonomy_gaugeTransform]
    change baseFrame U y y * _ * (baseFrame U y y)⁻¹ = _
    rw [hframe, one_mul, inv_one, mul_one]
  rw [hgauge] at hstep
  refine hstep.trans (le_of_eq ?_)
  ring

end Step

/-! ### The coarse plaquette of a field with a positive side -/

section Certificate

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {N : ℕ} [NeZero N]

/-- **The coarse plaquette of a field with a positive side** (research note rs31 §2.2, the corner
certificate (2.13) on CMP 98 Proposition 1 to first order): for blocks of side `3`, a real-linear
`φ` of norm `≤ 1` and a field `U` whose plaquettes within `(2 d + 3) 3 + 1` of the centre `y` of
the block `z` are within `δ` of `1`, if `φ (V(∂p) - 1) ≥ a`, `V = baseAxial U y`, on the side
cells `p = (y + n + s e_μ + t e_ν; μ ν)` of the kernel (`n_μ + s ≤ 0` or `n_ν + t ≤ 0`), then
`φ (M U(∂(z; μ ν)) - 1) ≥ 5 a - 4 δ - 430 κ² (9 δ)²`, `κ = π (d + 1) (2 d + 3)`: the corner cells
cost at most `δ` each (gauge invariance of `‖V(∂p) - 1‖`), with mass `4` against the side mass
`5` (`five_mul_sub_four_mul_le_sum_blockOffsets_corner`). -/
theorem le_map_plaquetteHolonomy_torusBlockAverageMap_sub_one
    (U : LatticeLink (ι → ZMod (3 * N)) ι → unitary A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν)
    {δ a : ℝ} (φ : A →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (3 * N)) ι,
      torusDist p.site (torusBlockCenter 3 N z) ≤ (2 * Fintype.card ι + 3) * 3 + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hN : 2 * ((2 * Fintype.card ι + 3) * 3 + 1) ≤ 3 * N)
    (hδ : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (3 ^ 2 * δ) ≤ 1)
    (hside : ∀ n ∈ blockOffsets (ι := ι) 3, ∀ s ∈ range 3, ∀ t ∈ range 3,
      ¬(1 ≤ n μ + s ∧ 1 ≤ n ν + t) →
      a ≤ φ (((plaquetteHolonomy (Pi.single · 1) (baseAxial U (torusBlockCenter 3 N z))
        ⟨torusBlockCenter 3 N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
          t • Pi.single ν 1, μ, ν, hμν⟩ : unitary A) : A) - 1)) :
    5 * a - 4 * δ - 430 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        (3 ^ 2 * δ) ^ 2 ≤
      φ (((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap 3 N U) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1) := by
  set y := torusBlockCenter 3 N z with hy
  have hC := norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_sub_sum_baseAxial_le (L := 3) U z
    hμν (fun p hp' ↦ hp p (by exact_mod_cast hp')) hN (by exact_mod_cast hδ)
  simp only [Nat.cast_ofNat] at hC
  have hφx (X : A) : |φ X| ≤ ‖X‖ := by
    have h := φ.le_opNorm X
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  have hconj (p : LatticePlaquette (ι → ZMod (3 * N)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (baseAxial U y) p : unitary A) : A) - 1‖ =
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ := by
    have h := CStarRing.norm_coe_unitary_mul_mul_sub (baseFrame U y p.site)
      (baseFrame U y p.site)⁻¹ (plaquetteHolonomy (Pi.single · 1) U p) 1
    rw [mul_one, mul_inv_cancel, OneMemClass.coe_one] at h
    rw [baseAxial, plaquetteHolonomy_gaugeTransform, h]
  have hcert := five_mul_sub_four_mul_le_sum_blockOffsets_corner hμν.ne
    (fun n s t ↦ φ (((plaquetteHolonomy (Pi.single · 1) (baseAxial U y)
      ⟨y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν, hμν⟩ :
        unitary A) : A) - 1)) (a := a) (b := δ) (fun n hn s hs t ht _ _ ↦ ?_) hside
  · set S := ∑ n ∈ blockOffsets (ι := ι) 3, ((3 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s ∈ range 3,
      ∑ t ∈ range 3, (((plaquetteHolonomy (Pi.single · 1) (baseAxial U y)
        ⟨y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν, hμν⟩ :
          unitary A) : A) - 1) with hS
    have hφS : φ S = ∑ n ∈ blockOffsets (ι := ι) 3, ((3 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ s ∈ range 3, ∑ t ∈ range 3, φ (((plaquetteHolonomy (Pi.single · 1) (baseAxial U y)
          ⟨y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν, hμν⟩ :
            unitary A) : A) - 1) := by
      simp only [hS, map_sum, map_smul, smul_eq_mul]
    have hR := (hφx _).trans hC
    rw [← hφS] at hcert
    have e : φ (((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap 3 N U) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1) = φ (((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap 3 N U)
          ⟨z, μ, ν, hμν⟩ : unitary A) : A) - 1 - S) + φ S := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    linarith [(abs_le.1 hR).1]
  · have hs3 : (s : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hs)
    have ht3 : (t : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 ht)
    have hd := torusDist_blockOffset_add_le (L := 3) y hn s t μ ν
    have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hU := hp ⟨y + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν,
      hμν⟩ (by push_cast at hd; dsimp only; linarith)
    rw [← hconj] at hU
    linarith [(abs_le.1 ((hφx _).trans hU)).1]

end Certificate

/-! ### A planar curvature of total sum zero is exact on the torus -/

section Planar

/-- **The first difference of a partial sum on `ℤ/P`**: for `F` of total sum `0`, the partial
sums `A x = ∑_{r.val < x.val} F r` have `A (x + 1) - A x = F x` (at `x.val = P - 1` the sum wraps
to `A 0 = 0`, and `A x = ∑ F - F x`). -/
theorem sum_filter_val_lt_add_one_sub {P : ℕ} [NeZero P] (F : ZMod P → ℝ) (hF : ∑ r, F r = 0)
    (x : ZMod P) :
    ∑ r ∈ univ.filter (fun r : ZMod P ↦ r.val < (x + 1).val), F r -
      ∑ r ∈ univ.filter (fun r : ZMod P ↦ r.val < x.val), F r = F x := by
  have hx := ZMod.val_lt x
  have h1 : (x + 1).val = (x.val + 1) % P := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hx) with h | h
  · rw [h1, Nat.mod_eq_of_lt h]
    have hs : univ.filter (fun r : ZMod P ↦ r.val < x.val + 1) =
        insert x (univ.filter (fun r : ZMod P ↦ r.val < x.val)) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
        · exact Or.inr hr
        · exact Or.inl (ZMod.val_injective P hr)
      · rintro (rfl | hr) <;> omega
    rw [hs, sum_insert (by simp), add_sub_cancel_right]
  · rw [h1, show x.val + 1 = P from h, Nat.mod_self]
    have hs : univ.filter (fun r : ZMod P ↦ r.val < x.val) = univ.erase x := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro hr rfl
        exact lt_irrefl _ hr
      · intro hr
        have := ZMod.val_lt r
        have : r.val ≠ x.val := fun h' ↦ hr (ZMod.val_injective P h')
        omega
    rw [hs, sum_erase_eq_sub (mem_univ _), hF]
    simp

variable [LinearOrder ι] [DecidableEq ι]

/-- **A planar curvature of total sum zero is exact on the torus** (research note rs31 (2.7)): on
`(ℤ/P)^ι`, for directions `μ < ν` and `g : ℤ/P × ℤ/P → ℝ` of total sum `0`, there is a real link
field `a(x, κ) = b_κ(x_μ, x_ν)` depending on the `μ`, `ν` coordinates only, `0` in the other
directions, whose curl is `g(x_μ, x_ν)` on the plaquettes `(x; μ ν)` and `0` on all the others:
`b_ν(x, y) = ∑_{r < x} (g(r, y) - s(y)/P)`, `b_μ(x, y) = -P⁻¹ ∑_{v < y} s(v)`, `s(y) = ∑_r g(r, y)`
(the sums over the representatives in `[0, P)`); `|b_κ| ≤ 2 ∑ |g|`. -/
theorem exists_curl_eq_planar {P : ℕ} [NeZero P] {μ ν : ι} (hμν : μ < ν)
    (g : ZMod P → ZMod P → ℝ) (hg : ∑ x, ∑ y, g x y = 0) :
    ∃ b : ι → ZMod P → ZMod P → ℝ, (∀ κ, κ ≠ μ → κ ≠ ν → b κ = 0) ∧
      (∀ κ x y, |b κ x y| ≤ 2 * ∑ x, ∑ y, |g x y|) ∧
      ∀ p : LatticePlaquette (ι → ZMod P) ι,
        curl (Pi.single · 1) (fun l ↦ b l.dir (l.site μ) (l.site ν)) p =
          if p.dir1 = μ ∧ p.dir2 = ν then g (p.site μ) (p.site ν) else 0 := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  have hs0 : ∑ y, ∑ x, g x y = 0 := by rw [sum_comm]; exact hg
  have hF (y : ZMod P) : ∑ r, (g r y - (∑ x, g x y) / P) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ hP,
      sub_self]
  have hνμ : ν ≠ μ := hμν.ne'
  refine ⟨fun κ xμ xν ↦ if κ = ν then
      ∑ r ∈ univ.filter (fun r : ZMod P ↦ r.val < xμ.val), (g r xν - (∑ x, g x xν) / P)
    else if κ = μ then
      -(∑ v ∈ univ.filter (fun v : ZMod P ↦ v.val < xν.val), ∑ x, g x v) / P
    else 0, fun κ h1 h2 ↦ ?_, fun κ xμ xν ↦ ?_, fun p ↦ ?_⟩
  · funext xμ xν
    simp [h1, h2]
  · have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (NeZero.pos P)
    have h0 : 0 ≤ ∑ x, ∑ y, |g x y| := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrow (y : ZMod P) : ∑ r, |g r y| ≤ ∑ x, ∑ y, |g x y| := by
      rw [sum_comm]
      exact single_le_sum (fun y _ ↦ sum_nonneg fun x _ ↦ abs_nonneg (g x y)) (mem_univ y)
    have hs (y : ZMod P) : |∑ x, g x y| ≤ ∑ r, |g r y| := abs_sum_le_sum_abs _ _
    dsimp only
    split_ifs with h1 h2
    · calc _ ≤ ∑ r ∈ univ.filter (fun r : ZMod P ↦ r.val < xμ.val),
            |g r xν - (∑ x, g x xν) / P| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ r, |g r xν - (∑ x, g x xν) / P| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
        _ ≤ ∑ r, (|g r xν| + |∑ x, g x xν| / P) := sum_le_sum fun r _ ↦
          (abs_sub _ _).trans_eq (by rw [abs_div, Nat.abs_cast])
        _ = ∑ r, |g r xν| + |∑ x, g x xν| := by
          rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            mul_div_cancel₀ _ hP]
        _ ≤ 2 * ∑ x, ∑ y, |g x y| := by linarith [hrow xν, hs xν]
    · rw [abs_div, abs_neg, Nat.abs_cast]
      calc _ ≤ |∑ v ∈ univ.filter (fun v : ZMod P ↦ v.val < xν.val), ∑ x, g x v| :=
            div_le_self (abs_nonneg _) hP1
        _ ≤ ∑ v ∈ univ.filter (fun v : ZMod P ↦ v.val < xν.val), |∑ x, g x v| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ v, ∑ x, |g x v| := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ ↦ abs_nonneg _).trans (sum_le_sum fun v _ ↦ hs v)
        _ = ∑ x, ∑ y, |g x y| := sum_comm
        _ ≤ 2 * ∑ x, ∑ y, |g x y| := by linarith
    · simpa using h0
  obtain ⟨x, α, β, hαβ⟩ := p
  simp only [curl_apply, Pi.add_apply, Pi.single_apply]
  by_cases hα : α = μ <;> by_cases hβ : β = ν
  · cases hα
    cases hβ
    have e1 := sum_filter_val_lt_add_one_sub _ (hF (x ν)) (x μ)
    have e2 := sum_filter_val_lt_add_one_sub (fun v ↦ ∑ x, g x v) hs0 (x ν)
    simp only [ite_true, hνμ, hμν.ne, ite_false, add_zero, and_self]
    linear_combination e1 + e2 / (P : ℝ)
  · cases hα
    have hβμ : β ≠ μ := hαβ.ne'
    simp [hμν.ne, hβ, hβμ, Ne.symm hβ]
  · cases hβ
    have hαν : α ≠ ν := hαβ.ne
    simp [hα, hαν, Ne.symm hα, Ne.symm hαν]
  · by_cases hαν : α = ν
    · cases hαν
      have hβμ : β ≠ μ := (hμν.trans hαβ).ne'
      simp [hνμ, hβ, hβμ, Ne.symm hβ, Ne.symm hβμ]
    · by_cases hβμ : β = μ
      · cases hβμ
        have hαν' : α ≠ ν := (hαβ.trans hμν).ne
        simp [hμν.ne, hα, hαν, Ne.symm hαν]
      · simp [hα, hβ, hαν, hβμ]

/-- **The reflection-odd planar data** (research note rs31 (2.6)–(2.7), the reflection
`y ↦ c - y` of the `ν` coordinate): for every `g₀ : ℤ/P × ℤ/P → ℝ` and `c`, the curvature
`g₀(x, y) - g₀(x, c - y)` has total sum `0`, so it is the curl of a real link field depending on
the `μ`, `ν` coordinates only, `0` in the other directions and bounded by `4 ∑ |g₀|`
(`exists_curl_eq_planar`); the curl is `0` on the plaquettes other than the `(x; μ ν)`. -/
theorem exists_curl_eq_planar_sub_reflect {P : ℕ} [NeZero P] {μ ν : ι} (hμν : μ < ν)
    (g₀ : ZMod P → ZMod P → ℝ) (c : ZMod P) :
    ∃ b : ι → ZMod P → ZMod P → ℝ, (∀ κ, κ ≠ μ → κ ≠ ν → b κ = 0) ∧
      (∀ κ x y, |b κ x y| ≤ 4 * ∑ x, ∑ y, |g₀ x y|) ∧
      ∀ p : LatticePlaquette (ι → ZMod P) ι,
        curl (Pi.single · 1) (fun l ↦ b l.dir (l.site μ) (l.site ν)) p =
          if p.dir1 = μ ∧ p.dir2 = ν then
            g₀ (p.site μ) (p.site ν) - g₀ (p.site μ) (c - p.site ν) else 0 := by
  have hr (x : ZMod P) : ∑ y, g₀ x (c - y) = ∑ y, g₀ x y :=
    Fintype.sum_equiv (Equiv.subLeft c) _ _ fun _ ↦ rfl
  have ha (x : ZMod P) : ∑ y, |g₀ x (c - y)| = ∑ y, |g₀ x y| :=
    Fintype.sum_equiv (Equiv.subLeft c) _ _ fun _ ↦ rfl
  obtain ⟨b, hb0, hbb, hb⟩ := exists_curl_eq_planar hμν (fun x y ↦ g₀ x y - g₀ x (c - y))
    (by simp only [sum_sub_distrib, hr, sub_self, sum_const_zero])
  refine ⟨b, hb0, fun κ x y ↦ (hbb κ x y).trans ?_, hb⟩
  have h2 : ∑ x, ∑ y, |g₀ x y - g₀ x (c - y)| ≤ 2 * ∑ x, ∑ y, |g₀ x y| := by
    calc _ ≤ ∑ x, ∑ y, (|g₀ x y| + |g₀ x (c - y)|) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ abs_sub _ _
      _ = 2 * ∑ x, ∑ y, |g₀ x y| := by
          rw [two_mul, ← sum_add_distrib]
          exact sum_congr rfl fun x _ ↦ by rw [sum_add_distrib, ha]
  linarith

end Planar

/-! ### The kernel averages of a reflection-odd function and the column-flat data -/

section Reflect

/-- **`L (a - b) = L a - L b` in `ℤ/LN`** for the representatives `0 ≤ a, b < N` of classes in
`ℤ/N`. -/
theorem natCast_mul_val_sub {L N : ℕ} [NeZero N] (a b : ZMod N) :
    ((L * (a - b).val : ℕ) : ZMod (L * N)) =
      ((L * a.val : ℕ) : ZMod (L * N)) - ((L * b.val : ℕ) : ZMod (L * N)) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ← mul_add]
  refine Nat.ModEq.mul_left' L ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)
  simp

variable [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N] {E : Type*}
  [AddCommGroup E] [Module ℝ E]

/-- **The kernel averages of a reflection-odd function sum to `0` over reflection-closed rows**
(the reflection step of research note rs31 §2.3, in the coordinate `ν`): if `f (σ x) = -f x`
for the reflection `σ` of the fine torus `(ℤ/LN)^ι` fixing the coordinates off `ν` and sending
`x_ν` to `c - x_ν`, `c = L k₀ + 2 L - 2`, the kernel averages
`∑_n L^{-d} ∑_{s, t < L} f(y + n + s e_μ + t e_ν)`, `y` the centre of the block `z` with
`z_ν = k`, sum to `0` over every set of rows `k` closed under `k ↦ k₀ - k`. The reflection is
`(k, n_ν, t) ↦ (k₀ - k, L - 1 - 2 ⌊L / 2⌋ - n_ν, L - 1 - t)` on the terms. -/
theorem sum_sum_blockOffsets_smul_sum_range_sum_range_eq_zero {μ ν : ι} (hμν : μ ≠ ν)
    (f : (ι → ZMod (L * N)) → E) (k₀ : ZMod N)
    (hf : ∀ x, f (Function.update x ν (((L * k₀.val + 2 * L - 2 : ℕ) : ZMod (L * N)) - x ν)) =
      -f x)
    (z : ι → ZMod N) (K : Finset (ZMod N)) (hK : ∀ k ∈ K, k₀ - k ∈ K) :
    ∑ k ∈ K, ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ s ∈ range L,
      ∑ t ∈ range L, f (torusBlockCenter L N (Function.update z ν k) +
        ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1) = 0 := by
  set F : ZMod N → E := fun k ↦ ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ s ∈ range L, ∑ t ∈ range L, f (torusBlockCenter L N (Function.update z ν k) +
      ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 + t • Pi.single ν 1) with hF
  set e₀ : ℤ := (L : ℤ) - 1 - 2 * (L / 2 : ℕ) with he₀
  have hL := Nat.pos_of_neZero L
  have hρ (n : ι → ℤ) (hn : n ∈ blockOffsets (ι := ι) L) :
      Function.update n ν (e₀ - n ν) ∈ blockOffsets (ι := ι) L := by
    rw [mem_blockOffsets] at hn ⊢
    intro κ
    rcases eq_or_ne κ ν with rfl | hκ
    · have := hn κ
      have h2 : 2 * ((L / 2 : ℕ) : ℤ) ≤ L := by exact_mod_cast Nat.mul_div_le L 2
      simp only [Function.update_self]
      constructor <;> omega
    · rw [Function.update_of_ne hκ]
      exact hn κ
  have hinv (n : ι → ℤ) : Function.update (Function.update n ν (e₀ - n ν)) ν
      (e₀ - Function.update n ν (e₀ - n ν) ν) = n := by
    simp
  have hpt (k : ZMod N) (n : ι → ℤ) (s t : ℕ) (ht : t < L) :
      torusBlockCenter L N (Function.update z ν (k₀ - k)) + ∑ κ, n κ • Pi.single κ 1 +
          s • Pi.single μ 1 + (L - 1 - t) • Pi.single ν 1 =
        Function.update (torusBlockCenter L N (Function.update z ν k) +
          ∑ κ, (Function.update n ν (e₀ - n ν)) κ • Pi.single κ 1 + s • Pi.single μ 1 +
            t • Pi.single ν 1) ν
          (((L * k₀.val + 2 * L - 2 : ℕ) : ZMod (L * N)) -
            (torusBlockCenter L N (Function.update z ν k) +
              ∑ κ, (Function.update n ν (e₀ - n ν)) κ • Pi.single κ 1 + s • Pi.single μ 1 +
                t • Pi.single ν 1 : ι → ZMod (L * N)) ν) := by
    funext σ
    rcases eq_or_ne σ ν with rfl | hσ
    · simp only [Function.update_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        torusBlockCenter, hμν.symm, add_zero]
      have hc : ((L * (k₀ - k).val + L / 2 : ℕ) : ZMod (L * N)) =
          ((L * k₀.val : ℕ) : ZMod (L * N)) - ((L * k.val : ℕ) : ZMod (L * N)) +
            ((L / 2 : ℕ) : ZMod (L * N)) := by
        rw [Nat.cast_add, natCast_mul_val_sub]
      have h1 : ((L * k₀.val + 2 * L - 2 : ℕ) : ZMod (L * N)) =
          ((L * k₀.val : ℕ) : ZMod (L * N)) + 2 * (L : ZMod (L * N)) - 2 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have h2 : ((L - 1 - t : ℕ) : ZMod (L * N)) = (L : ZMod (L * N)) - 1 - t := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [he₀, zsmul_eq_mul, nsmul_eq_mul, mul_one, hc, h1, h2]
      generalize L / 2 = h₂
      push_cast
      ring
    · simp only [Function.update_of_ne hσ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        torusBlockCenter, hσ]
  have hodd (k : ZMod N) : F (k₀ - k) = -F k := by
    simp only [hF, ← sum_neg_distrib, ← smul_neg]
    refine sum_nbij' (fun n ↦ Function.update n ν (e₀ - n ν))
      (fun n ↦ Function.update n ν (e₀ - n ν)) hρ hρ (fun n _ ↦ hinv n) (fun n _ ↦ hinv n)
      fun n _ ↦ ?_
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun t ht ↦ ?_
    have ht' : t < L := mem_range.1 ht
    rw [hpt k n s t ht', hf]
  have hsum : ∑ k ∈ K, F (k₀ - k) = ∑ k ∈ K, F k :=
    sum_nbij' (fun k ↦ k₀ - k) (fun k ↦ k₀ - k) hK hK (fun k _ ↦ sub_sub_cancel k₀ k)
      (fun k _ ↦ sub_sub_cancel k₀ k) fun _ _ ↦ rfl
  simp only [hodd, sum_neg_distrib, neg_eq_iff_add_eq_zero] at hsum
  have h2 : (2 : ℝ) • ∑ k ∈ K, F k = 0 := by rw [two_smul]; exact hsum
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Reflect

section ReflectAverage

variable [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L]
  [NeZero N]

/-- **The coarse curls of the linearised average of a reflection-odd curvature sum to `0` over
reflection-closed rows** (research note rs31 §2.3): if the fine curls `curl Z(x; μ ν)` are odd
under the reflection `x_ν ↦ c - x_ν`, `c = L k₀ + 2 L - 2`, the coarse curls of `Q₁ Z` on the
plaquettes `(z with z_ν = k; μ ν)` sum to `0` over every set of rows `k` closed under
`k ↦ k₀ - k` (`curlC_linearAverageC` and the reflection of the kernel). -/
theorem sum_curlC_linearAverageC_eq_zero (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    {μ ν : ι} (h : μ < ν) (k₀ : ZMod N)
    (hZ : ∀ x, curlC (Pi.single · 1) Z ⟨Function.update x ν
      (((L * k₀.val + 2 * L - 2 : ℕ) : ZMod (L * N)) - x ν), μ, ν, h⟩ =
        -curlC (Pi.single · 1) Z ⟨x, μ, ν, h⟩)
    (z : ι → ZMod N) (K : Finset (ZMod N)) (hK : ∀ k ∈ K, k₀ - k ∈ K) :
    ∑ k ∈ K, curlC (Pi.single · 1) (linearAverageC L N Z) ⟨Function.update z ν k, μ, ν, h⟩ =
      0 := by
  simp only [curlC_linearAverageC]
  exact sum_sum_blockOffsets_smul_sum_range_sum_range_eq_zero h.ne
    (fun x ↦ curlC (Pi.single · 1) Z ⟨x, μ, ν, h⟩) k₀ hZ z K hK

/-- **The coarse `μ ν` curls of `Q₁ Z` are planar when the fine ones are**: if `curl Z(x; μ ν)`
depends on `x_μ`, `x_ν` only, `curl Q₁ Z(z; μ ν)` depends on `z_μ`, `z_ν` only
(`curlC_linearAverageC`). -/
theorem curlC_linearAverageC_congr (Z : LatticeLink (ι → ZMod (L * N)) ι → A) {μ ν : ι}
    (h : μ < ν)
    (hZ : ∀ x x' : ι → ZMod (L * N), x μ = x' μ → x ν = x' ν →
      curlC (Pi.single · 1) Z ⟨x, μ, ν, h⟩ = curlC (Pi.single · 1) Z ⟨x', μ, ν, h⟩)
    {z z' : ι → ZMod N} (hμ : z μ = z' μ) (hν : z ν = z' ν) :
    curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, h⟩ =
      curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z', μ, ν, h⟩ := by
  rw [curlC_linearAverageC, curlC_linearAverageC]
  refine sum_congr rfl fun n _ ↦ congrArg _ (sum_congr rfl fun s _ ↦
    sum_congr rfl fun t _ ↦ hZ _ _ ?_ ?_) <;>
  simp [torusBlockCenter, hμ, hν]

end ReflectAverage

/-! ### Column-flat data -/

section Column

variable [LinearOrder ι] [DecidableEq ι] {N : ℕ} {M : Type*} [AddCommGroup M]

/-- **A curvature on `m` rows is removed by its partial column sums** (the coarse data of research
note rs31 §2.3, built without a boundary potential): adding to the `μ` links of a field `Z` on
`(ℤ/N)^ι` the partial column sums `∑_{i < min (r x) m} curl Z(x with x_ν = k + i; μ ν)`,
`r x = (x_ν - k).val` the row of the site `x` above `k`, gives a field whose `μ ν` plaquettes on
the rows `k, …, k + m - 1` are flat. It agrees with `Z` off the `μ` links and on the row `k`, and,
when the `m` curls of each column sum to `0`, on the rows `k + m, …`. -/
theorem curl_add_sum_range_min_eq_zero {μ ν : ι} (h : μ < ν)
    (Z : LatticeLink (ι → ZMod N) ι → M) (k : ZMod N) {m : ℕ} (hm : m < N)
    (x : ι → ZMod N) {j : ℕ} (hj : j < m) :
    curl (Pi.single · 1) (fun l ↦ if l.dir = μ then Z l +
        ∑ i ∈ range (min (l.site ν - k).val m),
          curl (Pi.single · 1) Z ⟨Function.update l.site ν (k + i), μ, ν, h⟩ else Z l)
      ⟨Function.update x ν (k + j), μ, ν, h⟩ = 0 := by
  have hνμ : ν ≠ μ := h.ne'
  have hs : Function.update x ν (k + j) + Pi.single ν 1 =
      Function.update x ν (k + (j + 1 : ℕ)) := by
    funext σ
    rcases eq_or_ne σ ν with rfl | hσ
    · simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
      push_cast
      ring
    · simp [Function.update_of_ne hσ, Pi.single_eq_of_ne hσ]
  have hr (i : ℕ) (hi : i < N) : (Function.update x ν (k + i) ν - k).val = i := by
    rw [Function.update_self, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  rw [curl_apply]
  simp only [hνμ, ↓reduceIte, hs, hr j (by omega), hr (j + 1) (by omega),
    min_eq_left hj.le, min_eq_left (show j + 1 ≤ m by omega), Function.update_idem,
    sum_range_succ]
  rw [curl_apply, hs]
  abel

/-- **The column-flat data keep the curls off the `μ ν` plane** when the `μ ν` curls of `Z` depend
on the `μ`, `ν` coordinates only: the partial column sums added to the `μ` links are then
invariant under the translations in the other directions, so every plaquette other than the
`(x; μ ν)` has the curl of `Z` (`curl_add_sum_range_min_eq_zero` for the `μ ν` ones). -/
theorem curl_add_sum_range_min_of_ne {μ ν : ι} (h : μ < ν)
    (Z : LatticeLink (ι → ZMod N) ι → M) (k : ZMod N) (m : ℕ)
    (hZ : ∀ x x' : ι → ZMod N, x μ = x' μ → x ν = x' ν →
      curl (Pi.single · 1) Z ⟨x, μ, ν, h⟩ = curl (Pi.single · 1) Z ⟨x', μ, ν, h⟩)
    (p : LatticePlaquette (ι → ZMod N) ι) (hp : p.dir1 ≠ μ ∨ p.dir2 ≠ ν) :
    curl (Pi.single · 1) (fun l ↦ if l.dir = μ then Z l +
        ∑ i ∈ range (min (l.site ν - k).val m),
          curl (Pi.single · 1) Z ⟨Function.update l.site ν (k + i), μ, ν, h⟩ else Z l) p =
      curl (Pi.single · 1) Z p := by
  have hw (x : ι → ZMod N) (κ : ι) (hκμ : κ ≠ μ) (hκν : κ ≠ ν) :
      ∑ i ∈ range (min ((x + Pi.single κ 1 : ι → ZMod N) ν - k).val m),
          curl (Pi.single · 1) Z ⟨Function.update (x + Pi.single κ 1) ν (k + i), μ, ν, h⟩ =
        ∑ i ∈ range (min (x ν - k).val m),
          curl (Pi.single · 1) Z ⟨Function.update x ν (k + i), μ, ν, h⟩ := by
    have hν : (x + Pi.single κ 1 : ι → ZMod N) ν = x ν := by
      simp [Pi.single_eq_of_ne' hκν]
    rw [hν]
    refine sum_congr rfl fun i _ ↦ hZ _ _ ?_ (by simp)
    simp [Function.update_of_ne h.ne, Pi.single_eq_of_ne' hκμ]
  obtain ⟨x, α, β, hαβ⟩ := p
  rw [curl_apply, curl_apply]
  dsimp only at hp ⊢
  by_cases hα : α = μ
  · subst hα
    have hβν : β ≠ ν := hp.resolve_left (not_not.2 rfl)
    have hβα : β ≠ α := hαβ.ne'
    simp only [hβα, ↓reduceIte, hw x β hβα hβν]
    abel
  · by_cases hβ : β = μ
    · subst hβ
      have hαν : α ≠ ν := (hαβ.trans h).ne
      simp only [hα, ↓reduceIte, hw x α hα hαν]
      abel
    · have hβ' : β ≠ μ := hβ
      simp only [hα, hβ', ↓reduceIte]

end Column

/-! ### The axial frames on one side of the block centre -/

section AxialSide

variable {G : Type*} [Group G]

/-- **A transport along the links of a subgroup lies in it**: if `U` takes values in `H` on the
links traversed by the path from `x` with word `w`, so does the transport. -/
theorem pathHolonomy_mem_of_forall_mem_pathLinks {X : Type*} [AddGroup X] (e : ι → X)
    (H : Subgroup G) {U : LatticeLink X ι → G} {x : X} {w : List (ι × Bool)}
    (hU : ∀ l ∈ pathLinks e x w, U l ∈ H) : pathHolonomy e U x w ∈ H := by
  induction w generalizing x with
  | nil => exact H.one_mem
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at hU
    rw [pathHolonomy_cons]
    refine H.mul_mem ?_ (ih hU.2)
    obtain ⟨μ, _ | _⟩ := s
    · simpa [stepTransport, stepLink] using H.inv_mem hU.1
    · simpa [stepTransport, stepLink] using hU.1

variable [Fintype ι] [LinearOrder ι] {M : ℕ}

/-- **The axial gauge keeps a plaquette whose frame commutes with it**: `V(∂p) = U(∂p)` for
`V = baseAxial U y` when the frame `baseFrame U y` at the site of `p` commutes with `U(∂p)`
(`plaquetteHolonomy_gaugeTransform`). -/
theorem plaquetteHolonomy_baseAxial_of_commute (U : LatticeLink (ι → ZMod M) ι → G)
    (y : ι → ZMod M) (p : LatticePlaquette (ι → ZMod M) ι)
    (h : Commute (baseFrame U y p.site) (plaquetteHolonomy (Pi.single · 1) U p)) :
    plaquetteHolonomy (Pi.single · 1) (baseAxial U y) p =
      plaquetteHolonomy (Pi.single · 1) U p := by
  rw [baseAxial, plaquetteHolonomy_gaugeTransform, h.eq, mul_inv_cancel_right]

/-- **The axial gauge keeps a plaquette whose box commutes with it** (the side cells of research
note rs31 §2.2): if `U` commutes with `U(∂p)` on every link `⟨y + q, κ⟩` with `q` in the box
between `0` and the offset `n` of the site of `p` from `y` and `q κ + 1 ≤ max 0 (n κ)` (the links
of the axial word, `exists_eq_of_mem_pathLinks_axialWord`), then `V(∂p) = U(∂p)` for
`V = baseAxial U y`. -/
theorem plaquetteHolonomy_baseAxial_of_forall_box (U : LatticeLink (ι → ZMod M) ι → G)
    (y : ι → ZMod M) (p : LatticePlaquette (ι → ZMod M) ι)
    (hU : ∀ q : ι → ℤ, (∀ κ, min 0 (Abelian.torusOffset y p.site κ) ≤ q κ ∧
        q κ ≤ max 0 (Abelian.torusOffset y p.site κ)) → ∀ κ,
        q κ + 1 ≤ max 0 (Abelian.torusOffset y p.site κ) →
        Commute (U ⟨y + fun κ' ↦ (q κ' : ZMod M), κ⟩) (plaquetteHolonomy (Pi.single · 1) U p)) :
    plaquetteHolonomy (Pi.single · 1) (baseAxial U y) p =
      plaquetteHolonomy (Pi.single · 1) U p := by
  refine plaquetteHolonomy_baseAxial_of_commute U y p (Subgroup.mem_centralizer_singleton_iff.1
    (pathHolonomy_mem_of_forall_mem_pathLinks _ _ fun l hl ↦ ?_))
  obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord
    (e := fun κ ↦ Pi.single κ (1 : ZMod M)) (Finset.nodup_toList _) (p := 0)
    (fun κ ↦ ⟨min_le_left _ _, le_max_left _ _⟩) (fun κ _ ↦ rfl) (x := y) (l := l)
    (by simpa using hl)
  rw [sum_zsmul_single_one] at hsite
  rw [Subgroup.mem_centralizer_singleton_iff]
  obtain ⟨x, κ⟩ := l
  dsimp only at hsite hqd
  subst hsite
  exact hU q hq κ hqd

end AxialSide

end LatticeGauge
