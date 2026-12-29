/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverage
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.RunningAverage

/-!
# Interpolation of block sums on the torus

On the torus `(ℤ/n)^ι` with the blocks of side `b = L ^ k`, `b ∣ n` (corners `blockCorner L k`),
every family `g` of block values is the family of **block sums** of a field `ψ` whose gradient is
controlled by the **coarse differences** of `g` alone
(`exists_sum_blockCorner_eq_and_sum_norm_add_single_sub_sq_le`):

  `∑_{x ∈ B(c)} ψ x = g c`,  `∑_x ‖ψ (x + e μ) - ψ x‖² ≤ (2 + 36^d 2^{d+4}) b^{-2d-2} D`,

`D = ∑_ν ∑_x ‖g (c(x + b e ν)) - g (c x)‖²` (that is `b^d` times the sum over the corners), so
the gradient energy is `O(b^{-d-2})` times the coarse gradient energy of the sums — the scaling of
the interpolation operators of T. Bałaban, CMP 96 (1984), 223, (2.129)–(2.130), and the `H'`
correction of the gauge gluing for the multiscale `1`-form coercivity (Wave 2A notes r15).
A field constant on the blocks would lose a factor `b` (jumps across the faces).

**Construction.** The block-step field of the means `P = b^{-d} g ∘ c` is smoothed by the composite
running average of side `b` along the unit steps (`iterRunningAverage`), whose gradient along `μ`
is `b⁻¹` times the coarse difference of `P` (`sum_norm_fwdDiff_iterRunningAverage_sq_le`) and which
stays `ℓ²`-close to `P`, since a step of length `t ≤ b` moves the block corner by `0` or by one
block (`blockCorner_add_nsmul_single`, `norm_blockStep_add_nsmul_sub_le`). The block sums of the
smoothing are then corrected by the quadratic profiles of the blocks (`cellProfile` of the uniform
geometry `Ω = univ`, `isMultiscaleGeometry_const_univ`), normalised to sum `1`
(`sum_blockCorner_profileCorrector`, `sum_norm_profileCorrector_add_single_sub_sq_le`).

Flat (`U = 1`) and one level; the multiscale and covariant gluing is not here.
-/

@[expose] public section

open Finset
open scoped fwdDiff

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Block steps -/

section BlockStep

omit [Fintype ι] in
/-- **A step of length `t ≤ L ^ j` along `μ` moves the block corner by `0` or by `L ^ j e μ`.** -/
theorem blockCorner_add_nsmul_single {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n)
    (x : ι → ZMod n) (μ : ι) {t : ℕ} (ht : t ≤ L ^ j) :
    blockCorner L j (x + t • (Pi.single μ 1 : ι → ZMod n)) = blockCorner L j x ∨
      blockCorner L j (x + t • (Pi.single μ 1 : ι → ZMod n)) =
        blockCorner L j x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
  have hb : 0 < L ^ j := pow_pos hL j
  have key : ∀ z : ZMod n, ((z.val / L ^ j * L ^ j : ℕ) : ZMod n) =
      z - ((z.val % L ^ j : ℕ) : ZMod n) := by
    intro z
    have h := Nat.mod_add_div z.val (L ^ j)
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, mul_comm, add_comm, h, ZMod.natCast_zmod_val]
  set r := (x μ).val % L ^ j with hr
  have hrb : r < L ^ j := Nat.mod_lt _ hb
  have hmod : (x μ + (t : ZMod n)).val % L ^ j = (r + t) % L ^ j := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hLn]
    exact Nat.ModEq.add (Nat.mod_modEq _ _).symm ((Nat.mod_modEq t n).of_dvd hLn)
  have hcoord : ∀ ν, (x + t • (Pi.single μ 1 : ι → ZMod n)) ν =
      if ν = μ then x μ + (t : ZMod n) else x ν := by
    intro ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [h]
  have hcoord' : ∀ ν, (blockCorner L j x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) ν =
      if ν = μ then blockCorner L j x μ + ((L ^ j : ℕ) : ZMod n) else blockCorner L j x ν := by
    intro ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [h]
  by_cases hrt : r + t < L ^ j
  · left
    funext ν
    simp only [blockCorner, hcoord]
    split_ifs with hν
    · subst hν
      rw [key, key, hmod, Nat.mod_eq_of_lt hrt, ← hr]
      push_cast
      ring
    · rfl
  · right
    funext ν
    rw [hcoord']
    simp only [blockCorner, hcoord]
    split_ifs with hν
    · subst hν
      have hsub : (r + t) % L ^ j = r + t - L ^ j := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [key, key, hmod, hsub, ← hr, Nat.cast_sub (by omega)]
      push_cast
      ring
    · rfl

omit [Fintype ι] [NormedSpace ℝ E] in
/-- **A block-step field changes along `t ≤ L ^ j` steps by at most its coarse difference.** -/
theorem norm_blockStep_add_nsmul_sub_le {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n)
    (m : (ι → ZMod n) → E) (x : ι → ZMod n) (μ : ι) {t : ℕ} (ht : t ≤ L ^ j) :
    ‖m (blockCorner L j (x + t • (Pi.single μ 1 : ι → ZMod n))) - m (blockCorner L j x)‖ ≤
      ‖m (blockCorner L j (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))) -
        m (blockCorner L j x)‖ := by
  rcases blockCorner_add_nsmul_single hL hLn x μ ht with h | h
  · rw [h, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [h, blockCorner_add_pow_smul_single hL hLn]

/-- The unit steps of the torus, as a list. -/
noncomputable def unitSteps (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    List (ι → ZMod n) :=
  (univ : Finset ι).toList.map fun μ ↦ (Pi.single μ 1 : ι → ZMod n)

omit [NeZero n] in
theorem single_mem_unitSteps (μ : ι) : (Pi.single μ 1 : ι → ZMod n) ∈ unitSteps ι n :=
  List.mem_map.2 ⟨μ, mem_toList.2 (mem_univ μ), rfl⟩

omit [NeZero n] in
theorem length_unitSteps : (unitSteps ι n).length = Fintype.card ι := by
  rw [unitSteps, List.length_map, length_toList, card_univ]

/-- **The smoothing of a block-step field** `P = m ∘ c` by the composite running average of side
`b = L ^ j` along the unit steps: its gradient along `μ` is at most `b⁻¹` times the coarse
difference, and it is `ℓ²`-close to `P`. -/
theorem blockStep_iterRunningAverage_bounds {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n)
    (m : (ι → ZMod n) → E) :
    (∀ μ, ∑ x, ‖iterRunningAverage (unitSteps ι n) (L ^ j) (fun y ↦ m (blockCorner L j y))
        (x + Pi.single μ 1) - iterRunningAverage (unitSteps ι n) (L ^ j)
          (fun y ↦ m (blockCorner L j y)) x‖ ^ 2 ≤
      (((L ^ j : ℕ) : ℝ)⁻¹) ^ 2 * ∑ x, ‖m (blockCorner L j (x + (L ^ j) •
        (Pi.single μ 1 : ι → ZMod n))) - m (blockCorner L j x)‖ ^ 2) ∧
    ∑ x, ‖m (blockCorner L j x) - iterRunningAverage (unitSteps ι n) (L ^ j)
        (fun y ↦ m (blockCorner L j y)) x‖ ^ 2 ≤
      (2 ^ (Fintype.card ι + 1) - 2) * ∑ ν, ∑ x, ‖m (blockCorner L j (x + (L ^ j) •
        (Pi.single ν 1 : ι → ZMod n))) - m (blockCorner L j x)‖ ^ 2 := by
  have hb := pow_pos hL j
  refine ⟨fun μ ↦ ?_, ?_⟩
  · exact sum_norm_fwdDiff_iterRunningAverage_sq_le (L ^ j) (single_mem_unitSteps μ)
      (fun y ↦ m (blockCorner L j y))
  · rw [← length_unitSteps (n := n)]
    refine sum_norm_sub_iterRunningAverage_sq_le hb (unitSteps ι n)
      (fun y ↦ m (blockCorner L j y)) fun h hh t ht ↦ ?_
    obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hh
    refine (sum_le_sum fun x _ ↦ ?_).trans (single_le_sum (f := fun ν ↦ ∑ x, ‖m (blockCorner L j
      (x + (L ^ j) • (Pi.single ν 1 : ι → ZMod n))) - m (blockCorner L j x)‖ ^ 2)
      (fun ν _ ↦ sum_nonneg fun _ _ ↦ by positivity) (mem_univ μ))
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_blockStep_add_nsmul_sub_le hL hLn m x μ ht.le) 2

end BlockStep

/-! ### The uniform geometry -/

section Uniform

/-- The uniform geometry: every domain is the whole torus. -/
local notation "Ωᵤ" => fun _ : ℕ ↦ (univ : Finset (ι → ZMod n))

/-- In the geometry with every domain the whole torus, every site lies in the top layer. -/
theorem layer_const_univ (k : ℕ) (x : ι → ZMod n) :
    layer k (fun _ ↦ (univ : Finset (ι → ZMod n))) x = k :=
  Nat.findGreatest_eq (mem_univ x)

theorem layerCorner_const_univ (L k : ℕ) (x : ι → ZMod n) :
    layerCorner L k (fun _ ↦ (univ : Finset (ι → ZMod n))) x = blockCorner L k x := by
  rw [layerCorner, layer_const_univ]

/-- **The uniform geometry** of the blocks of side `L ^ k`: every domain the whole torus. -/
theorem isMultiscaleGeometry_const_univ {L k : ℕ} (hL : 1 ≤ L) (hLn : L ^ k ∣ n) :
    IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod n))) :=
  ⟨hL, hLn, fun _ _ _ ↦ subset_refl _, fun _ _ _ _ y _ _ ↦ mem_univ y⟩

/-- **The profile corrector**: `x ↦ ∑_c (S⁻¹ χ_c(x)) • r c`, `χ_c` the quadratic profile of the
block of `c` in the uniform geometry and `S = ∑ χ_c` its total mass. -/
noncomputable def profileCorrector (L k : ℕ) (r : (ι → ZMod n) → E) (x : ι → ZMod n) : E :=
  ∑ c, ((∑ y, cellProfile L k Ωᵤ c y)⁻¹ * cellProfile L k Ωᵤ c x) • r c

/-- **The block sums of the profile corrector** are the values of `r` at the corners, for `r`
vanishing off the corners. -/
theorem sum_blockCorner_profileCorrector {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    {r : (ι → ZMod n) → E} (hr : ∀ c, blockCorner L k c ≠ c → r c = 0) {c₀ : ι → ZMod n}
    (hc₀ : blockCorner L k c₀ = c₀) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), profileCorrector L k r x = r c₀ := by
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) (k := k) hL hLn
  have hcorner : ∀ c, blockCorner L k c = c → layerCorner L k Ωᵤ c = c := fun c hc ↦ by
    rw [layerCorner_const_univ, hc]
  have hS : 0 < ∑ y, cellProfile L k Ωᵤ c₀ y := by
    rw [sum_cellProfile hgeom]
    positivity
  simp only [profileCorrector]
  rw [sum_comm, sum_eq_single c₀]
  · rw [← sum_smul, ← mul_sum]
    have hsupp : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
        cellProfile L k Ωᵤ c₀ x = ∑ y, cellProfile L k Ωᵤ c₀ y := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · rfl
      · by_contra hne
        exact hx (by
          have := layerCorner_eq_of_cellProfile_ne_zero hgeom (hcorner c₀ hc₀) (Ne.symm hne)
          rwa [layerCorner_const_univ] at this)
    rw [hsupp, inv_mul_cancel₀ hS.ne', one_smul]
  · intro c _ hc
    by_cases hcc : blockCorner L k c = c
    · refine sum_eq_zero fun x hx ↦ ?_
      rw [mem_filter] at hx
      have : cellProfile L k Ωᵤ c x = 0 := by
        by_contra hne
        have h := layerCorner_eq_of_cellProfile_ne_zero hgeom (hcorner c hcc) hne
        rw [layerCorner_const_univ, hx.2] at h
        exact hc h.symm
      rw [this, mul_zero, zero_smul]
    · rw [hr c hcc]
      simp
  · simp

/-- **The gradient of the profile corrector**: for `r` vanishing off the corners,
`∑_x ‖P r (x + e μ) - P r x‖² ≤ 2 S⁻² b² (b + 1) (b⁵)^{d-1} ∑_c ‖r c‖²`, `S` the mass of a
profile. -/
theorem sum_norm_profileCorrector_add_single_sub_sq_le {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) {r : (ι → ZMod n) → E} (hr : ∀ c, blockCorner L k c ≠ c → r c = 0)
    (μ : ι) :
    ∑ x, ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖ ^ 2 ≤
      2 * ((((L ^ k : ℕ) * ((L ^ k : ℕ) + 1) * ((L ^ k : ℕ) + 2) / 6 : ℝ) ^ Fintype.card ι)⁻¹) ^ 2 *
        (((L ^ k : ℕ) : ℝ) ^ 2 * ((L ^ k : ℕ) + 1) *
          (((L ^ k : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1)) * ∑ c, ‖r c‖ ^ 2 := by
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) (k := k) hL hLn
  set S : ℝ := (((L ^ k : ℕ) * ((L ^ k : ℕ) + 1) * ((L ^ k : ℕ) + 2) / 6 : ℝ) ^ Fintype.card ι)
  set B : ℝ := ((L ^ k : ℕ) : ℝ) ^ 2 * ((L ^ k : ℕ) + 1) *
    (((L ^ k : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1)
  have hSeq : ∀ c, ∑ y, cellProfile L k Ωᵤ c y = S := fun c ↦ by
    rw [sum_cellProfile hgeom, layer_const_univ]
  have hB : ∀ c, ∑ x, (cellProfile L k Ωᵤ c (x + Pi.single μ 1) - cellProfile L k Ωᵤ c x) ^ 2 ≤
      B := fun c ↦ by
    have h := sum_cellProfile_add_single_sub_sq_le hgeom c μ
    rwa [layer_const_univ] at h
  have hcorner : ∀ c, blockCorner L k c = c → layerCorner L k Ωᵤ c = c := fun c hc ↦ by
    rw [layerCorner_const_univ, hc]
  -- the difference is a sum over the two blocks of `x` and `x + e μ`
  set v : (ι → ZMod n) → (ι → ZMod n) → E := fun x c ↦
    (S⁻¹ * (cellProfile L k Ωᵤ c (x + Pi.single μ 1) - cellProfile L k Ωᵤ c x)) • r c
  have hdiff : ∀ x, profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x =
      ∑ c, v x c := fun x ↦ by
    simp only [profileCorrector, hSeq, v, ← sum_sub_distrib, ← sub_smul, ← mul_sub]
  have hzero : ∀ x c, c ∉ ({blockCorner L k x, blockCorner L k (x + Pi.single μ 1)} :
      Finset (ι → ZMod n)) → v x c = 0 := fun x c hc ↦ by
    by_cases hcc : blockCorner L k c = c
    · have h0 : ∀ y, blockCorner L k y ≠ c → cellProfile L k Ωᵤ c y = 0 := fun y hy ↦ by
        by_contra hne
        have h := layerCorner_eq_of_cellProfile_ne_zero hgeom (hcorner c hcc) hne
        rw [layerCorner_const_univ] at h
        exact hy h
      simp only [mem_insert, mem_singleton, not_or] at hc
      simp only [v, h0 x (Ne.symm hc.1), h0 _ (Ne.symm hc.2), sub_self, mul_zero, zero_smul]
    · simp only [v, hr c hcc, smul_zero]
  have hpt : ∀ x, ‖∑ c, v x c‖ ^ 2 ≤ 2 * ∑ c, ‖v x c‖ ^ 2 := fun x ↦ by
    set T : Finset (ι → ZMod n) := {blockCorner L k x, blockCorner L k (x + Pi.single μ 1)}
    rw [← sum_subset (subset_univ T) fun c _ hc ↦ hzero x c hc]
    have hT : (#T : ℝ) ≤ 2 := by exact_mod_cast card_le_two
    calc ‖∑ c ∈ T, v x c‖ ^ 2 ≤ (∑ c ∈ T, ‖v x c‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ #T * ∑ c ∈ T, ‖v x c‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 2 * ∑ c, ‖v x c‖ ^ 2 :=
          mul_le_mul hT (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ ↦ by positivity)
            (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have hnorm : ∀ x c, ‖v x c‖ ^ 2 = (S⁻¹) ^ 2 *
      ((cellProfile L k Ωᵤ c (x + Pi.single μ 1) - cellProfile L k Ωᵤ c x) ^ 2 * ‖r c‖ ^ 2) :=
    fun x c ↦ by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
      ring
  calc ∑ x, ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖ ^ 2
      ≤ ∑ x, 2 * ∑ c, ‖v x c‖ ^ 2 := sum_le_sum fun x _ ↦ by rw [hdiff]; exact hpt x
    _ = 2 * (S⁻¹) ^ 2 * ∑ c, (∑ x, (cellProfile L k Ωᵤ c (x + Pi.single μ 1) -
          cellProfile L k Ωᵤ c x) ^ 2) * ‖r c‖ ^ 2 := by
        simp only [hnorm, ← mul_sum]
        rw [sum_comm]
        simp only [← sum_mul, mul_assoc]
    _ ≤ 2 * (S⁻¹) ^ 2 * ∑ c, B * ‖r c‖ ^ 2 := by
        gcongr with c
        exact hB c
    _ = 2 * (S⁻¹) ^ 2 * B * ∑ c, ‖r c‖ ^ 2 := by rw [← mul_sum]; ring

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- **The constants of the profile corrector**: for `β ≥ 1`, with the mass
`S = (β (β + 1) (β + 2) / 6)^{d+1}` and the gradient constant `β² (β + 1) (β⁵)^d` of a profile,
`S⁻² β² (β + 1) (β⁵)^d ≤ 2 · 36^{d+1} / β^{d+3}`. -/
theorem profileConstant_le {β : ℝ} (hβ : 1 ≤ β) (d : ℕ) :
    (((β * (β + 1) * (β + 2) / 6) ^ (d + 1))⁻¹) ^ 2 * (β ^ 2 * (β + 1) * (β ^ 5) ^ d) ≤
      2 * 36 ^ (d + 1) / β ^ (d + 3) := by
  have hβ0 : 0 < β := by linarith
  set T := β * (β + 1) * (β + 2) with hTdef
  have hT : β ^ 3 ≤ T := by
    simp only [hTdef]
    have h1 : β ≤ β + 1 := by linarith
    have h2 : β ≤ β + 2 := by linarith
    calc β ^ 3 = β * β * β := by ring
      _ ≤ β * (β + 1) * (β + 2) := by gcongr
  have hT0 : 0 < T := by positivity
  rw [inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : β ^ 2 * (β + 1) * (β ^ 5) ^ d * β ^ (d + 3) = (β + 1) * β ^ (6 * d + 5) := by
    ring
  have e2 : ((T / 6) ^ (d + 1)) ^ 2 = (T ^ 2) ^ (d + 1) / 36 ^ (d + 1) := by
    rw [← pow_mul, mul_comm (d + 1) 2, pow_mul, div_pow T 6 2, div_pow]
    norm_num
  rw [e1, e2, mul_div_assoc', mul_comm (2 : ℝ), mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have h3 : β ^ (6 * d + 6) ≤ (T ^ 2) ^ (d + 1) := by
    calc β ^ (6 * d + 6) = ((β ^ 3) ^ 2) ^ (d + 1) := by ring
      _ ≤ (T ^ 2) ^ (d + 1) := by gcongr
  have h4 : (β + 1) * β ^ (6 * d + 5) ≤ 2 * β ^ (6 * d + 6) := by
    have : β ^ (6 * d + 6) = β * β ^ (6 * d + 5) := by ring
    rw [this]
    have hp : 0 < β ^ (6 * d + 5) := by positivity
    nlinarith
  linarith

/-- **Interpolation of block sums** on the torus (flat, one level; the scaling of T. Bałaban,
CMP 96 (1984), 223, (2.129)–(2.130)): for the blocks of side `b = L ^ k`, `b ∣ n`, every family
`g` of values at the corners is the family of block sums of a field `ψ` with
`∑_x ‖ψ (x + e μ) - ψ x‖² ≤ (2 + 36^d 2^{d+4}) b^{-2d-2} ∑_ν ∑_x ‖g (c(x + b e ν)) - g (c x)‖²`
for every direction `μ`. -/
theorem exists_sum_blockCorner_eq_and_sum_norm_add_single_sub_sq_le {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) (g : (ι → ZMod n) → E) :
    ∃ ψ : (ι → ZMod n) → E,
      (∀ c, blockCorner L k c = c →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), ψ x = g c) ∧
      ∀ μ, ∑ x, ‖ψ (x + Pi.single μ 1) - ψ x‖ ^ 2 ≤
        (2 + 36 ^ Fintype.card ι * 2 ^ (Fintype.card ι + 4)) /
            ((L ^ k : ℕ) : ℝ) ^ (2 * Fintype.card ι + 2) *
          ∑ ν, ∑ x, ‖g (blockCorner L k (x + (L ^ k) • (Pi.single ν 1 : ι → ZMod n))) -
            g (blockCorner L k x)‖ ^ 2 := by
  set β : ℝ := ((L ^ k : ℕ) : ℝ) with hβdef
  have hb : 0 < L ^ k := pow_pos hL k
  have hβ1 : 1 ≤ β := Nat.one_le_cast.2 hb
  have hβ0 : 0 < β := by linarith
  set m : (ι → ZMod n) → E := fun c ↦ (β ^ Fintype.card ι)⁻¹ • g c with hmdef
  set P : (ι → ZMod n) → E := fun y ↦ m (blockCorner L k y) with hPdef
  set ψ₀ := iterRunningAverage (unitSteps ι n) (L ^ k) P with hψ₀
  set D := ∑ ν, ∑ x, ‖g (blockCorner L k (x + (L ^ k) • (Pi.single ν 1 : ι → ZMod n))) -
    g (blockCorner L k x)‖ ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨hgrad, hdist⟩ := blockStep_iterRunningAverage_bounds hL hLn m
  have hm : ∀ a a', ‖m a - m a'‖ ^ 2 = ((β ^ Fintype.card ι)⁻¹) ^ 2 * ‖g a - g a'‖ ^ 2 :=
    fun a a' ↦ by
      simp only [hmdef, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hmsum : ∀ ν, ∑ x, ‖m (blockCorner L k (x + (L ^ k) • (Pi.single ν 1 : ι → ZMod n))) -
      m (blockCorner L k x)‖ ^ 2 = ((β ^ Fintype.card ι)⁻¹) ^ 2 * ∑ x, ‖g (blockCorner L k
        (x + (L ^ k) • (Pi.single ν 1 : ι → ZMod n))) - g (blockCorner L k x)‖ ^ 2 := fun ν ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ hm _ _
  -- the residual block sums
  set r : (ι → ZMod n) → E := fun c ↦ if blockCorner L k c = c then
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), (P x - ψ₀ x) else 0 with hrdef
  have hr : ∀ c, blockCorner L k c ≠ c → r c = 0 := fun c hc ↦ by simp [hrdef, hc]
  have hcard : ∀ c, blockCorner L k c = c →
      ((univ.filter fun x ↦ blockCorner L k x = c).card : ℝ) = β ^ Fintype.card ι := fun c hc ↦ by
    have h := card_filter_blockCorner_eq (ι := ι) hL hLn c
    rw [hc] at h
    rw [h, Nat.cast_pow, ← hβdef]
  refine ⟨ψ₀ + profileCorrector L k r, fun c hc ↦ ?_, fun μ ↦ ?_⟩
  · -- the block sums
    simp only [Pi.add_apply, sum_add_distrib]
    rw [sum_blockCorner_profileCorrector hL hLn hr hc]
    simp only [hrdef, hc, ite_true, sum_sub_distrib]
    have hP : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), P x =
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), m c :=
      sum_congr rfl fun x hx ↦ by rw [mem_filter] at hx; simp only [hPdef, hx.2]
    rw [hP, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard c hc, hmdef, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
    abel
  · -- the gradient
    obtain ⟨d', hd'⟩ : ∃ d', Fintype.card ι = d' + 1 :=
      ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ⟩; omega⟩
    have hG : ∑ x, ‖ψ₀ (x + Pi.single μ 1) - ψ₀ x‖ ^ 2 ≤
        (β ^ (2 * Fintype.card ι + 2))⁻¹ * D := by
      refine (hgrad μ).trans ?_
      rw [hmsum μ, ← hβdef]
      have hsingle : ∑ x, ‖g (blockCorner L k (x + (L ^ k) • (Pi.single μ 1 : ι → ZMod n))) -
          g (blockCorner L k x)‖ ^ 2 ≤ D :=
        single_le_sum (f := fun ν ↦ ∑ x, ‖g (blockCorner L k (x + (L ^ k) •
          (Pi.single ν 1 : ι → ZMod n))) - g (blockCorner L k x)‖ ^ 2)
          (fun ν _ ↦ sum_nonneg fun _ _ ↦ by positivity) (mem_univ μ)
      have e : (β⁻¹) ^ 2 * ((β ^ Fintype.card ι)⁻¹) ^ 2 = (β ^ (2 * Fintype.card ι + 2))⁻¹ := by
        field_simp
        ring
      rw [← mul_assoc, e]
      exact mul_le_mul_of_nonneg_left hsingle (by positivity)
    have hr2 : ∑ c, ‖r c‖ ^ 2 ≤ β ^ Fintype.card ι * ∑ x, ‖P x - ψ₀ x‖ ^ 2 := by
      rw [← sum_fiberwise univ (fun x ↦ blockCorner L k x) (fun x ↦ ‖P x - ψ₀ x‖ ^ 2), mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      by_cases hc : blockCorner L k c = c
      · simp only [hrdef, hc, ite_true]
        rw [← hcard c hc]
        calc ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), (P x - ψ₀ x)‖ ^ 2
            ≤ (∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c), ‖P x - ψ₀ x‖) ^ 2 := by
              gcongr
              exact norm_sum_le _ _
          _ ≤ _ := sq_sum_le_card_mul_sum_sq
      · simp only [hrdef, hc, ite_false, norm_zero]
        rw [zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by positivity)
    have hdist' : ∑ x, ‖P x - ψ₀ x‖ ^ 2 ≤
        2 ^ (Fintype.card ι + 1) * (((β ^ Fintype.card ι)⁻¹) ^ 2 * D) := by
      refine hdist.trans ?_
      simp only [hmsum, ← mul_sum]
      have h2 : (2 : ℝ) ^ (Fintype.card ι + 1) - 2 ≤ 2 ^ (Fintype.card ι + 1) := by linarith
      have hX : 0 ≤ ((β ^ Fintype.card ι)⁻¹) ^ 2 * D := by positivity
      exact mul_le_mul_of_nonneg_right h2 hX
    have hC := sum_norm_profileCorrector_add_single_sub_sq_le hL hLn hr μ
    rw [← hβdef, hd', show d' + 1 - 1 = d' from rfl] at hC
    rw [hd'] at hr2 hdist' hG
    have hK := profileConstant_le hβ1 d'
    have hC' : ∑ x, ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖ ^ 2 ≤
        36 ^ (d' + 1) * 2 ^ (d' + 1 + 3) * (β ^ (2 * (d' + 1) + 2))⁻¹ * D := by
      refine hC.trans ?_
      calc 2 * (((β * (β + 1) * (β + 2) / 6) ^ (d' + 1))⁻¹) ^ 2 *
            (β ^ 2 * (β + 1) * (β ^ 5) ^ d') * ∑ c, ‖r c‖ ^ 2
          ≤ 2 * (2 * 36 ^ (d' + 1) / β ^ (d' + 3)) *
              (β ^ (d' + 1) * (2 ^ (d' + 1 + 1) * (((β ^ (d' + 1))⁻¹) ^ 2 * D))) := by
            rw [mul_assoc 2]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num))
              (hr2.trans (mul_le_mul_of_nonneg_left hdist' (by positivity)))
              (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 36 ^ (d' + 1) * 2 ^ (d' + 1 + 3) * (β ^ (2 * (d' + 1) + 2))⁻¹ * D := by
            field_simp
            ring
    have hsplit : ∀ x, ‖(ψ₀ + profileCorrector L k r) (x + Pi.single μ 1) -
        (ψ₀ + profileCorrector L k r) x‖ ^ 2 ≤
        2 * ‖ψ₀ (x + Pi.single μ 1) - ψ₀ x‖ ^ 2 +
          2 * ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖ ^ 2 :=
      fun x ↦ by
        simp only [Pi.add_apply]
        have e : ψ₀ (x + Pi.single μ 1) + profileCorrector L k r (x + Pi.single μ 1) -
            (ψ₀ x + profileCorrector L k r x) = (ψ₀ (x + Pi.single μ 1) - ψ₀ x) +
              (profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x) := by abel
        rw [e]
        have := norm_add_le (ψ₀ (x + Pi.single μ 1) - ψ₀ x)
          (profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x)
        nlinarith [norm_nonneg (ψ₀ (x + Pi.single μ 1) - ψ₀ x),
          norm_nonneg (profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x),
          norm_nonneg ((ψ₀ (x + Pi.single μ 1) - ψ₀ x) +
            (profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x)),
          sq_nonneg (‖ψ₀ (x + Pi.single μ 1) - ψ₀ x‖ -
            ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖)]
    rw [hd']
    calc ∑ x, ‖(ψ₀ + profileCorrector L k r) (x + Pi.single μ 1) -
          (ψ₀ + profileCorrector L k r) x‖ ^ 2
        ≤ ∑ x, (2 * ‖ψ₀ (x + Pi.single μ 1) - ψ₀ x‖ ^ 2 +
          2 * ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖ ^ 2) :=
          sum_le_sum fun x _ ↦ hsplit x
      _ = 2 * ∑ x, ‖ψ₀ (x + Pi.single μ 1) - ψ₀ x‖ ^ 2 +
          2 * ∑ x, ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖ ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * ((β ^ (2 * (d' + 1) + 2))⁻¹ * D) +
          2 * (36 ^ (d' + 1) * 2 ^ (d' + 1 + 3) * (β ^ (2 * (d' + 1) + 2))⁻¹ * D) := by
          gcongr
      _ = (2 + 36 ^ (d' + 1) * 2 ^ (d' + 1 + 4)) / β ^ (2 * (d' + 1) + 2) * D := by
          rw [div_eq_mul_inv]
          ring

end Uniform

end LatticeGauge.Multiscale
