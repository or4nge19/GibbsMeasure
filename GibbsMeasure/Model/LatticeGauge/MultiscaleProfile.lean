/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OneFormSlice

/-!
# Cell errors and the profile corrector of a multiscale geometry

On the torus `(ℤ/n)^ι` with a multiscale geometry (`IsMultiscaleGeometry L k Ω`), the cells are
the blocks of side `ℓ(c) = L ^ j(c)` of their own layer (`layerCorner_eq_iff_blockCorner`). This
file provides the cell tools of the gluing of local potentials across the layers:

* **the error of a field on the bonds inside a cell** (`cellError`, equal to the `blockError` of
  the block of the cell's layer, `blockError_eq_cellError`) and **the cell Poincaré inequality for
  two fields** with vanishing sums on a cell (`sum_norm_sub_sq_le_cellError`):
  `∑_{cell c} ‖f - f'‖² ≤ d ℓ(c)² (cellError c f + cellError c f')`;
* **the profile corrector of the cells** (`layerProfileCorrector`, the uniform-geometry
  `profileCorrector` being its instance, `profileCorrector_eq_layerProfileCorrector`): its cell
  sums are the prescribed values (`sum_layerCorner_layerProfileCorrector`), and, if the layers
  of the two ends of a bond differ by at most one, its weighted gradient energy is
  `∑_{μ, x} ℓ(x)^{-2} ‖∇_μ P r (x)‖² ≤ 4 d L² 36^d ∑_c ℓ(c)^{-d-4} ‖r c‖²`
  (`sum_sum_div_norm_layerProfileCorrector_add_single_sub_sq_le`).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-! ### Cells -/

section Cells

omit [DecidableEq ι] in
/-- **The cells are the blocks of their own layer.** -/
theorem layerCorner_eq_iff_blockCorner (hgeom : IsMultiscaleGeometry L k Ω) {c x : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) :
    layerCorner L k Ω x = c ↔ blockCorner L (layer k Ω c) x = c := by
  rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc]
  have : blockCorner L (layer k Ω c) c = c := hc
  rw [this]

omit [DecidableEq ι] in
theorem layerScale_layerCorner (hgeom : IsMultiscaleGeometry L k Ω) (x : ι → ZMod n) :
    layerScale L k Ω (layerCorner L k Ω x) = layerScale L k Ω x := by
  rw [layerScale, layerScale, layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]

omit [DecidableEq ι] [NeZero n] in
/-- A layer one step higher has scale at most `L` times larger. -/
theorem layerScale_le_mul (hL : 1 ≤ L) {x y : ι → ZMod n} (h : layer k Ω y ≤ layer k Ω x + 1) :
    layerScale L k Ω y ≤ L * layerScale L k Ω x := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [layerScale, layerScale, ← pow_succ']
  exact pow_le_pow_right₀ hL' h

omit [InnerProductSpace ℝ E] in
/-- **The error of a field on the bonds inside the cell of `c`**. -/
noncomputable def cellError (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (A : ι → (ι → ZMod n) → E)
    (c : ι → ZMod n) (f : (ι → ZMod n) → E) : ℝ :=
  ∑ μ, ∑ x, if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
    ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0

omit [InnerProductSpace ℝ E] in
theorem cellError_nonneg (A : ι → (ι → ZMod n) → E) (c : ι → ZMod n) (f : (ι → ZMod n) → E) :
    0 ≤ cellError L k Ω A c f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

omit [InnerProductSpace ℝ E] in
/-- The error inside a cell is the error inside the block of its layer. -/
theorem blockError_eq_cellError (hgeom : IsMultiscaleGeometry L k Ω)
    (A : ι → (ι → ZMod n) → E) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (f : (ι → ZMod n) → E) :
    blockError L (layer k Ω c) A c f = cellError L k Ω A c f := by
  simp only [blockError, cellError, ← layerCorner_eq_iff_blockCorner hgeom hc]

theorem filter_layerCorner_eq (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) :
    univ.filter (fun x ↦ layerCorner L k Ω x = c) =
      univ.filter (fun x ↦ blockCorner L (layer k Ω c) x = c) := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact layerCorner_eq_iff_blockCorner hgeom hc

/-- **The cell Poincaré inequality for two fields**: if `f` and `f'` have vanishing sums on the
cell of `c`, `∑_{cell c} ‖f - f'‖² ≤ d ℓ(c)² (cellError c f + cellError c f')`. -/
theorem sum_norm_sub_sq_le_cellError (hgeom : IsMultiscaleGeometry L k Ω)
    (A : ι → (ι → ZMod n) → E) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    {f f' : (ι → ZMod n) → E}
    (hf : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), f x = 0)
    (hf' : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), f' x = 0) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖f x - f' x‖ ^ 2 ≤
      Fintype.card ι * layerScale L k Ω c ^ 2 *
        (cellError L k Ω A c f + cellError L k Ω A c f') := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hgeom.pow_dvd
  rw [filter_layerCorner_eq hgeom hc] at hf hf' ⊢
  have h := sum_norm_sub_sq_le_blockError hL hLn A (show blockCorner L (layer k Ω c) c = c from hc)
    hf hf'
  rw [blockError_eq_cellError hgeom A hc, blockError_eq_cellError hgeom A hc] at h
  refine h.trans (le_of_eq ?_)
  simp only [layerScale, Nat.cast_pow]

end Cells

/-! ### The profile corrector of the cells -/

section Profile

variable (L k Ω) in
/-- **The profile corrector of the cells**: `x ↦ ∑_c (S_c⁻¹ χ_c(x)) • r c`, `χ_c` the quadratic
profile of the cell of `c` (`cellProfile`) and `S_c` its mass. -/
noncomputable def layerProfileCorrector (r : (ι → ZMod n) → E) (x : ι → ZMod n) : E :=
  ∑ c, ((∑ y, cellProfile L k Ω c y)⁻¹ * cellProfile L k Ω c x) • r c

/-- The profile corrector of the uniform geometry is the profile corrector of its cells. -/
theorem profileCorrector_eq_layerProfileCorrector (r : (ι → ZMod n) → E) :
    profileCorrector L k r = layerProfileCorrector L k (fun _ ↦ univ) r :=
  rfl

/-- **The cell sums of the profile corrector** are the values of `r` at the cell corners, for `r`
vanishing off the corners. -/
theorem sum_layerCorner_layerProfileCorrector (hgeom : IsMultiscaleGeometry L k Ω)
    {r : (ι → ZMod n) → E} (hr : ∀ c, layerCorner L k Ω c ≠ c → r c = 0) {c₀ : ι → ZMod n}
    (hc₀ : layerCorner L k Ω c₀ = c₀) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₀), layerProfileCorrector L k Ω r x =
      r c₀ := by
  have hS : 0 < ∑ y, cellProfile L k Ω c₀ y := by
    rw [sum_cellProfile hgeom]
    have : 0 < L := hgeom.one_le
    positivity
  simp only [layerProfileCorrector]
  rw [sum_comm, sum_eq_single c₀]
  · rw [← sum_smul, ← mul_sum]
    have hsupp : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₀),
        cellProfile L k Ω c₀ x = ∑ y, cellProfile L k Ω c₀ y := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · rfl
      · by_contra hne
        exact hx (layerCorner_eq_of_cellProfile_ne_zero hgeom hc₀ (Ne.symm hne))
    rw [hsupp, inv_mul_cancel₀ hS.ne', one_smul]
  · intro c _ hc
    by_cases hcc : layerCorner L k Ω c = c
    · refine sum_eq_zero fun x hx ↦ ?_
      rw [mem_filter] at hx
      have : cellProfile L k Ω c x = 0 := by
        by_contra hne
        have h := layerCorner_eq_of_cellProfile_ne_zero hgeom hcc hne
        rw [hx.2] at h
        exact hc h.symm
      rw [this, mul_zero, zero_smul]
    · rw [hr c hcc]
      simp
  · simp

/-- **The weighted gradient of the profile corrector**: if the layers of the two ends of a bond
differ by at most one upwards, then for `r` vanishing off the corners
`∑_{μ, x} ℓ(x)^{-2} ‖P r (x + e μ) - P r x‖² ≤ 4 d L² 36^d ∑_c ℓ(c)^{-d-4} ‖r c‖²`. -/
theorem sum_sum_div_norm_layerProfileCorrector_add_single_sub_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {r : (ι → ZMod n) → E} (hr : ∀ c, layerCorner L k Ω c ≠ c → r c = 0) :
    ∑ μ, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
        ‖layerProfileCorrector L k Ω r (x + Pi.single μ 1) - layerProfileCorrector L k Ω r x‖ ^ 2 ≤
      4 * Fintype.card ι * (L : ℝ) ^ 2 * 36 ^ Fintype.card ι *
        ∑ c, (layerScale L k Ω c ^ (Fintype.card ι + 4))⁻¹ * ‖r c‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set d := Fintype.card ι with hd
  set S : (ι → ZMod n) → ℝ := fun c ↦ ∑ y, cellProfile L k Ω c y with hSdef
  have hSpos : ∀ c, 0 < S c := fun c ↦ by
    simp only [hSdef]; rw [sum_cellProfile hgeom]; positivity
  have hℓ0 : ∀ x, 0 < layerScale L k Ω x := fun x ↦ layerScale_pos hL x
  have hμ : ∀ μ : ι, ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
      ‖layerProfileCorrector L k Ω r (x + Pi.single μ 1) - layerProfileCorrector L k Ω r x‖ ^ 2 ≤
      4 * (L : ℝ) ^ 2 * 36 ^ d * ∑ c, (layerScale L k Ω c ^ (d + 4))⁻¹ * ‖r c‖ ^ 2 := by
    intro μ
    obtain ⟨d', hd'⟩ : ∃ d', Fintype.card ι = d' + 1 :=
      ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ⟩; omega⟩
    set v : (ι → ZMod n) → (ι → ZMod n) → E := fun x c ↦
      ((S c)⁻¹ * (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x)) • r c
      with hv
    have hdiff : ∀ x, layerProfileCorrector L k Ω r (x + Pi.single μ 1) -
        layerProfileCorrector L k Ω r x = ∑ c, v x c := fun x ↦ by
      simp only [layerProfileCorrector, hv, hSdef, ← sum_sub_distrib, ← sub_smul, ← mul_sub]
    have hzero : ∀ x c, c ∉ ({layerCorner L k Ω x, layerCorner L k Ω (x + Pi.single μ 1)} :
        Finset (ι → ZMod n)) → v x c = 0 := fun x c hc ↦ by
      by_cases hcc : layerCorner L k Ω c = c
      · have h0 : ∀ y, layerCorner L k Ω y ≠ c → cellProfile L k Ω c y = 0 := fun y hy ↦ by
          by_contra hne
          exact hy (layerCorner_eq_of_cellProfile_ne_zero hgeom hcc hne)
        simp only [mem_insert, mem_singleton, not_or] at hc
        simp only [hv, h0 x (Ne.symm hc.1), h0 _ (Ne.symm hc.2), sub_self, mul_zero, zero_smul]
      · simp only [hv, hr c hcc, smul_zero]
    -- the weight of `x` is at most `L²` times that of the cell
    have hw : ∀ x c, (layerScale L k Ω x ^ 2)⁻¹ * ‖v x c‖ ^ 2 ≤
        (L : ℝ) ^ 2 * (layerScale L k Ω c ^ 2)⁻¹ * ‖v x c‖ ^ 2 := fun x c ↦ by
      by_cases hvc : v x c = 0
      · rw [hvc, norm_zero]; simp
      have hc : c = layerCorner L k Ω x ∨ c = layerCorner L k Ω (x + Pi.single μ 1) := by
        by_contra h
        exact hvc (hzero x c (by simpa using h))
      have hsc : layerScale L k Ω c ≤ L * layerScale L k Ω x := by
        rcases hc with rfl | rfl
        · rw [layerScale_layerCorner hgeom]
          nlinarith [hℓ0 x]
        · rw [layerScale_layerCorner hgeom]
          exact layerScale_le_mul hgeom.one_le (hadj x μ)
      have h1 : (layerScale L k Ω x ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 * (layerScale L k Ω c ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by have := hℓ0 x; positivity)
          (by have := hℓ0 c; positivity)]
        have := hℓ0 c
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hpt : ∀ x, ‖∑ c, v x c‖ ^ 2 ≤ 2 * ∑ c, ‖v x c‖ ^ 2 := fun x ↦ by
      set T : Finset (ι → ZMod n) := {layerCorner L k Ω x, layerCorner L k Ω (x + Pi.single μ 1)}
      rw [← sum_subset (subset_univ T) fun c _ hc ↦ hzero x c hc]
      have hT : (#T : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      calc ‖∑ c ∈ T, v x c‖ ^ 2 ≤ (∑ c ∈ T, ‖v x c‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ ≤ #T * ∑ c ∈ T, ‖v x c‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ 2 * ∑ c, ‖v x c‖ ^ 2 :=
            mul_le_mul hT (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ ↦ by
              positivity) (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
    have hnorm : ∀ x c, ‖v x c‖ ^ 2 = ((S c)⁻¹) ^ 2 *
        ((cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2 * ‖r c‖ ^ 2) :=
      fun x c ↦ by
        simp only [hv, norm_smul, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
        ring
    -- the constant of one cell
    have hcell : ∀ c, ((S c)⁻¹) ^ 2 * ∑ x, (cellProfile L k Ω c (x + Pi.single μ 1) -
        cellProfile L k Ω c x) ^ 2 ≤ 2 * 36 ^ d / layerScale L k Ω c ^ (d + 2) := fun c ↦ by
      set β : ℝ := ((L ^ layer k Ω c : ℕ) : ℝ) with hβ
      have hβ1 : 1 ≤ β := by rw [hβ]; exact_mod_cast Nat.one_le_pow _ _ hL
      have hβc : layerScale L k Ω c = β := by rw [layerScale, hβ, Nat.cast_pow]
      have hB := sum_cellProfile_add_single_sub_sq_le hgeom c μ
      have hSc : S c = (β * (β + 1) * (β + 2) / 6) ^ (d' + 1) := by
        simp only [hSdef]; rw [sum_cellProfile hgeom, hd']
      rw [hd', show d' + 1 - 1 = d' from rfl] at hB
      rw [hSc, hβc, hd]
      rw [hd']
      calc (((β * (β + 1) * (β + 2) / 6) ^ (d' + 1))⁻¹) ^ 2 * ∑ x,
            (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2
          ≤ (((β * (β + 1) * (β + 2) / 6) ^ (d' + 1))⁻¹) ^ 2 *
            (β ^ 2 * (β + 1) * (β ^ 5) ^ d') := by gcongr
        _ ≤ 2 * 36 ^ (d' + 1) / β ^ (d' + 3) := profileConstant_le hβ1 d'
        _ = 2 * 36 ^ (d' + 1) / β ^ (d' + 1 + 2) := by ring_nf
    calc ∑ x, (layerScale L k Ω x ^ 2)⁻¹ *
          ‖layerProfileCorrector L k Ω r (x + Pi.single μ 1) - layerProfileCorrector L k Ω r x‖ ^ 2
        ≤ ∑ x, 2 * ∑ c, (layerScale L k Ω x ^ 2)⁻¹ * ‖v x c‖ ^ 2 := by
          refine sum_le_sum fun x _ ↦ ?_
          rw [hdiff, ← mul_sum, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hpt x) (by positivity)
      _ ≤ ∑ x, 2 * ∑ c, (L : ℝ) ^ 2 * (layerScale L k Ω c ^ 2)⁻¹ * ‖v x c‖ ^ 2 := by
          refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_sum fun c _ ↦ hw x c) (by norm_num)
      _ = 2 * (L : ℝ) ^ 2 * ∑ c, (layerScale L k Ω c ^ 2)⁻¹ * (((S c)⁻¹) ^ 2 *
          ∑ x, (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2) *
            ‖r c‖ ^ 2 := by
          simp only [hnorm, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun c _ ↦ sum_congr rfl fun x _ ↦ ?_
          ring
      _ ≤ 2 * (L : ℝ) ^ 2 * ∑ c, (layerScale L k Ω c ^ 2)⁻¹ *
          (2 * 36 ^ d / layerScale L k Ω c ^ (d + 2)) * ‖r c‖ ^ 2 := by
          gcongr with c
          exact hcell c
      _ = _ := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun c _ ↦ ?_
          have := hℓ0 c
          field_simp
          ring
  calc _ ≤ ∑ _μ : ι, 4 * (L : ℝ) ^ 2 * 36 ^ d *
        ∑ c, (layerScale L k Ω c ^ (d + 4))⁻¹ * ‖r c‖ ^ 2 := sum_le_sum fun μ _ ↦ hμ μ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Profile

end LatticeGauge.Multiscale
