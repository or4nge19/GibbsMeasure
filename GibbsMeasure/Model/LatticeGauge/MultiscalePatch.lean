/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCutoff
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceRefine
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal

/-!
# The patches of a separated multiscale geometry

On the torus `(ℤ/n)^ι` with a multiscale geometry separated by `ϱ L^j`, `ϱ ≥ 4 d L + 4 d + 2`
(`sliceSeparation`), the **patches** are the pairs `p = (j, c)` of a level `j ≤ k` and a corner
`c` of a block of side `L ^ j`, with bumps `χ_p = θ_j · χ^{(j)}_c` (`patchBump`): the layer bump
`θ_j` (`layerBump`) times the bump of the block (`blockBump`). They form a partition of unity
(`sum_patchBump`) of total variation at most `4 / ℓ(x)` along a bond
(`sum_abs_patchBump_add_single_sub_le`).

A patch is **admissible** (`IsAdmissiblePatch`) if the sites at offsets less than `4 L^j` from
`c - L^j 𝟙` (the cube of its near blocks and their forward neighbours) have layer `j` or `j - 1`.
**Every patch with a nonzero bump is admissible**
(`isAdmissiblePatch_of_patchBump_ne_zero`): its sites are farther than `4 d L^j` from
`Ω (j + 1)` and within `(4 d + 1) L^{j-1}` of `Ω j`, and the cube has graph diameter at most
`d (4 L^j - 1)` (`dist_le_mul_of_val_sub_lt`); the separation `ϱ L^{j-1}` of `Ω (j - 1)` exceeds
`(4 d L + 4 d + 1) L^{j-1}`. This is where the separation `C(d) L ≤ ϱ` is forced: the patches of
level `j` have size `L^j`, the layer `j - 1` around `Ω j` has thickness `ϱ L^{j-1}`. It holds in
Bałaban's range (`LatticeGauge.exists_maximalDomains_le_separation`).

**A site lies in the near blocks of at most `2 · 3^d` admissible patches**
(`card_filter_isAdmissiblePatch_le`): two levels, `3^d` corners per level.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The separation constant of the multiscale slice**: `4 d L + 4 d + 2`. -/
noncomputable def sliceSeparation (d L : ℕ) : ℝ := 4 * d * L + 4 * d + 2

theorem le_sliceSeparation (d L : ℕ) : (4 * d + 2 : ℝ) ≤ sliceSeparation d L := by
  unfold sliceSeparation
  have : (0 : ℝ) ≤ 4 * d * L := by positivity
  linarith

/-! ### Distances in a cube -/

/-- **The graph diameter of a cube**: two sites with offsets less than `R` from `p` are at
distance at most `d (R - 1)`. -/
theorem dist_le_mul_of_val_sub_lt {p x y : ι → ZMod n} {R : ℕ}
    (hx : ∀ μ, (x μ - p μ).val < R) (hy : ∀ μ, (y μ - p μ).val < R) :
    (𝕋 : SimpleGraph (ι → ZMod n)).dist x y ≤ Fintype.card ι * (R - 1) := by
  classical
  refine (dist_le_torusNatDist x y).trans ?_
  unfold torusNatDist
  calc ∑ ν, (x ν - y ν).valMinAbs.natAbs ≤ ∑ _ν : ι, (R - 1) := sum_le_sum fun ν _ ↦ by
        have h : (Int.cast (((x ν - p ν).val : ℤ) - ((y ν - p ν).val : ℤ)) : ZMod n) =
            x ν - y ν := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          ring
        refine (natAbs_valMinAbs_le_of_intCast_eq h).trans ?_
        have h1 := hx ν
        have h2 := hy ν
        rcases Int.natAbs_eq (((x ν - p ν).val : ℤ) - ((y ν - p ν).val : ℤ)) with h3 | h3 <;>
          omega
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-! ### The patch bumps -/

section Bump

variable (L k Ω) in
/-- **The bump of a patch** `p = (j, c)`: `θ_j(x) χ^{(j)}_c(x)` if `c` is a corner of a block of
side `L ^ j`, and `0` otherwise. -/
noncomputable def patchBump (p : Fin (k + 1) × (ι → ZMod n)) (x : ι → ZMod n) : ℝ :=
  if blockCorner L p.1 p.2 = p.2 then layerBump L k Ω p.1 x * blockBump L p.1 p.2 x else 0

omit [NeZero n] in
theorem patchBump_nonneg (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) (p : Fin (k + 1) × (ι → ZMod n)) (x : ι → ZMod n) :
    0 ≤ patchBump L k Ω p x := by
  unfold patchBump
  split_ifs
  · exact mul_nonneg (layerBump_nonneg hgeom.one_le hsep hϱ _ x)
      (blockBump_mem_Icc hgeom.one_le _ _ x).1
  · exact le_rfl

/-- **The patch bumps sum to `1`.** -/
theorem sum_patchBump (hgeom : IsMultiscaleGeometry L k Ω) (x : ι → ZMod n) :
    ∑ p, patchBump L k Ω p x = 1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ j : Fin (k + 1), ∑ c, patchBump L k Ω (j, c) x = layerBump L k Ω j x := by
    intro j
    simp only [patchBump]
    rw [← sum_filter]
    simp only [← mul_sum]
    rw [sum_blockBump hgeom.one_le, mul_one]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ layerBump L k Ω j x), sum_layerBump]

/-- **The total variation of the patch bumps** along a bond is at most `4 / ℓ(x)`. -/
theorem sum_abs_patchBump_add_single_sub_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * Fintype.card ι + 2 ≤ ϱ) (x : ι → ZMod n) (μ : ι) :
    ∑ p, |patchBump L k Ω p (x + Pi.single μ 1) - patchBump L k Ω p x| ≤
      4 * (layerScale L k Ω x)⁻¹ := by
  have hL : 0 < L := hgeom.one_le
  set y := x + Pi.single μ 1 with hy
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL x
  rw [Fintype.sum_prod_type]
  have hj : ∀ j : Fin (k + 1), ∑ c, |patchBump L k Ω (j, c) y - patchBump L k Ω (j, c) x| ≤
      |layerBump L k Ω j y - layerBump L k Ω j x| +
        layerBump L k Ω j x * (2 / (L ^ (j : ℕ) : ℕ)) := by
    intro j
    have hθ0 := layerBump_nonneg hgeom.one_le hsep hϱ j x
    calc ∑ c, |patchBump L k Ω (j, c) y - patchBump L k Ω (j, c) x|
        = ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L j c = c),
            |layerBump L k Ω j y * blockBump L j c y -
              layerBump L k Ω j x * blockBump L j c x| := by
          rw [sum_filter]
          refine sum_congr rfl fun c _ ↦ ?_
          simp only [patchBump]
          split_ifs <;> simp
      _ ≤ ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L j c = c),
            (|layerBump L k Ω j y - layerBump L k Ω j x| * blockBump L j c y +
              layerBump L k Ω j x * |blockBump L j c y - blockBump L j c x|) := by
          refine sum_le_sum fun c _ ↦ ?_
          have e : layerBump L k Ω j y * blockBump L j c y -
              layerBump L k Ω j x * blockBump L j c x =
              (layerBump L k Ω j y - layerBump L k Ω j x) * blockBump L j c y +
                layerBump L k Ω j x * (blockBump L j c y - blockBump L j c x) := by ring
          rw [e]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (blockBump_mem_Icc hL _ c y).1, abs_of_nonneg hθ0]
      _ = |layerBump L k Ω j y - layerBump L k Ω j x| *
            ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L j c = c), blockBump L j c y +
          layerBump L k Ω j x * ∑ c ∈ univ.filter (fun c : ι → ZMod n ↦ blockCorner L j c = c),
            |blockBump L j c y - blockBump L j c x| := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
          rw [sum_blockBump hL, mul_one]
          gcongr
          exact sum_abs_blockBump_add_single_sub_le hL j x μ
  have hθ : ∀ j : Fin (k + 1), layerBump L k Ω j x * (2 / (L ^ (j : ℕ) : ℕ)) ≤
      layerBump L k Ω j x * (2 * (layerScale L k Ω x)⁻¹) := by
    intro j
    have hθ0 := layerBump_nonneg hgeom.one_le hsep hϱ j x
    by_cases h0 : layerBump L k Ω j x = 0
    · rw [h0, zero_mul, zero_mul]
    have hlay := layer_le_of_layerBump_ne_zero hgeom hsep hϱ h0
    refine mul_le_mul_of_nonneg_left ?_ hθ0
    rw [← div_eq_mul_inv]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
    have hle : layerScale L k Ω x ≤ ((L ^ (j : ℕ) : ℕ) : ℝ) := by
      rw [layerScale, Nat.cast_pow]; exact pow_le_pow_right₀ hL1 hlay
    exact div_le_div_of_nonneg_left (by norm_num) hℓ hle
  calc ∑ j : Fin (k + 1), ∑ c, |patchBump L k Ω (j, c) y - patchBump L k Ω (j, c) x|
      ≤ ∑ j : Fin (k + 1), (|layerBump L k Ω j y - layerBump L k Ω j x| +
          layerBump L k Ω j x * (2 * (layerScale L k Ω x)⁻¹)) :=
        sum_le_sum fun j _ ↦ (hj j).trans (add_le_add le_rfl (hθ j))
    _ = ∑ j ∈ range (k + 1), |layerBump L k Ω j y - layerBump L k Ω j x| +
          (∑ j ∈ range (k + 1), layerBump L k Ω j x) * (2 * (layerScale L k Ω x)⁻¹) := by
        rw [sum_add_distrib, ← sum_mul,
          Fin.sum_univ_eq_sum_range (fun j ↦ |layerBump L k Ω j y - layerBump L k Ω j x|),
          Fin.sum_univ_eq_sum_range (fun j ↦ layerBump L k Ω j x)]
    _ ≤ 2 * (layerScale L k Ω x)⁻¹ + 1 * (2 * (layerScale L k Ω x)⁻¹) := by
        rw [sum_layerBump]
        gcongr
        exact sum_abs_layerBump_add_single_sub_le hgeom hsep hϱ x μ
    _ = 4 * (layerScale L k Ω x)⁻¹ := by ring

end Bump

/-! ### Admissible patches -/

section Admissible

variable (L k Ω) in
/-- **An admissible patch** `(j, c)`: the sites at offsets less than `4 L^j` from `c - L^j 𝟙` have
layer `j` or `j - 1`. -/
def IsAdmissiblePatch (j : ℕ) (c : ι → ZMod n) : Prop :=
  ∀ y : ι → ZMod n, (∀ μ, (y μ - nearBase L j c μ).val < 4 * L ^ j) →
    layer k Ω y ≤ j ∧ j ≤ layer k Ω y + 1

instance (j : ℕ) (c : ι → ZMod n) : Decidable (IsAdmissiblePatch L k Ω j c) := by
  unfold IsAdmissiblePatch; infer_instance

omit [Fintype ι] [DecidableEq ι] in
/-- The sites of the near blocks are in the cube of an admissible patch. -/
theorem val_sub_nearBase_lt_of_isNearBlock (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {j : ℕ} (hj : j ≤ k) {c x : ι → ZMod n} (hc : blockCorner L j c = c)
    (h : IsNearBlock L j c (blockCorner L j x)) (μ : ι) :
    (x μ - nearBase L j c μ).val < 3 * L ^ j := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h3j : 3 * L ^ j ≤ n := by
    have := Nat.pow_le_pow_right hL hj
    omega
  exact (isNearBlock_blockCorner_iff hL hLn h3j hc x).1 h μ

/-- **Every patch with a nonzero bump is admissible**, if `sliceSeparation d L ≤ ϱ`. -/
theorem isAdmissiblePatch_of_patchBump_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) {p : Fin (k + 1) × (ι → ZMod n)}
    {x : ι → ZMod n} (h : patchBump L k Ω p x ≠ 0) :
    blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 := by
  obtain ⟨j, c⟩ := p
  dsimp only
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
  have hLn : L ^ (j : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hϱ' : 4 * Fintype.card ι + 2 ≤ ϱ := (le_sliceSeparation _ L).trans hϱ
  simp only [patchBump] at h
  split_ifs at h with hc
  · refine ⟨hc, fun y hy ↦ ?_⟩
    have hθ : layerBump L k Ω j x ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
    have hb : blockBump L j c x ≠ 0 := fun h0 ↦ h (by rw [h0, mul_zero])
    have hnear : IsNearBlock L j c (blockCorner L j x) := fun ν ↦
      (blockBump_ne_zero hL hLn hb ν).elim Or.inl fun h ↦ Or.inr (Or.inl h)
    have hx : ∀ μ, (x μ - nearBase L j c μ).val < 4 * L ^ (j : ℕ) := fun μ ↦
      (val_sub_nearBase_lt_of_isNearBlock hgeom h3 hjk hc hnear μ).trans_le
        (by have := pow_pos hL (j : ℕ); omega)
    have hdist : ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ) ≤
        Fintype.card ι * (4 * (L : ℝ) ^ (j : ℕ) - 1) := by
      have h1 := dist_le_mul_of_val_sub_lt hx hy
      have h2 : (1 : ℕ) ≤ 4 * L ^ (j : ℕ) := by have := pow_pos hL (j : ℕ); omega
      calc ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)
          ≤ ((Fintype.card ι * (4 * L ^ (j : ℕ) - 1) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = _ := by push_cast [Nat.cast_sub h2]; ring
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    constructor
    · -- the layer is at most `j`
      rcases le_or_gt k j with hkj | hjk'
      · exact (layer_le k Ω y).trans hkj
      by_contra hc'
      push Not at hc'
      have hyj : y ∈ Ω (j + 1) := mem_of_le_layer hgeom.nested (by omega) hc'
      have h1 := lt_dist_of_layerBump_ne_zero hgeom.one_le hsep hϱ' hθ hjk' y hyj
      rw [SimpleGraph.dist_comm] at h1
      have : Fintype.card ι * (4 * (L : ℝ) ^ (j : ℕ) - 1) ≤
          4 * Fintype.card ι * (L : ℝ) ^ (j : ℕ) := by nlinarith
      linarith
    · -- the layer is at least `j - 1`
      rcases Nat.lt_or_ge (j : ℕ) 2 with hj2 | hj2
      · omega
      obtain ⟨z, hz, hzx⟩ := exists_dist_lt_of_layerBump_ne_zero hgeom.one_le hsep hϱ' hθ
        (by omega)
      have hG := torus_connected (ι := ι) (n := n)
      have htri : ((𝕋 : SimpleGraph (ι → ZMod n)).dist z y : ℝ) ≤
          (𝕋 : SimpleGraph (ι → ZMod n)).dist z x + (𝕋 : SimpleGraph (ι → ZMod n)).dist x y := by
        exact_mod_cast hG.dist_triangle
      have hyj : y ∈ Ω ((j : ℕ) - 1) := by
        by_contra hy'
        have h1 := hsep ((j : ℕ) - 1) (by omega) (by omega) y hy' z
          (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ (j : ℕ))])
        rw [SimpleGraph.dist_comm] at h1
        have hpow : (L : ℝ) ^ (j : ℕ) = L * (L : ℝ) ^ ((j : ℕ) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ (j : ℕ))]
        have hp0 : (0 : ℝ) ≤ (L : ℝ) ^ ((j : ℕ) - 1) := by positivity
        have hsl : sliceSeparation (Fintype.card ι) L * (L : ℝ) ^ ((j : ℕ) - 1) ≤
            ϱ * (L : ℝ) ^ ((j : ℕ) - 1) := mul_le_mul_of_nonneg_right hϱ hp0
        simp only [sliceSeparation] at hsl
        rw [hpow] at hdist
        nlinarith
      have := (mem_iff_le_layer hgeom.nested (by omega) (by omega)).1 hyj
      omega
  · exact absurd rfl h

/-- **A site lies in the near blocks of at most `2 · 3^d` admissible patches.** -/
theorem card_filter_isAdmissiblePatch_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) (x : ι → ZMod n) :
    (univ.filter fun p : Fin (k + 1) × (ι → ZMod n) ↦ blockCorner L p.1 p.2 = p.2 ∧
      IsAdmissiblePatch L k Ω p.1 p.2 ∧ IsNearBlock L p.1 p.2 (blockCorner L p.1 x)).card ≤
      2 * 3 ^ Fintype.card ι := by
  classical
  have hlev : ∀ j : Fin (k + 1), ∀ c, blockCorner L j c = c → IsAdmissiblePatch L k Ω j c →
      IsNearBlock L j c (blockCorner L j x) →
        (j : ℕ) = layer k Ω x ∨ (j : ℕ) = layer k Ω x + 1 := by
    intro j c hc hadm hn
    have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
    have h := hadm x fun μ ↦ (val_sub_nearBase_lt_of_isNearBlock hgeom h3 hjk hc hn μ).trans_le
      (by have := pow_pos (show 0 < L from hgeom.one_le) (j : ℕ); omega)
    omega
  have hcount : ∀ j : Fin (k + 1), ((univ : Finset (ι → ZMod n)).filter fun c ↦
      blockCorner L j c = c ∧ IsAdmissiblePatch L k Ω j c ∧
        IsNearBlock L j c (blockCorner L j x)).card ≤
      (if (j : ℕ) = layer k Ω x then 3 ^ Fintype.card ι else 0) +
        (if (j : ℕ) = layer k Ω x + 1 then 3 ^ Fintype.card ι else 0) := by
    intro j
    by_cases hj : (j : ℕ) = layer k Ω x ∨ (j : ℕ) = layer k Ω x + 1
    · have h1 : ((univ : Finset (ι → ZMod n)).filter fun c ↦
          blockCorner L j c = c ∧ IsAdmissiblePatch L k Ω j c ∧
            IsNearBlock L j c (blockCorner L j x)).card ≤ 3 ^ Fintype.card ι :=
        (card_le_card fun c hc ↦ by
          rw [mem_filter] at hc ⊢
          exact ⟨hc.1, hc.2.2.2⟩).trans (card_filter_isNearBlock_le L j (blockCorner L j x))
      rcases hj with hj | hj
      · rw [ite_eq_left hj, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right (by omega), ite_eq_left hj]; omega
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ h ↦ hj (hlev j c h.1 h.2.1 h.2.2))]
      exact Nat.zero_le _
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  calc ∑ j : Fin (k + 1), ∑ c, (if blockCorner L j c = c ∧ IsAdmissiblePatch L k Ω j c ∧
        IsNearBlock L j c (blockCorner L j x) then 1 else 0)
      ≤ ∑ j : Fin (k + 1), ((if (j : ℕ) = layer k Ω x then 3 ^ Fintype.card ι else 0) +
          (if (j : ℕ) = layer k Ω x + 1 then 3 ^ Fintype.card ι else 0)) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [← sum_filter, ← card_eq_sum_ones]
        exact hcount j
    _ ≤ 3 ^ Fintype.card ι + 3 ^ Fintype.card ι := by
        rw [sum_add_distrib]
        have e : ∀ a : ℕ, ∑ j : Fin (k + 1), (if (j : ℕ) = a then 3 ^ Fintype.card ι else 0) ≤
            3 ^ Fintype.card ι := fun a ↦ by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j = a then 3 ^ Fintype.card ι else 0),
            sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
        exact add_le_add (e (layer k Ω x)) (e (layer k Ω x + 1))
    _ = 2 * 3 ^ Fintype.card ι := by ring

end Admissible

end LatticeGauge.Multiscale
