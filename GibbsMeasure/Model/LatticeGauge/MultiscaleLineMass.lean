/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LineLiftError
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineLift
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest

/-!
# The line mass of the multiscale `1`-form operator is uniformly local

On the torus `(ℤ/n)^ι` with a multiscale geometry `Ω` separated by `ϱ`, the averaging term
`M = Qᴴ W Q` of the operator of the `1`-forms (`multiscaleOneFormOperator`) is built from the line
sums `Q` of the bonds of the levels (`levelLineSumMatrix`, T. Bałaban, CMP 99 (1985), 389, (3.16))
with the weights `W_j = a (L^j)^{-d-4}` (`levelBondWeight`). This file proves rs17 §25.3: **the
actual line mass is uniformly local in the block Schur algebra of rs17 (25.3)**, for every unitary
field `U`.

* **The read patch** of a bond `(j, y, μ)` of the levels is the pair of blocks of side `L^j` of `y`
  and of `y + L^j e_μ`; a line sum reads only the links along `μ` there
  (`levelLineSum_congr_of_patch`, `levelLineSumMatrix_apply_eq_zero`). Its **anchor** is its end
  block of layer `j` (`layer_anchor_of_isLevelBond`). Under the separation `4 d L ≤ ϱ`, every site
  of the read patch has layer `j - 1` or `j` and is within layer distance `2 d L ≤ R_Q = 4 d L + 4`
  of the anchor (`sub_one_le_layer_and_layerDist_anchor_le`, `layer_mem_of_isLevelBond`; rs17
  (25.8)); a bond reads at most `2 L^d` cells (`card_image_layerCorner_patch_le`, with
  `card_image_blockCorner_filter_le`) and a cell is read by at most `4 d` bonds
  (`card_filter_levelBond_reads_le`).
* **The normalised line mass** `Y = W^{1/2} Q S`, `S` the scale `ℓ` of the base site of a link
  (rs17's `Y = S_c⁻¹ Q S` in orthonormal coarse coordinates, times `√a`): by Jensen on the read
  patch (`levelBondWeight_mul_norm_levelLineSum_scale_sq_le`) every block has norm at most `√a`
  (`blockNorm_lineMass_le`; rs17: `‖Y_cy‖ ≤ √2`), and the block Schur norm at rate `ν ≥ 0`, rows
  labelled by their bonds with the pseudometric `D(r(c), ·)` of their anchors, is at most
  `√a max(2 L^d, 4 d) e^{ν R_Q}` (`blockSchurNorm_lineMass_le`; rs17 (25.9): `𝒩_ν(Y) ≤ y₀`).
* **rs17 (25.9)** (`blockSchurNorm_scale_lineMass_scale_le`):
  `𝒩_ν(S Qᴴ W Q S) ≤ m₀ = a y₀²`, `y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}`, the blocks the cells of the
  base sites and the layer distance of their corners, from `S Qᴴ W Q S = Yᴴ Y`,
  `Matrix.l2_blockSchurNorm_mul_mul_conjTranspose_le` and the restriction of the labels to the
  corners (`Matrix.l2_blockSchurNorm_le_of_injective`).

**Source strength.** rs17 states (25.9) at `U = 1` for the selected bonds of the whole torus and
the separation `ϱ > 4 d L + 4` of (25.2); here every unitary field, every set `S` of bonds, and
`4 d L ≤ ϱ`. The coupling is the single `a` of `multiscaleOneFormOperator` (rs17's `a₊`). The
intermediate bounds are sharper than printed (`‖Y_cy‖ ≤ 1` for `a = 1`, `𝒩_ν(Y) ≤ y₀ / 2`).

## References

* rs17 `solution-r7.md`, §25.3, (25.8)–(25.9).
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The read patch of a bond of the levels -/

section Patch

omit [DecidableEq ι] in
/-- **The `ℓ¹` diameter of a cube**: two sites with offsets less than `R` from `p` are at `ℓ¹`
torus distance at most `d (R - 1)`. -/
theorem torusNatDist_le_of_val_sub_lt {p x y : ι → ZMod n} {R : ℕ}
    (hx : ∀ μ, (x μ - p μ).val < R) (hy : ∀ μ, (y μ - p μ).val < R) :
    torusNatDist x y ≤ Fintype.card ι * (R - 1) := by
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

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

/-- **The anchor of a bond of the levels** has the layer of the bond and lies in its two blocks. -/
theorem layer_anchor_of_isLevelBond (hgeom : IsMultiscaleGeometry L k Ω) {j : ℕ} (hjk : j ≤ k)
    {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ) :
    layer k Ω (if layer k Ω y = j then y else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) = j ∧
      (blockCorner L j (if layer k Ω y = j then y
          else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) = y ∨
        blockCorner L j (if layer k Ω y = j then y
          else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
          y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hcc : blockCorner L j (if layer k Ω y = j then y
      else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) = if layer k Ω y = j then y
      else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
    split_ifs
    · exact hb.1
    · rw [blockCorner_add_pow_smul_single hL hLn, hb.1]
  refine ⟨layer_of_blockCorner_eq_of_isLevelBond hgeom hjk hb hcc, ?_⟩
  rw [hcc]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The read patch of a bond of the levels is uniformly local** (rs17 §25.3): under the
separation `4 d L ≤ ϱ`, every site `w` of the two blocks of a bond `(j, y, μ)` of the levels has
layer `≥ j - 1` and is within layer distance `2 d L` of the anchor of the bond (its end block of
layer `j`). -/
theorem sub_one_le_layer_and_layerDist_anchor_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {j : ℕ} (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ)
    {w : ι → ZMod n}
    (hw : blockCorner L j w = y ∨ blockCorner L j w = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) :
    j - 1 ≤ layer k Ω w ∧
      layerDist 𝕋 (L : ℝ) k Ω (if layer k Ω y = j then y
        else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) w ≤ 2 * Fintype.card ι * L := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  obtain ⟨ha, haw⟩ := layer_anchor_of_isLevelBond hgeom hjk hb
  set a := if layer k Ω y = j then y else y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)
  have hd := torusNatDist_le_of_val_sub_lt (val_sub_lt_two_mul_of_blockCorner hL haw)
    (val_sub_lt_two_mul_of_blockCorner hL hw)
  have hpow : (L : ℝ) ^ j ≤ L * (L : ℝ) ^ (j - 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using hL1
    · rw [← pow_succ', Nat.sub_add_cancel hj]
  have hP : (0 : ℝ) < (L : ℝ) ^ (j - 1) := pow_pos (by linarith) _
  have hr : torusDist a w ≤ 2 * Fintype.card ι * (L : ℝ) ^ j := by
    rw [torusDist_eq_torusNatDist]
    have h1 : ((torusNatDist a w : ℕ) : ℝ) ≤ ((Fintype.card ι * (2 * L ^ j - 1) : ℕ) : ℝ) := by
      exact_mod_cast hd
    have h2 : ((Fintype.card ι * (2 * L ^ j - 1) : ℕ) : ℝ) ≤ 2 * Fintype.card ι * (L : ℝ) ^ j := by
      have : Fintype.card ι * (2 * L ^ j - 1) ≤ 2 * Fintype.card ι * L ^ j := by
        have := Nat.sub_le (2 * L ^ j) 1
        nlinarith
      exact_mod_cast this
    linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h2r : 2 * (2 * Fintype.card ι * (L : ℝ) ^ j) ≤ ϱ * (L : ℝ) ^ (layer k Ω a - 1) := by
    rw [ha]
    calc 2 * (2 * Fintype.card ι * (L : ℝ) ^ j) ≤ 4 * Fintype.card ι * (L * (L : ℝ) ^ (j - 1)) :=
          by nlinarith
      _ = 4 * Fintype.card ι * L * (L : ℝ) ^ (j - 1) := by ring
      _ ≤ ϱ * (L : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_right hϱ hP.le
  refine ⟨?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ 2 * Fintype.card ι * (L : ℝ) ^ j := by positivity
    have h := sub_one_le_layer_of_torusDist_le hgeom.nested hsep (x := a) (w := w)
      (by linarith)
    rwa [ha] at h
  · refine (layerDist_le_of_torusDist_le hgeom.one_le hgeom.nested hsep hr h2r).trans ?_
    rw [ha, inv_pow]
    calc 2 * Fintype.card ι * (L : ℝ) ^ j * ((L : ℝ) ^ (j - 1))⁻¹
        ≤ 2 * Fintype.card ι * (L * (L : ℝ) ^ (j - 1)) * ((L : ℝ) ^ (j - 1))⁻¹ := by
          gcongr
      _ = 2 * Fintype.card ι * L := by field_simp

/-- **A block of side `L^{i+1}` meets at most `L^d` blocks of side `L^i`.** -/
theorem card_image_blockCorner_filter_le (hL : 0 < L) {i : ℕ} (hLn : L ^ (i + 1) ∣ n)
    (c₀ : ι → ZMod n) :
    ((univ.filter fun w ↦ blockCorner L (i + 1) w = c₀).image (blockCorner L i)).card ≤
      L ^ Fintype.card ι := by
  set B := univ.filter fun w ↦ blockCorner L (i + 1) w = c₀ with hBdef
  rcases B.eq_empty_or_nonempty with hB | ⟨w₀, hw₀⟩
  · rw [hB, image_empty, card_empty]
    exact Nat.zero_le _
  have hc₀ : c₀ = blockCorner L (i + 1) w₀ := (mem_filter.1 hw₀).2.symm
  have hcard : B.card = (L ^ (i + 1)) ^ Fintype.card ι := by
    rw [hBdef, hc₀]
    exact card_filter_blockCorner_eq hL hLn w₀
  have hfib : ∀ c ∈ B.image (blockCorner L i),
      (B.filter fun x ↦ blockCorner L i x = c).card = (L ^ i) ^ Fintype.card ι := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hc
    have he : (B.filter fun x ↦ blockCorner L i x = blockCorner L i w) =
        univ.filter fun x ↦ blockCorner L i x = blockCorner L i w := by
      ext x
      simp only [hBdef, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      rw [← (mem_filter.1 hw).2]
      exact blockCorner_eq_of_le hL (Nat.le_succ i) h
    rw [he]
    exact card_filter_blockCorner_eq hL ((pow_dvd_pow L (Nat.le_succ i)).trans hLn) w
  have h := card_eq_sum_card_image (blockCorner L i) B
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, hcard, pow_succ, mul_pow, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos hL i) _) h).ge

/-- **The layers of the read patch of a bond of the levels** are `j - 1` or `j` (rs17 §25.3):
under the separation `4 d L ≤ ϱ`, a site `w` of the two blocks of a bond `(j, y, μ)` of the
levels has `j - 1 ≤ j(w) ≤ j`. -/
theorem layer_mem_of_isLevelBond (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {j : ℕ} (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ)
    {w : ι → ZMod n}
    (hw : blockCorner L j w = y ∨ blockCorner L j w = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) :
    j - 1 ≤ layer k Ω w ∧ layer k Ω w ≤ j := by
  refine ⟨(sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk hb hw).1, ?_⟩
  rcases hw with h | h
  · exact hb.2.1 w h
  · exact hb.2.2.1 w h

/-- **A bond of the levels reads at most `2 L^d` cells** (rs17 §25.3): under the separation
`4 d L ≤ ϱ`, the cells of the sites of the two blocks of a bond `(j, y, μ)` of the levels number
at most `2 L^d`. -/
theorem card_image_layerCorner_patch_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {j : ℕ} (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ) :
    ((univ.filter fun w ↦ blockCorner L j w = y ∨
        blockCorner L j w = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)).image
      (layerCorner L k Ω)).card ≤ 2 * L ^ Fintype.card ι := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hblock (c₀ : ι → ZMod n)
      (hc₀ : ∀ w, blockCorner L j w = c₀ → j - 1 ≤ layer k Ω w ∧ layer k Ω w ≤ j) :
      ((univ.filter fun w ↦ blockCorner L j w = c₀).image (layerCorner L k Ω)).card ≤
        L ^ Fintype.card ι := by
    by_cases hj : ∃ w, blockCorner L j w = c₀ ∧ layer k Ω w = j
    · obtain ⟨w₀, hw₀, hl₀⟩ := hj
      have hsub : (univ.filter fun w ↦ blockCorner L j w = c₀).image (layerCorner L k Ω) ⊆
          {c₀} := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
        have hw' := (mem_filter.1 hw).2
        have hlw : layer k Ω w = j := by
          rw [← hl₀]
          refine layer_eq_of_blockCorner_eq hL hgeom.nested hgeom.block ?_
          rw [hl₀, hw₀, hw']
        rw [mem_singleton, layerCorner, hlw, hw']
      exact (card_le_card hsub).trans (by
        rw [card_singleton]
        exact Nat.one_le_pow _ _ hL)
    · push Not at hj
      rcases (univ.filter fun w ↦ blockCorner L j w = c₀).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
      · rw [he, image_empty, card_empty]
        exact Nat.zero_le _
      have hw₀' := (mem_filter.1 hw₀).2
      have hj1 : 1 ≤ j := by
        have := hc₀ w₀ hw₀'
        have := hj w₀ hw₀'
        omega
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hcongr : (univ.filter fun w ↦ blockCorner L (i + 1) w = c₀).image (layerCorner L k Ω) =
          (univ.filter fun w ↦ blockCorner L (i + 1) w = c₀).image (blockCorner L i) := by
        refine image_congr fun w hw ↦ ?_
        have hw' := (mem_filter.1 hw).2
        have h1 := hc₀ w hw'
        have h2 := hj w hw'
        rw [layerCorner, show layer k Ω w = i by omega]
      rw [hcongr]
      exact card_image_blockCorner_filter_le hL hLn c₀
  have hor : (univ.filter fun w ↦ blockCorner L j w = y ∨
      blockCorner L j w = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      (univ.filter fun w ↦ blockCorner L j w = y) ∪
        univ.filter fun w ↦ blockCorner L j w = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) :=
    filter_or _ _ _
  rw [hor, image_union, two_mul]
  refine (card_union_le _ _).trans (add_le_add (hblock y fun w hw ↦ ?_) (hblock _ fun w hw ↦ ?_))
  · exact layer_mem_of_isLevelBond hgeom hϱ hsep hjk hb (Or.inl hw)
  · exact layer_mem_of_isLevelBond hgeom hϱ hsep hjk hb (Or.inr hw)

/-- **A cell is read by at most `4 d` bonds of the levels** (rs17 §25.3): under the separation
`4 d L ≤ ϱ`, the bonds `(j, y, μ)` of the levels with a site of the cell of corner `z` in their two
blocks have `j = j(z)` or `j(z) + 1`, and `y` is the block corner of `z` or the one before it
along `μ`. -/
theorem card_filter_levelBond_reads_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ)) (z : ι → ZMod n) :
    (univ.filter fun c : LevelBond S L k Ω ↦ ∃ w, layerCorner L k Ω w = z ∧
      (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))).card ≤
      4 * Fintype.card ι := by
  have hL : 0 < L := hgeom.one_le
  set f : LevelBond S L k Ω → Bool × ι × Bool := fun c ↦
    (decide ((c.1.1.1 : ℕ) = layer k Ω z), c.1.2, decide (blockCorner L c.1.1.1 z = c.1.1.2))
  -- the facts read off a bond that reads `z`
  have hread : ∀ c ∈ (univ.filter fun c : LevelBond S L k Ω ↦ ∃ w, layerCorner L k Ω w = z ∧
      (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))),
      ((c.1.1.1 : ℕ) = layer k Ω z ∨ (c.1.1.1 : ℕ) = layer k Ω z + 1) ∧
        (blockCorner L c.1.1.1 z = c.1.1.2 ∨ blockCorner L c.1.1.1 z =
          c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) := by
    intro c hc
    obtain ⟨w, rfl, hw⟩ := (mem_filter.1 hc).2
    have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.le_of_lt_succ c.1.1.1.2
    obtain ⟨h1, h2⟩ := layer_mem_of_isLevelBond hgeom hϱ hsep hjk c.2 hw
    have hlz := layer_layerCorner hL hgeom.nested hgeom.block w
    refine ⟨by omega, ?_⟩
    rwa [blockCorner_layerCorner_of_layer_le hL h2]
  have hinj : Set.InjOn f (univ.filter fun c : LevelBond S L k Ω ↦ ∃ w, layerCorner L k Ω w = z ∧
      (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))) := by
    intro c hc c' hc' hcc
    obtain ⟨hj, hy⟩ := hread c hc
    obtain ⟨hj', hy'⟩ := hread c' hc'
    simp only [f, Prod.mk.injEq, decide_eq_decide] at hcc
    obtain ⟨hjj, hμ, hyy⟩ := hcc
    have hjeq : (c.1.1.1 : ℕ) = c'.1.1.1 := by
      rcases hj with h | h <;> rcases hj' with h' | h' <;> omega
    have hjeq' : c.1.1.1 = c'.1.1.1 := Fin.ext hjeq
    have hyeq : c.1.1.2 = c'.1.1.2 := by
      rw [← hjeq'] at hy' hyy
      rw [← hμ] at hy'
      by_cases hz : blockCorner L c.1.1.1 z = c.1.1.2
      · rw [← hz]
        exact hyy.1 hz
      · have hz' : ¬ blockCorner L c.1.1.1 z = c'.1.1.2 := fun h ↦ hz (hyy.2 h)
        have e1 := hy.resolve_left hz
        have e2 := hy'.resolve_left hz'
        exact add_right_cancel (e1.symm.trans e2)
    exact Subtype.ext (Prod.ext (Prod.ext hjeq' hyeq) hμ)
  refine (card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) hinj).trans ?_
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool]
  ring_nf
  exact le_refl _

end Patch

/-! ### The blocks of the normalised line mass -/

section Block

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- **A line sum reads only the two blocks of its bond**: it depends only on the components along
`μ` of the sites of the blocks of `y` and of `y + L^j e_μ`. -/
theorem levelLineSum_congr_of_patch (o : List ι) (hL : 0 < L) {j : ℕ} (hLn : L ^ j ∣ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {v v' : ((ι → ZMod n) × ι) × κ → ℂ} {y : ι → ZMod n} {μ : ι}
    (h : ∀ w, (blockCorner L j w = y ∨
      blockCorner L j w = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) →
      ∀ i, v ((w, μ), i) = v' ((w, μ), i)) :
    levelLineSum o L j U v y μ = levelLineSum o L j U v' y μ := by
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦ ?_
  have hw := blockCorner_add_nsmul_single hL hLn x μ (mem_range.1 ht).le
  rw [(mem_filter.1 hx).2] at hw
  congr 1
  simp only [euclideanField]
  congr 1
  funext i
  exact h _ hw i

omit [DecidableEq κ] in
/-- **Jensen for the scaled line sum of a bond of the levels** (rs17 §25.3, `‖Y_c‖ ≤ √a`): for every
unitary field, `W_j ‖Q_j (S v)(y, μ)‖² ≤ a ∑ ‖v‖²`, `W_j = a (L^j)^{-d-4}` (`levelBondWeight`) and
`S` the scale `ℓ` at the base site: the bond reads sites of layer `≤ j` only, so `ℓ ≤ L^j` there,
and Jensen (`sum_norm_levelLineSum_sq_le`) gives the factor `(L^j)^{d+2}`. -/
theorem levelBondWeight_mul_norm_levelLineSum_scale_sq_le (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {j : ℕ} (hjk : j ≤ k) {y : ι → ZMod n} {μ : ι}
    (hb : IsLevelBond S L k Ω j y μ) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {a : ℝ} (ha : 0 ≤ a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    levelBondWeight (Fintype.card ι) L j a *
        ‖levelLineSum o L j U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * v b) y μ‖ ^ 2 ≤
      a * ∑ b, ‖v b‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  set g : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦
    if layer k Ω b.1.1 ≤ j then (layerScale L k Ω b.1.1 : ℂ) * v b else 0 with hgdef
  have heq : levelLineSum o L j U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * v b) y μ =
      levelLineSum o L j U g y μ := by
    refine levelLineSum_congr_of_patch o hL hLn U fun w hw i ↦ ?_
    have hlw : layer k Ω w ≤ j := by
      rcases hw with h | h
      · exact hb.2.1 w h
      · exact hb.2.2.1 w h
    simp only [hgdef, hlw, ite_true]
  have hm : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by linarith) j
  have hg : ∀ b, ‖g b‖ ^ 2 ≤ ((L : ℝ) ^ j) ^ 2 * ‖v b‖ ^ 2 := by
    intro b
    simp only [hgdef]
    split_ifs with h
    · have hs : layerScale L k Ω b.1.1 ≤ (L : ℝ) ^ j := pow_le_pow_right₀ hL1 h
      have hs0 : 0 ≤ layerScale L k Ω b.1.1 := (layerScale_pos hL _).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs 2) (sq_nonneg _)
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
  have h1 : ‖levelLineSum o L j U g y μ‖ ^ 2 ≤ ∑ y', ‖levelLineSum o L j U g y' μ‖ ^ 2 :=
    single_le_sum (f := fun y' ↦ ‖levelLineSum o L j U g y' μ‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_univ y)
  have h2 := sum_norm_levelLineSum_sq_le o hL hLn U g μ
  have h3 : ∑ x, ‖euclideanField g (x, μ)‖ ^ 2 ≤ ∑ b, ‖g b‖ ^ 2 := by
    rw [sum_norm_sq_eq_sum_norm_link_sq]
    exact single_le_sum (f := fun μ' ↦ ∑ x, ‖euclideanField g (x, μ')‖ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ μ)
  have h4 : ∑ b, ‖g b‖ ^ 2 ≤ ((L : ℝ) ^ j) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun b _ ↦ hg b
  have hW : 0 ≤ levelBondWeight (Fintype.card ι) L j a := by
    unfold levelBondWeight
    positivity
  rw [heq]
  calc levelBondWeight (Fintype.card ι) L j a * ‖levelLineSum o L j U g y μ‖ ^ 2
      ≤ levelBondWeight (Fintype.card ι) L j a * (((L : ℝ) ^ j) ^ (Fintype.card ι + 2) *
          (((L : ℝ) ^ j) ^ 2 * ∑ b, ‖v b‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans (h2.trans ?_)) hW
        exact mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = a * ∑ b, ‖v b‖ ^ 2 := by
        unfold levelBondWeight
        field_simp
        ring

/-- **Every block of the normalised line mass `Y = W^{1/2} Q S` has norm at most `√a`** (rs17
§25.3, `‖Y_cy‖ ≤ √2`, here with the factor `√a` of the coupling and the sharper `1` for `√2`): the
line sums `Q` of the bonds of the levels, the rows weighted by `√W_j`, `W_j = a (L^j)^{-d-4}`, the
columns by the scale `ℓ` of their base site; rows grouped by their bond, columns by the cell of
their base site; for every unitary field. -/
theorem blockNorm_lineMass_le (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {a : ℝ} (ha : 0 ≤ a)
    (u v : (ι → ZMod n) ⊕ LevelBond S L k Ω) :
    blockNorm (fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        levelLineSumMatrix S o L k Ω U *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) u v ≤
      √a := by
  set p := fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  set q := fun b : ((ι → ZMod n) × ι) × κ ↦
    (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  rw [blockNorm]
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg a) fun f ↦ ?_
  rw [Real.sq_sqrt ha, blockIndicator_mulVec_eq]
  set f' : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ if q b = v then f b else 0 with hf'def
  have hf' : ∑ b, ‖f' b‖ ^ 2 ≤ ∑ b, ‖f b‖ ^ 2 := sum_le_sum fun b _ ↦ by
    simp only [hf'def]
    split_ifs
    · exact le_refl _
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
    levelLineSumMatrix S o L k Ω U *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  have hX : ∀ r, (blockIndicator p q Y u v *ᵥ f') r = if p r = u then (Y *ᵥ f') r else 0 := by
    intro r
    simp only [mulVec, dotProduct, blockIndicator_apply]
    split_ifs with hr
    · refine sum_congr rfl fun b _ ↦ ?_
      by_cases hb : q b = v
      · simp [hr, hb]
      · simp [hf'def, hb]
    · simp [hr]
  simp only [hX]
  rcases u with z | c
  · simp only [p, reduceCtorEq, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero]
    positivity
  · rw [Fintype.sum_prod_type, sum_eq_single c (fun c' _ hc' ↦ by
      simp [p, hc']) (by simp)]
    simp only [p, ite_true]
    have hS : (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) *ᵥ
        f') = fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f' b :=
      funext fun b ↦ mulVec_diagonal _ _ _
    have hY : ∀ i, (Y *ᵥ f') (c, i) =
        ((√(levelBondWeight (Fintype.card ι) L c.1.1.1 a) : ℝ) : ℂ) *
          levelLineSum o L c.1.1.1 U (fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f' b) c.1.1.2
            c.1.2 i :=
      fun i ↦ by
        rw [hYdef, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hS,
          levelLineSumMatrix_mulVec]
    simp only [hY, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, ← mul_sum]
    rw [Real.sq_sqrt (by unfold levelBondWeight; positivity), ← EuclideanSpace.norm_sq_eq]
    exact (levelBondWeight_mul_norm_levelLineSum_scale_sq_le o hgeom
      (Nat.le_of_lt_succ c.1.1.1.2) c.2 U ha f').trans (mul_le_mul_of_nonneg_left hf' ha)

/-- **The line sums read only the links along their direction in their two blocks**: an entry of
`levelLineSumMatrix` at the row of `(j, y, μ)` and the link `(w, ν)` vanishes unless `ν = μ` and `w`
is in the block of `y` or of `y + L^j e_μ`. -/
theorem levelLineSumMatrix_apply_eq_zero (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (r : LevelBond S L k Ω × κ)
    (b : ((ι → ZMod n) × ι) × κ)
    (h : ¬ (b.1.2 = r.1.1.2 ∧ (blockCorner L r.1.1.1.1 b.1.1 = r.1.1.1.2 ∨
      blockCorner L r.1.1.1.1 b.1.1 =
        r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n)))) :
    levelLineSumMatrix S o L k Ω U r b = 0 := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ (r.1.1.1.1 : ℕ) ∣ n :=
    (pow_dvd_pow L (Nat.le_of_lt_succ r.1.1.1.1.2)).trans hgeom.pow_dvd
  have he : levelLineSumMatrix S o L k Ω U r b =
      (levelLineSumMatrix S o L k Ω U *ᵥ Pi.single b 1) r := by
    rw [mulVec_single_one, col_apply]
  rw [he, levelLineSumMatrix_mulVec]
  have hz : levelLineSum o L r.1.1.1.1 U (Pi.single b 1) r.1.1.1.2 r.1.1.2 = 0 := by
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun t ht ↦ ?_
    have hw := blockCorner_add_nsmul_single hL hLn x r.1.1.2 (mem_range.1 ht).le
    rw [(mem_filter.1 hx).2] at hw
    have hne : ∀ i, ((x + t • (Pi.single r.1.1.2 1 : ι → ZMod n), r.1.1.2), i) ≠ b := by
      rintro i rfl
      exact h ⟨rfl, hw⟩
    have h0 : euclideanField (Pi.single b (1 : ℂ))
        (x + t • (Pi.single r.1.1.2 1 : ι → ZMod n), r.1.1.2) = 0 := by
      ext i
      simp only [euclideanField, PiLp.toLp_apply, PiLp.zero_apply]
      exact Pi.single_eq_of_ne (hne i) _
    rw [h0, map_zero]
  rw [hz]
  rfl

/-- **The normalised line mass is uniformly local** (rs17 (25.9), `𝒩_ν(Y) ≤ y₀`, here with the
factor `√a` of the coupling): under the separation `4 d L ≤ ϱ`, for every unitary field and
`ν ≥ 0`, the block Schur norm of `Y = W^{1/2} Q S` at rate `ν`, rows labelled by their bond and
columns by their cell, for the pseudometric `D(π ·, π ·)` with `π` the anchor of a bond (its end
block of the level of the bond) and the identity on the corners, is at most
`√a max(2 L^d, 4 d) e^{ν R_Q}`, `R_Q = 4 d L + 4`: a bond reads at most `2 L^d` cells, a cell is
read by at most `4 d` bonds, all within `2 d L ≤ R_Q` of the anchor, and every block has norm at
most `√a`. -/
theorem blockSchurNorm_lineMass_le (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {a : ℝ} (ha : 0 ≤ a) {ν : ℝ}
    (hν : 0 ≤ ν) :
    (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        levelLineSumMatrix S o L k Ω U *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) : ℝ) ≤
      √a * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) := by
  have hL : 0 < L := hgeom.one_le
  set anc : LevelBond S L k Ω → ι → ZMod n := fun c ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) with hanc
  set p := fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  set q := fun b : ((ι → ZMod n) × ι) × κ ↦
    (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
    levelLineSumMatrix S o L k Ω U *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
    layerDist 𝕋 (L : ℝ) k Ω (Sum.elim id anc u) (Sum.elim id anc v)
  set T : LevelBond S L k Ω → Finset (ι → ZMod n) := fun c ↦
    (univ.filter fun w ↦ blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
      c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)).image (layerCorner L k Ω)
  set E := Real.exp (ν * (4 * Fintype.card ι * L + 4))
  set M := ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hsa : 0 ≤ √a := Real.sqrt_nonneg a
  -- the blocks vanish off the cells read by a bond
  have hzero : ∀ c z, z ∉ T c → blockNorm p q Y (Sum.inr c) (Sum.inl z) = 0 := by
    intro c z hz
    refine l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ ?_
    have hrc : r.1 = c := Sum.inr_injective hr
    have hbz : layerCorner L k Ω b.1.1 = z := Sum.inl_injective hb
    rw [hYdef, mul_diagonal, diagonal_mul, levelLineSumMatrix_apply_eq_zero o hgeom U r b ?_,
      mul_zero, zero_mul]
    rintro ⟨-, hw⟩
    subst hrc
    exact hz (mem_image.2 ⟨b.1.1, mem_filter.2 ⟨mem_univ _, hw⟩, hbz⟩)
  have hzero_l : ∀ z v, blockNorm p q Y (Sum.inl z) v = 0 := fun z v ↦
    l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr _ ↦ absurd hr (by simp [p])
  have hzero_r : ∀ u c, blockNorm p q Y u (Sum.inr c) = 0 := fun u c ↦
    l2_blockNorm_eq_zero_of_apply_eq_zero fun r b _ hb ↦ absurd hb (by simp [q])
  -- the weight on a read cell
  have hterm : ∀ c, ∀ z ∈ T c,
      (expWeight ν D (Sum.inr c) (Sum.inl z) : ℝ) * blockNorm p q Y (Sum.inr c) (Sum.inl z) ≤
        E * √a := by
    intro c z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    have hw' := (mem_filter.1 hw).2
    have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.le_of_lt_succ c.1.1.1.2
    have hlw := (layer_mem_of_isLevelBond hgeom hϱ hsep hjk c.2 hw').2
    have hz' : blockCorner L c.1.1.1 (layerCorner L k Ω w) = c.1.1.2 ∨
        blockCorner L c.1.1.1 (layerCorner L k Ω w) =
          c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := by
      rwa [blockCorner_layerCorner_of_layer_le hL hlw]
    have hd := (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk c.2 hz').2
    have hD : D (Sum.inr c) (Sum.inl (layerCorner L k Ω w)) ≤ 4 * Fintype.card ι * L + 4 := by
      have : D (Sum.inr c) (Sum.inl (layerCorner L k Ω w)) =
          layerDist 𝕋 (L : ℝ) k Ω (anc c) (layerCorner L k Ω w) := rfl
      rw [this]
      have hd0 : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
      linarith
    rw [coe_expWeight]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hν))
      (blockNorm_lineMass_le o hgeom U ha _ _) (blockNorm_nonneg (fun _ ↦ norm_nonneg _) _ _ _ _ _)
      hE
  refine l2_blockSchurNorm_le_of_sum_mul_le (by positivity) (fun u ↦ ?_) fun v ↦ ?_
  · rcases u with z₀ | c
    · simp only [hzero_l, mul_zero, sum_const_zero]
      positivity
    · rw [Fintype.sum_sum_type]
      simp only [hzero_r, mul_zero, sum_const_zero, add_zero]
      rw [← sum_subset (subset_univ (T c)) fun z _ hz ↦ by rw [hzero c z hz, mul_zero]]
      refine (sum_le_sum fun z hz ↦ hterm c z hz).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((T c).card : ℝ) ≤ M := by
        exact Nat.cast_le.2 ((card_image_layerCorner_patch_le hgeom hϱ hsep
          (Nat.le_of_lt_succ c.1.1.1.2) c.2).trans (le_max_left _ (4 * Fintype.card ι)))
      calc ((T c).card : ℝ) * (E * √a) ≤ M * (E * √a) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = √a * (M * E) := by ring
  · rcases v with z | c₀
    · rw [Fintype.sum_sum_type]
      simp only [hzero_l, mul_zero, sum_const_zero, zero_add]
      set R := univ.filter fun c : LevelBond S L k Ω ↦ ∃ w, layerCorner L k Ω w = z ∧
        (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
          c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) with hR
      have hTR : ∀ c, z ∈ T c ↔ c ∈ R := fun c ↦ by
        simp only [T, hR, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨w, hwz, hw⟩, fun ⟨w, hwz, hw⟩ ↦ ⟨w, hw, hwz⟩⟩
      rw [← sum_subset (subset_univ R) fun c _ hc ↦ by
        rw [hzero c z ((hTR c).not.2 hc), mul_zero]]
      refine (sum_le_sum fun c hc ↦ hterm c z ((hTR c).2 hc)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard : (R.card : ℝ) ≤ M := by
        exact Nat.cast_le.2 ((card_filter_levelBond_reads_le (S := S) hgeom hϱ hsep z).trans
          (le_max_right (2 * L ^ Fintype.card ι) _))
      calc (R.card : ℝ) * (E * √a) ≤ M * (E * √a) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = √a * (M * E) := by ring
    · simp only [hzero_r, mul_zero, sum_const_zero]
      positivity

/-- **The mass term of the line averages is uniformly local** (rs17 (25.9),
`𝒩_ν(S Q* a S_c⁻² Q S) ≤ m₀ = a₊ y₀²`, `y₀ = 2 max(2 L^d, 4 d) e^{ν R_Q}`, `R_Q = 4 d L + 4`): under
the separation `4 d L ≤ ϱ`, for every unitary field, every coupling `a ≥ 0` and `ν ≥ 0`, the
block Schur norm at rate `ν` (blocks the cells of the base sites of the links, the layer distance
of their corners) of `S Qᴴ W Q S`, `Q` the line sums of the bonds of the levels, `W` their weights
`a (L^j)^{-d-4}` (`levelBondWeight`) and `S` the scale `ℓ` of the base site, is at most `a y₀²`. -/
theorem blockSchurNorm_scale_lineMass_scale_le (o : List ι) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {a : ℝ} (ha : 0 ≤ a) {ν : ℝ}
    (hν : 0 ≤ ν) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((levelLineSumMatrix S o L k Ω U)ᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix S o L k Ω U) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 := by
  set anc : LevelBond S L k Ω → ι → ZMod n := fun c ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) with hanc
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
    layerDist 𝕋 (L : ℝ) k Ω (Sum.elim id anc u) (Sum.elim id anc v) with hD
  set Q := levelLineSumMatrix S o L k Ω U
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  have hstar (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
  have hYY : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
      (Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) =
      Yᴴ * (1 : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ) * Yᴴᴴ := by
    have hW : diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) =
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold levelBondWeight; positivity)]
    rw [conjTranspose_conjTranspose, Matrix.mul_one, hYdef, conjTranspose_mul, conjTranspose_mul,
      diagonal_conjTranspose, diagonal_conjTranspose, hW]
    simp only [Pi.star_def, hstar, Matrix.mul_assoc]
  have hw : ∀ i j k, expWeight ν D i k ≤ expWeight ν D i j * expWeight ν D j k :=
    expWeight_le_mul hν fun x y z ↦
      layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _
  have hsymm : ∀ y y', expWeight ν D y y' = expWeight ν D y' y := fun y y' ↦
    NNReal.coe_inj.1 (by
      rw [coe_expWeight, coe_expWeight, hD]
      simp only
      rw [layerDist_comm (Nat.cast_nonneg L)])
  have hdiag : ∀ y, expWeight ν D y y ≤ 1 := fun y ↦ le_of_eq (NNReal.coe_inj.1 (by
    rw [coe_expWeight, hD]
    simp only
    rw [layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero, NNReal.coe_one]))
  set pc := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1
  set pr := fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  have h1 := Matrix.l2_blockSchurNorm_le_of_injective (𝕜 := ℂ) Sum.inl_injective
    (expWeight ν D) pc pc
    (Yᴴ * (1 : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ) * Yᴴᴴ)
  have h2 := l2_blockSchurNorm_mul_mul_conjTranspose_le hw hsymm (Sum.inl ∘ pc) pr Yᴴ
    (1 : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ)
  have hT := l2_blockSchurNorm_conjTranspose (w := expWeight ν D) pr (Sum.inl ∘ pc) Y
  rw [show (fun y y' ↦ expWeight ν D y' y) = expWeight ν D from
    funext fun y ↦ funext fun y' ↦ (hsymm y y').symm] at hT
  rw [hT] at h2
  have h4 := l2_blockSchurNorm_one_le (𝕜 := ℂ) hdiag pr
  have h5 := blockSchurNorm_lineMass_le o hgeom hϱ hsep U ha hν (S := S) (κ := κ)
  rw [hYY]
  refine h1.trans ?_
  refine (NNReal.coe_le_coe.2 h2).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_pow]
  set M := ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ)
  set E := Real.exp (ν * (4 * Fintype.card ι * L + 4))
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hN0 : (0 : ℝ) ≤ blockSchurNorm (expWeight ν D) pr (Sum.inl ∘ pc) Y := NNReal.coe_nonneg _
  have h5' : (blockSchurNorm (expWeight ν D) pr (Sum.inl ∘ pc) Y : ℝ) ≤ √a * (M * E) := h5
  calc (blockSchurNorm (expWeight ν D) pr (Sum.inl ∘ pc) Y : ℝ) ^ 2 *
        (blockSchurNorm (expWeight ν D) pr pr 1 : ℝ)
      ≤ (√a * (M * E)) ^ 2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ hN0 h5' 2) h4 (NNReal.coe_nonneg _) (sq_nonneg _)
    _ = a * (M * E) ^ 2 := by rw [mul_one, mul_pow, Real.sq_sqrt ha]
    _ ≤ a * (2 * M * E) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        nlinarith [mul_nonneg hM hE]

end Block

end LatticeGauge.Multiscale
