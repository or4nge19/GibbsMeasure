/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCovariantHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnRowEntry
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineEnergyCompare

/-!
# The rows of the line mass of the print's line sums

Said first: the objects are the carrier's block-sum averages `towerBlockSumAverage contourFamily`
over the block average (0.4) of T. Bałaban, CMP 109 (1987) (a READING of `Q_j(U)` of T. Bałaban,
CMP 99 (1985), 389, (3.15)), their matrices taken in the coordinates `levelBasis b`, on the tower
of tori. The row-to-cell bound of `S Qᴴ W Q S` for any matrix `Q` of averages from local facts is
`norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows`; this file supplies those facts for
the print's line sums from the support bound (146) of T. Bałaban, CMP 98 (1985), 17, at each row.

* `Matrix.l2_blockNorm_le_sqrt_sum_sum_norm_sq`: a block of a matrix is bounded in the `ℓ² → ℓ²`
  operator norm by the Frobenius norm of the block (the tool for the block bounds of the rows);
* `abs_toMatrix_towerBlockSumAverage_le_of_pair`: from the support bound
  `‖P_{K-j}(U) Y (c)‖ ≤ Λ L^{-d j} ∑_{pair} ‖Y‖` of the row of a coarse link `c`, every entry of
  the matrix of `Q^B_{K-j}(U)` on that row has `L^{d j} |M| ≤ χ L^j Λ ‖b_{a'}‖`, and the entries at
  the fine links not joining the two blocks of `c` vanish;
* `toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_pair`: with no hypothesis on the field, an
  entry of the matrix of `Q^B_i(U)` vanishes at every fine link not joining the two blocks of its
  row;
* `blockCorner_eq_or_eq_add_of_towerLevelLineSum_ne_zero`,
  `blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero`: a nonzero entry of the print's
  line sums at the bond `(j, y, μ)` reads a fine bond based in the block of `y` or of
  `y + L^j e_μ`;
* `exists_card_le_and_mem_of_towerLevelLineSumMatrix_ne_zero`: on a multiscale geometry separated by
  `ϱ ≥ 4 d L`, a fine bond is read by the rows of at most `4 d` bonds of the levels;
* `layerDist_layerCorner_le_of_towerLevelLineSumMatrix_ne_zero`: two fine bonds read by the rows of
  one bond of the levels have cell corners within layer distance `4 d L + 2 d`;
* `sqrt_levelBondWeight_mul_pow_mul_le`: `√(W_j) L^j ℓ ≤ √a ℓ^{-d/2}` for `0 < ℓ ≤ L^j`;
* `norm_towerLineMass_apply_le`: under the support bound of its row, an entry of
  `Y = W^{1/2} Q S` at the print's line sums is at most `√(W_j) χ L^j Λ ‖b_{a'}‖ ℓ(x)`;
* `blockNorm_towerLineMass_bond_le`: under the support bound of the row of a bond `c` of the
  levels, the block of `Y` between the rows of `c` and a fine bond `(x, ν)` has norm at most
  `√a χ Λ √(|κ| ∑_{a'} ‖b_{a'}‖²) ℓ(x)^{-d/2}`;
* `card_filter_blockCorner_eq_or_eq_add_le`: the two blocks of a bond of the level `j` have at
  most `2 (L^j)^d` sites;
* `blockNorm_towerLineMass_cell_le`: under the support bound of the row of a bond `c` of the
  levels and `a ≥ 0`, the block of `Y` between the rows of `c` and the fine bonds based in one
  cell has norm at most `χ Λ √(2 d |κ| a ∑_{a'} ‖b_{a'}‖²)`;
* `exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond`: the support bound of every
  row with `Λ = 1 + 3 E`, from
  `exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer` at the geometry with
  every domain the torus and the depth of the row, under the plaquette bound `ε₁ ℓ(p)⁻²`;
* `exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le`: the row-to-cell bound of
  `S Qᴴ W Q S` at the print's line sums, with `v_Q = 4 d β₁ β₂ e^{μ (4 d L + 2 d)}`;
* `exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_flat`: its premises hold jointly
  (the flat field).
-/

@[expose] public section

open Finset Matrix

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- **A block of a matrix is bounded by its Frobenius norm**: for the `ℓ² → ℓ²` operator norm,
`|A|(y, y') ≤ (∑_{p i = y} ∑_{q j = y'} ‖A i j‖²)^{1/2}` (Cauchy–Schwarz in the columns of each
row of the block, then in the rows). -/
theorem l2_blockNorm_le_sqrt_sum_sum_norm_sq {𝕜 m n Y : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [DecidableEq Y] (A : Matrix m n 𝕜) (p : m → Y) (q : n → Y) (y y' : Y) :
    blockNorm p q A y y' ≤
      √(∑ i ∈ univ.filter (fun i ↦ p i = y),
        ∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) := by
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (Real.sqrt_nonneg _)
    fun g f hg hf ↦ ?_
  have hrow : ∀ i, ‖(A *ᵥ f) i‖ ≤
      √(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) * √(∑ j, ‖f j‖ ^ 2) := fun i ↦ by
    have he : (A *ᵥ f) i = ∑ j ∈ univ.filter (fun j ↦ q j = y'), A i j * f j := by
      rw [mulVec, dotProduct, sum_filter]
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · have hfj : f j = 0 := by
          by_contra h
          exact hj (hf j h)
        rw [hfj, mul_zero]
    rw [he]
    calc ‖∑ j ∈ univ.filter (fun j ↦ q j = y'), A i j * f j‖
        ≤ ∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ * ‖f j‖ :=
          (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ ↦ norm_mul _ _))
      _ ≤ √(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) *
            √(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖f j‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ √(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) * √(∑ j, ‖f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg
            (subset_univ _) fun _ _ _ ↦ sq_nonneg _)) (Real.sqrt_nonneg _)
  have hdot : star g ⬝ᵥ (A *ᵥ f) =
      ∑ i ∈ univ.filter (fun i ↦ p i = y), star (g i) * (A *ᵥ f) i := by
    rw [dotProduct, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · have hgi : g i = 0 := by
        by_contra h
        exact hi (hg i h)
      rw [Pi.star_apply, hgi, star_zero, zero_mul]
  have hF : 0 ≤ √(∑ j, ‖f j‖ ^ 2) := Real.sqrt_nonneg _
  have hg2 : √(∑ i ∈ univ.filter (fun i ↦ p i = y), ‖g i‖ ^ 2) ≤ √(∑ i, ‖g i‖ ^ 2) :=
    Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _)
  have hrr : ∑ i ∈ univ.filter (fun i ↦ p i = y),
      √(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) ^ 2 =
      ∑ i ∈ univ.filter (fun i ↦ p i = y), ∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2 :=
    sum_congr rfl fun i _ ↦ Real.sq_sqrt (sum_nonneg fun j _ ↦ sq_nonneg ‖A i j‖)
  rw [hdot]
  calc ‖∑ i ∈ univ.filter (fun i ↦ p i = y), star (g i) * (A *ᵥ f) i‖
      ≤ ∑ i ∈ univ.filter (fun i ↦ p i = y), ‖g i‖ *
          (√(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) * √(∑ j, ‖f j‖ ^ 2)) :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
          rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (hrow i) (norm_nonneg _))
    _ = (∑ i ∈ univ.filter (fun i ↦ p i = y), ‖g i‖ *
          √(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2)) * √(∑ j, ‖f j‖ ^ 2) := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring
    _ ≤ (√(∑ i ∈ univ.filter (fun i ↦ p i = y), ‖g i‖ ^ 2) *
          √(∑ i ∈ univ.filter (fun i ↦ p i = y),
            √(∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) ^ 2)) *
          √(∑ j, ‖f j‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hF
    _ ≤ (√(∑ i, ‖g i‖ ^ 2) * √(∑ i ∈ univ.filter (fun i ↦ p i = y),
            ∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2)) * √(∑ j, ‖f j‖ ^ 2) := by
        rw [hrr]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg2 (Real.sqrt_nonneg _)) hF
    _ = √(∑ i ∈ univ.filter (fun i ↦ p i = y),
            ∑ j ∈ univ.filter (fun j ↦ q j = y'), ‖A i j‖ ^ 2) *
          (√(∑ i, ‖g i‖ ^ 2) * √(∑ j, ‖f j‖ ^ 2)) := by ring

end Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- **An entry of the print's line sums from the support bound of its row**: for a level `j ≤ K`,
a coarse link `c` of the level `K - j` and the support bound
`‖P_{K-j}(U) Y (c)‖ ≤ Λ L^{-d j} ∑_{pair} ‖Y‖` of its row (`Λ ≥ 0`, `P` the normalised block-sum
average, the sum over the fine links joining the two blocks of `c`, `blockPairSum`; the form of
(146) of T. Bałaban, CMP 98 (1985), 17, at `c`), and coordinates with
`∑_a b_a(z)² ≤ χ² ‖z‖²`, the entry `((c, a), (l, a'))` of the matrix of `Q^B_{K-j}(U)` in the
coordinates `levelBasis b` has `L^{d j} |M| ≤ χ L^j Λ ‖b_{a'}‖`, and it vanishes at every fine link
`l` not joining the two blocks of `c`. -/
theorem abs_toMatrix_towerBlockSumAverage_le_of_pair {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hjK : j ≤ K)
    {χ Λ : ℝ} (hχ : 0 ≤ χ) (hΛ : 0 ≤ Λ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
    (hpair : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ‖(towerBlockSumAverageNormalized contourFamily U (K - j) Y c : A)‖ ≤
        Λ * (((L : ℝ) ^ (Fintype.card ι * j))⁻¹ *
          blockPairSum (towerIndex L N K (K - j)) (fun l ↦ ‖Y l‖) c))
    (a : κ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a' : κ) :
    (L : ℝ) ^ (Fintype.card ι * j) *
        |LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - j))
          (towerBlockSumAverage contourFamily U (K - j)) (c, a) (l, a')| ≤
      χ * (L : ℝ) ^ j * Λ * ‖b a'‖ ∧
    (¬ (towerIndex L N K (K - j) l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _)) →
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - j))
        (towerBlockSumAverage contourFamily U (K - j)) (c, a) (l, a') = 0) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hpow : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * j) := pow_pos hL0 _
  set M := LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - j))
    (towerBlockSumAverage contourFamily U (K - j)) (c, a) (l, a') with hMdef
  have himage : ‖((towerBlockSumAverage contourFamily U (K - j)
      (Pi.single l (b a')) c : selfAdjoint A) : A)‖ = (L : ℝ) ^ j *
        ‖((towerBlockSumAverageNormalized contourFamily U (K - j)
          (Pi.single l (b a')) c : selfAdjoint A) : A)‖ := by
    rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_inv, hKj,
      abs_of_pos (pow_pos hL0 j), ← mul_assoc, mul_inv_cancel₀ (pow_pos hL0 j).ne', one_mul]
  have hM := abs_toMatrix_levelBasis_apply_le b (towerBlockSumAverage contourFamily U (K - j))
    hχ hb c a l a'
  have key : ∀ S₀ : ℝ, blockPairSum (towerIndex L N K (K - j))
      (fun l' ↦ ‖(Pi.single l (b a') :
        LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) l'‖) c ≤ S₀ →
      (L : ℝ) ^ (Fintype.card ι * j) * |M| ≤ χ * (L : ℝ) ^ j * Λ * S₀ := by
    intro S₀ hS₀
    have h1 : |M| ≤ χ * ((L : ℝ) ^ j * (Λ * (((L : ℝ) ^ (Fintype.card ι * j))⁻¹ * S₀))) := by
      refine hM.trans (mul_le_mul_of_nonneg_left ?_ hχ)
      rw [himage]
      refine mul_le_mul_of_nonneg_left ((hpair _).trans ?_) (pow_pos hL0 j).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS₀ (inv_nonneg.2 hpow.le)) hΛ
    calc (L : ℝ) ^ (Fintype.card ι * j) * |M|
        ≤ (L : ℝ) ^ (Fintype.card ι * j) *
            (χ * ((L : ℝ) ^ j * (Λ * (((L : ℝ) ^ (Fintype.card ι * j))⁻¹ * S₀)))) :=
          mul_le_mul_of_nonneg_left h1 hpow.le
      _ = χ * (L : ℝ) ^ j * Λ * S₀ *
            ((L : ℝ) ^ (Fintype.card ι * j) * ((L : ℝ) ^ (Fintype.card ι * j))⁻¹) := by ring
      _ = χ * (L : ℝ) ^ j * Λ * S₀ := by rw [mul_inv_cancel₀ hpow.ne', mul_one]
  refine ⟨key _ ?_, fun hn ↦ ?_⟩
  · rw [blockPairSum_apply]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun l' _ _ ↦ norm_nonneg _).trans (le_of_eq ?_)
    rw [sum_eq_single l (fun l' _ hl' ↦ by rw [Pi.single_eq_of_ne hl', norm_zero])
      (fun h ↦ absurd (mem_univ l) h), Pi.single_eq_same]
  · have hS0 : blockPairSum (towerIndex L N K (K - j))
        (fun l' ↦ ‖(Pi.single l (b a') :
          LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) l'‖) c ≤ 0 := by
      rw [blockPairSum_apply]
      refine le_of_eq (sum_eq_zero fun l' hl' ↦ ?_)
      have hne : l' ≠ l := fun h ↦ hn (h ▸ (mem_filter.1 hl').2)
      rw [Pi.single_eq_of_ne hne, norm_zero]
    have h0 := key 0 hS0
    rw [mul_zero] at h0
    have h3 : |M| ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; exact h0) hpow
    exact abs_nonpos_iff.1 h3

/-- **The print's line sums read only the links joining the two blocks of their row**: for a level
`i ≤ K` and a coarse link `c` of the level `i`, the entry `((c, a), (l, a'))` of the matrix of the
block-sum average `Q^B_i(U)` in the coordinates `levelBasis b` vanishes at every fine link `l`
whose two end points do not both lie in the blocks of `c.site` and `c.site + e_{c.dir}`, at every
field `U` (`towerBlockSumAverage_apply_congr_of_towerIndex`). -/
theorem toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_pair {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : κ)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a' : κ)
    (hl : ¬ (towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _))) :
    LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
      (towerBlockSumAverage contourFamily U i) (c, a) (l, a') = 0 := by
  rw [LinearMap.toMatrix_apply, levelBasis_apply, levelBasis_repr_apply]
  change b.repr (towerBlockSumAverage contourFamily U i (Pi.single l (b a')) c) a = 0
  have h0 : towerBlockSumAverage contourFamily U i (Pi.single l (b a')) c =
      towerBlockSumAverage contourFamily U i 0 c :=
    towerBlockSumAverage_apply_congr_of_towerIndex (isContourChoice_contourFamily (ι := ι)) U hi
      c fun l' h1 h2 ↦ by
        have hne : l' ≠ l := fun h ↦ hl (by subst h; exact ⟨h1, h2⟩)
        rw [Pi.single_eq_of_ne hne]
        rfl
  rw [h0, map_zero]
  simp

/-- **A nonzero entry of the print's line sums lies in the read patch of its bond**: for a level
`j ≤ K` and a block corner `y` of the level `j` (`blockCorner L j y = y`), if the entry
`((c, a), (l, a'))` of the matrix of `Q^B_{K-j}(U)` at the coarse link `c` of `y` along `μ` is
nonzero, the fine link `l` is based in the block of `y` or in the block of `y + L^j e_μ`. -/
theorem blockCorner_eq_or_eq_add_of_towerLevelLineSum_ne_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hjK : j ≤ K)
    {y : ι → ZMod (towerSize L N K)} (hy : blockCorner L j y = y) (μ : ι) (a : κ)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a' : κ)
    (h : LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - j))
      (towerBlockSumAverage contourFamily U (K - j))
        ((⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink _ ι), a) (l, a') ≠ 0) :
    blockCorner L j l.site = y ∨
      blockCorner L j l.site = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod (towerSize L N K)) := by
  have hi : K - j ≤ K := Nat.sub_le K j
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hbc : ∀ x : ι → ZMod (towerSize L N K),
      blockCorner L j x = towerCorner L N K (K - j) (towerIndex L N K (K - j) x) := fun x ↦ by
    rw [← blockCorner_eq_towerCorner_towerIndex hi, hKj]
  by_contra hn
  refine h (toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_pair b U hi
    (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink _ ι) a l a' ?_)
  rintro ⟨h1, -⟩
  have h1' : towerIndex L N K (K - j) l.site ∈ ({towerIndex L N K (K - j) y,
      towerIndex L N K (K - j) y + Pi.single μ 1} : Finset _) := h1
  refine hn ?_
  rw [hbc]
  rcases mem_insert.1 h1' with e1 | e1
  · left
    rw [e1, ← hbc, hy]
  · right
    rw [mem_singleton] at e1
    rw [e1]
    have e := towerCorner_add_nsmul_single hi (towerIndex L N K (K - j) y) μ 1
    rw [one_nsmul, one_mul, hKj] at e
    rw [e, ← hbc, hy]

/-- **A nonzero entry of the matrix of the print's line sums lies in the read patch of its row**:
for the matrix `Q` of the print's line sums on the bonds of the levels of a depth `k ≤ K` (the
entries of `L^{dj} Q^B_{K-j}(U)` in the coordinates `levelBasis b`, as in
`towerLevelLineSum_mulVec`), a nonzero entry `Q (r, p)` has the fine bond `p` based in the block of
the corner `y` of the bond `r = (j, y, μ)` or in the block of `y + L^j e_μ`. -/
theorem blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
    (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) (h : Q r p ≠ 0) :
    blockCorner L r.1.1.1.1 p.1.1 = r.1.1.1.2 ∨ blockCorner L r.1.1.1.1 p.1.1 =
      r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) := by
  have hjK : (r.1.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ r.1.1.1.1.2).trans hkK
  refine blockCorner_eq_or_eq_add_of_towerLevelLineSum_ne_zero b U hjK r.1.2.1 r.1.1.2 r.2
    ⟨p.1.1, p.1.2⟩ p.2 fun hM ↦ h ?_
  rw [hQ, of_apply, hM, mul_zero, Complex.ofReal_zero]

/-- **A fine bond is read by at most `4 d` rows of the print's line sums**: on a multiscale
geometry of depth `k ≤ K` on the tower torus separated by `ϱ ≥ 4 d L`, for the matrix `Q` of the
print's line sums on the bonds of the levels, the bonds of the levels whose rows have a nonzero
entry at a fine bond `(x, ν)` form a set of at most `4 d` bonds (the bonds reading the cell of `x`,
`card_filter_levelBond_reads_le`). -/
theorem exists_card_le_and_mem_of_towerLevelLineSumMatrix_ne_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    ∃ Rx : Finset (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω),
      Rx.card ≤ 4 * Fintype.card ι ∧ ∀ r p, p.1 = (x, ν) → Q r p ≠ 0 → r.1 ∈ Rx := by
  refine ⟨univ.filter fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ↦
      ∃ w, layerCorner L k Ω w = layerCorner L k Ω x ∧ (blockCorner L c.1.1.1 w = c.1.1.2 ∨
        blockCorner L c.1.1.1 w = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
          (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))),
    card_filter_levelBond_reads_le hgeom hϱ hsep _, fun r p hp h ↦ ?_⟩
  have hpx : p.1.1 = x := (Prod.ext_iff.1 hp).1
  have hc := blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero b hkK U Q hQ r p h
  rw [hpx] at hc
  exact mem_filter.2 ⟨mem_univ _, x, rfl, hc⟩

/-- **Two fine bonds read by one row of the print's line sums have corners within `4 d L + 2 d`**:
on a multiscale geometry of depth `k ≤ K` on the tower torus separated by `ϱ ≥ 4 d L`, for the
matrix `Q` of the print's line sums on the bonds of the levels, two nonzero entries `Q (r, p)` and
`Q (r', p')` in the rows of one bond of the levels have fine bonds whose cell corners are at layer
distance at most `4 d L + 2 d` (each fine bond is within `2 d L` of the anchor of the bond,
`sub_one_le_layer_and_layerDist_anchor_le`, and within `d` of its corner). -/
theorem layerDist_layerCorner_le_of_towerLevelLineSumMatrix_ne_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (r r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
    (p p' : ((ι → ZMod (towerSize L N K)) × ι) × κ) (hr : r.1 = r'.1) (h : Q r p ≠ 0)
    (h' : Q r' p' ≠ 0) :
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω p.1.1)
        (layerCorner L k Ω p'.1.1) ≤ 4 * Fintype.card ι * L + 2 * Fintype.card ι := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hjk : (r.1.1.1.1 : ℕ) ≤ k := Nat.le_of_lt_succ r.1.1.1.1.2
  have hc := blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero b hkK U Q hQ r p h
  have hc' := blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero b hkK U Q hQ r' p' h'
  rw [← hr] at hc'
  have hd1 := (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk r.1.2 hc).2
  have hd2 := (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk r.1.2 hc').2
  have hx := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block p.1.1
  have hx' := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block p'.1.1
  have t1 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' (layerCorner L k Ω p.1.1)
    p.1.1 (layerCorner L k Ω p'.1.1)
  have t2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' p.1.1
    (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
      else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)))
    (layerCorner L k Ω p'.1.1)
  have t3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0'
    (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
      else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)))
    p'.1.1 (layerCorner L k Ω p'.1.1)
  have c1 := layerDist_comm (k := k) (Ω := Ω) (G := SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) hL0' p.1.1
    (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
      else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)))
  have c2 := layerDist_comm (k := k) (Ω := Ω) (G := SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) hL0' p'.1.1 (layerCorner L k Ω p'.1.1)
  linarith

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- **The scale of an entry of a normalised line mass**: for `L > 0` and `0 < ℓ ≤ L^j`,
`√(W_j) L^j ℓ ≤ √a ℓ^{-d/2}`, `W_j = a (L^j)^{-d-4}` (`levelBondWeight`). -/
theorem sqrt_levelBondWeight_mul_pow_mul_le {d L j : ℕ} {a ℓ : ℝ} (hL : 0 < L) (hℓ : 0 < ℓ)
    (hℓj : ℓ ≤ (L : ℝ) ^ j) :
    √(levelBondWeight d L j a) * ((L : ℝ) ^ j * ℓ) ≤ √a * (√(ℓ ^ d))⁻¹ := by
  have hm : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 hL) j
  have hm4 : √(((L : ℝ) ^ j) ^ (d + 4)) = √(((L : ℝ) ^ j) ^ d) * ((L : ℝ) ^ j) ^ 2 := by
    rw [pow_add, Real.sqrt_mul (pow_nonneg hm.le _), show ((L : ℝ) ^ j) ^ 4 =
      (((L : ℝ) ^ j) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hsd : 0 < √(ℓ ^ d) := Real.sqrt_pos.2 (pow_pos hℓ _)
  have hmd : √(ℓ ^ d) ≤ √(((L : ℝ) ^ j) ^ d) := Real.sqrt_le_sqrt (pow_le_pow_left₀ hℓ.le hℓj _)
  rw [levelBondWeight, Real.sqrt_div' _ (pow_nonneg hm.le _), hm4]
  rw [show √a / (√(((L : ℝ) ^ j) ^ d) * ((L : ℝ) ^ j) ^ 2) * ((L : ℝ) ^ j * ℓ) =
      √a / √(((L : ℝ) ^ j) ^ d) * (ℓ / (L : ℝ) ^ j) by field_simp]
  calc √a / √(((L : ℝ) ^ j) ^ d) * (ℓ / (L : ℝ) ^ j)
      ≤ √a / √(((L : ℝ) ^ j) ^ d) * 1 := by
        gcongr
        exact (div_le_one hm).2 hℓj
    _ ≤ √a * (√(ℓ ^ d))⁻¹ := by
        rw [mul_one, div_eq_mul_inv]
        gcongr

attribute [local instance] instDecidableEqLevelBondRows in
/-- **An entry of the normalised line mass of the print's line sums**: for the matrix `Q` of the
print's line sums on the bonds of the levels of a depth `k ≤ K`, coordinates with
`∑_a b_a(z)² ≤ χ² ‖z‖²` and a row `r` of the bond `(j, y, μ)` whose coarse link has the support
bound `‖P_{K-j}(U) Y (c)‖ ≤ Λ L^{-d j} ∑_{pair} ‖Y‖` (`Λ ≥ 0`, the form of (146) of T. Bałaban,
CMP 98 (1985), 17), the entry of `Y = W^{1/2} Q S` at `(r, ((x, ν), a'))` has norm at most
`√(W_j) χ L^j Λ ‖b_{a'}‖ ℓ(x)` (`abs_toMatrix_towerBlockSumAverage_le_of_pair`). -/
theorem norm_towerLineMass_apply_le {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (a : ℝ) {χ Λ : ℝ} (hχ : 0 ≤ χ) (hΛ : 0 ≤ Λ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
    (hpair : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ‖(towerBlockSumAverageNormalized contourFamily U (K - r.1.1.1.1) Y
          ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)‖ ≤
        Λ * (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - r.1.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩))
    (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) :
    ‖(diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) r p‖ ≤
      √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) *
        (χ * (L : ℝ) ^ (r.1.1.1.1 : ℕ) * Λ * ‖b p.2‖) * layerScale L k Ω p.1.1 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hjK : (r.1.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ r.1.1.1.1.2).trans hkK
  have hE := (abs_toMatrix_towerBlockSumAverage_le_of_pair b U hjK hχ hΛ hb
    ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ hpair r.2 ⟨p.1.1, p.1.2⟩ p.2).1
  have hℓ : 0 < layerScale L k Ω p.1.1 := layerScale_pos (NeZero.pos L) p.1.1
  have hQrp : Q r p = ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)) := by
    subst hQ
    rfl
  rw [mul_diagonal, diagonal_mul, hQrp, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (pow_pos hL0 _), abs_of_pos hℓ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)) hℓ.le

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **A bond column of the normalised line mass of the print's line sums** (the form of
`blockNorm_lineMass_bond_le` at the print's line sums): for the matrix `Q` of the print's line sums
on the bonds of the levels of a depth `k ≤ K`, coordinates with `∑_a b_a(z)² ≤ χ² ‖z‖²` and a bond
`c` of the levels whose coarse link has the support bound
`‖P_{K-j}(U) Y (c)‖ ≤ Λ L^{-d j} ∑_{pair} ‖Y‖` (`Λ ≥ 0`, the form of (146) of T. Bałaban,
CMP 98 (1985), 17), the block of `Y = W^{1/2} Q S` between the rows of `c` and the single fine bond
`(x, ν)` has norm at most `√a χ Λ √(|κ| ∑_{a'} ‖b_{a'}‖²) ℓ(x)^{-d/2}`: its entries are at most
`√(W_j) χ L^j Λ ‖b_{a'}‖ ℓ(x)` (`norm_towerLineMass_apply_le`), nonzero only when `x` lies in the
two blocks of the bond, where `ℓ(x) ≤ L^j`, and `√(W_j) L^j ℓ(x) ≤ √a ℓ(x)^{-d/2}`
(`sqrt_levelBondWeight_mul_pow_mul_le`). -/
theorem blockNorm_towerLineMass_bond_le {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (a : ℝ) {χ Λ : ℝ} (hχ : 0 ≤ χ) (hΛ : 0 ≤ Λ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
    (hpair : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
          ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
        Λ * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩))
    (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    blockNorm (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (Sum.inr r.1 : ((ι → ZMod (towerSize L N K)) × ι) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
      (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (Sum.inl p.1 : ((ι → ZMod (towerSize L N K)) × ι) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ((layerScale L k Ω p.1.1 : ℝ) : ℂ)))
      (Sum.inr c) (Sum.inl (x, ν)) ≤
      √a * χ * Λ * √(Fintype.card κ * ∑ a', ‖b a'‖ ^ 2) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  set Y := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((layerScale L k Ω p.1.1 : ℝ) : ℂ)) with hYdef
  set B := √a * χ * Λ * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hχ) hΛ)
    (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hent : ∀ r p, r.1 = c → p.1 = (x, ν) → ‖Y r p‖ ≤ B * ‖b p.2‖ := by
    intro r p hr hp
    by_cases h0 : Q r p = 0
    · rw [hYdef, mul_diagonal, diagonal_mul, h0, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg hB0 (norm_nonneg _)
    · have hpx : p.1.1 = x := (Prod.ext_iff.1 hp).1
      subst hr
      have hE := norm_towerLineMass_apply_le b hkK U Q hQ a hχ hΛ hb r hpair p
      have hlay : layer k Ω p.1.1 ≤ r.1.1.1.1 := by
        rcases blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero b hkK U Q hQ r p h0
          with hc | hc
        · exact r.1.2.2.1 p.1.1 hc
        · exact r.1.2.2.2.1 p.1.1 hc
      rw [hpx] at hE hlay
      have hℓj : layerScale L k Ω x ≤ (L : ℝ) ^ (r.1.1.1.1 : ℕ) := pow_le_pow_right₀ hL1 hlay
      have hH := sqrt_levelBondWeight_mul_pow_mul_le (d := Fintype.card ι) (a := a)
        (NeZero.pos L) (layerScale_pos (NeZero.pos L) x) hℓj
      calc ‖Y r p‖
          ≤ √(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) *
              (χ * (L : ℝ) ^ (r.1.1.1.1 : ℕ) * Λ * ‖b p.2‖) * layerScale L k Ω x := hE
        _ = χ * Λ * ‖b p.2‖ * (√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) *
              ((L : ℝ) ^ (r.1.1.1.1 : ℕ) * layerScale L k Ω x)) := by ring
        _ ≤ χ * Λ * ‖b p.2‖ * (√a * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹) :=
            mul_le_mul_of_nonneg_left hH (mul_nonneg (mul_nonneg hχ hΛ) (norm_nonneg _))
        _ = B * ‖b p.2‖ := by rw [hB]; ring
  refine (Matrix.l2_blockNorm_le_sqrt_sum_sum_norm_sq _ _ _ _ _).trans ?_
  rw [sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single c (fun c' _ hc' ↦ by
      exact sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hc' (Sum.inr_injective h))
    (fun h ↦ absurd (mem_univ c) h)]
  calc √(∑ a, _) ≤ √(∑ _a : κ, B ^ 2 * ∑ a', ‖b a'‖ ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun a _ ↦ ?_)
    _ = √a * χ * Λ * √(Fintype.card κ * ∑ a', ‖b a'‖ ^ 2) *
          (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm (Fintype.card κ : ℝ) (B ^ 2),
          mul_assoc, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0, hB]
        ring
  split_ifs with hca
  · rw [sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single (x, ν) (fun q _ hq ↦ by
        exact sum_eq_zero fun a' _ ↦ ite_eq_right fun h ↦ hq (Sum.inl_injective h))
      (fun h ↦ absurd (mem_univ _) h), mul_sum]
    refine sum_le_sum fun a' _ ↦ ?_
    split_ifs with hxa
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hent (c, a) ((x, ν), a') rfl rfl) 2
    · exact mul_nonneg (sq_nonneg B) (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg B) (sum_nonneg fun a' _ ↦ sq_nonneg _)

/-- **The two blocks of a bond of the levels have `2 (L^j)^d` sites**: if `L^j` divides the side
and `y` is a block corner of the level `j`, the sites in the block of `y` or of `y + L^j e_μ`
number at most `2 (L^j)^d` (`card_filter_blockCorner_eq`). -/
theorem card_filter_blockCorner_eq_or_eq_add_le {n : ℕ} [NeZero n] {L j : ℕ} (hL : 0 < L)
    (hLn : L ^ j ∣ n) {y : ι → ZMod n} (hy : blockCorner L j y = y) (μ : ι) :
    (univ.filter fun x : ι → ZMod n ↦ blockCorner L j x = y ∨
      blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)).card ≤
      2 * (L ^ j) ^ Fintype.card ι := by
  have hy' : blockCorner L j (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
    rw [blockCorner_add_pow_smul_single hL hLn, hy]
  have h1 := card_filter_blockCorner_eq hL hLn y
  have h2 := card_filter_blockCorner_eq hL hLn (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))
  rw [hy] at h1
  rw [hy'] at h2
  rw [filter_or, two_mul]
  exact (card_union_le _ _).trans (le_of_eq (by rw [h1, h2]))

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **A cell block of the normalised line mass of the print's line sums** (the form of
`blockNorm_lineMass_le` at the print's line sums): for the matrix `Q` of the print's line sums on
the bonds of the levels of a depth `k ≤ K`, a coupling `a ≥ 0`, coordinates with
`∑_a b_a(z)² ≤ χ² ‖z‖²` and a bond `c` of the levels whose coarse link has the support bound
`‖P_{K-j}(U) Y (c)‖ ≤ Λ L^{-d j} ∑_{pair} ‖Y‖` (`Λ ≥ 0`, the form of (146) of T. Bałaban,
CMP 98 (1985), 17), the block of `Y = W^{1/2} Q S` between the rows of `c` and the fine bonds
based in the cell of a corner `z` has norm at most `χ Λ √(2 d |κ| a ∑_{a'} ‖b_{a'}‖²)`: the
entries are at most `√(W_j) χ L^{2j} Λ ‖b_{a'}‖` (`norm_towerLineMass_apply_le`, `ℓ ≤ L^j` on the
two blocks of the bond), vanish off those blocks, which have at most `2 (L^j)^d` sites
(`card_filter_blockCorner_eq_or_eq_add_le`), and `W_j (L^j)^{d+4} = a`. -/
theorem blockNorm_towerLineMass_cell_le {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    {a : ℝ} (ha : 0 ≤ a) {χ Λ : ℝ} (hχ : 0 ≤ χ) (hΛ : 0 ≤ Λ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
    (hpair : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
          ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
        Λ * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩))
    (z : ι → ZMod (towerSize L N K)) :
    blockNorm (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod (towerSize L N K)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
      (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω p.1.1) : (ι → ZMod (towerSize L N K)) ⊕
          LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ((layerScale L k Ω p.1.1 : ℝ) : ℂ)))
      (Sum.inr c) (Sum.inl z) ≤
      χ * Λ * √(2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2) := by
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hjK : (c.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ c.1.1.1.2).trans hkK
  have hLn : L ^ (c.1.1.1 : ℕ) ∣ towerSize L N K :=
    (pow_dvd_pow L hjK).trans ⟨N, towerSize_eq K⟩
  have hm0 : ((L : ℝ) ^ (c.1.1.1 : ℕ)) ≠ 0 := (pow_pos (Nat.cast_pos.2 hL0) _).ne'
  set Y := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((layerScale L k Ω p.1.1 : ℝ) : ℂ)) with hYdef
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = √(levelBondWeight (Fintype.card ι) L c.1.1.1 a) * χ *
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 * Λ := ⟨_, rfl⟩
  have hW0 : 0 ≤ levelBondWeight (Fintype.card ι) L c.1.1.1 a := by
    unfold levelBondWeight
    positivity
  have hent : ∀ (i : κ) (p : ((ι → ZMod (towerSize L N K)) × ι) × κ),
      ‖Y (c, i) p‖ ^ 2 ≤ C ^ 2 * ‖b p.2‖ ^ 2 ∧
      (Y (c, i) p ≠ 0 → blockCorner L c.1.1.1 p.1.1 = c.1.1.2 ∨
        blockCorner L c.1.1.1 p.1.1 = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
          (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) := by
    intro i p
    by_cases h0 : Q (c, i) p = 0
    · have hY0 : Y (c, i) p = 0 := by
        rw [hYdef, mul_diagonal, diagonal_mul, h0, mul_zero, zero_mul]
      refine ⟨?_, fun h ↦ absurd hY0 h⟩
      rw [hY0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · have hpatch := blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero b hkK U Q hQ
        (c, i) p h0
      refine ⟨?_, fun _ ↦ hpatch⟩
      have hE := norm_towerLineMass_apply_le b hkK U Q hQ a hχ hΛ hb (c, i) hpair p
      have hlay : layer k Ω p.1.1 ≤ c.1.1.1 := by
        rcases hpatch with hc | hc
        · exact c.2.2.1 p.1.1 hc
        · exact c.2.2.2.1 p.1.1 hc
      have hℓj : layerScale L k Ω p.1.1 ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := pow_le_pow_right₀ hL1 hlay
      have hnn : 0 ≤ √(levelBondWeight (Fintype.card ι) L c.1.1.1 a) *
          (χ * (L : ℝ) ^ (c.1.1.1 : ℕ) * Λ * ‖b p.2‖) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hχ
          (pow_nonneg (Nat.cast_nonneg L) _)) hΛ) (norm_nonneg _))
      have h1 : ‖Y (c, i) p‖ ≤ C * ‖b p.2‖ := by
        refine hE.trans ?_
        rw [hC]
        calc √(levelBondWeight (Fintype.card ι) L c.1.1.1 a) *
              (χ * (L : ℝ) ^ (c.1.1.1 : ℕ) * Λ * ‖b p.2‖) * layerScale L k Ω p.1.1
            ≤ √(levelBondWeight (Fintype.card ι) L c.1.1.1 a) *
              (χ * (L : ℝ) ^ (c.1.1.1 : ℕ) * Λ * ‖b p.2‖) * (L : ℝ) ^ (c.1.1.1 : ℕ) :=
              mul_le_mul_of_nonneg_left hℓj hnn
          _ = √(levelBondWeight (Fintype.card ι) L c.1.1.1 a) * χ *
              ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 * Λ * ‖b p.2‖ := by ring
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  set S := univ.filter fun x : ι → ZMod (towerSize L N K) ↦ blockCorner L c.1.1.1 x = c.1.1.2 ∨
    blockCorner L c.1.1.1 x = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
      (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K)) with hS
  have hcard : (S.card : ℝ) ≤ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by
    have h := card_filter_blockCorner_eq_or_eq_add_le hL0 hLn c.2.1 c.1.2
    exact_mod_cast h
  have hrow : ∀ i : κ, ∑ p, ‖Y (c, i) p‖ ^ 2 ≤
      C ^ 2 * (2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * Fintype.card ι *
        ∑ a', ‖b a'‖ ^ 2) := by
    intro i
    have hsub : ∑ p, ‖Y (c, i) p‖ ^ 2 =
        ∑ p ∈ (S ×ˢ (univ : Finset ι)) ×ˢ (univ : Finset κ), ‖Y (c, i) p‖ ^ 2 := by
      refine (sum_subset (subset_univ _) fun p _ hp ↦ ?_).symm
      have hY : Y (c, i) p = 0 := by
        by_contra hne
        exact hp (mem_product.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (hent i p).2 hne⟩,
          mem_univ _⟩, mem_univ _⟩)
      rw [hY, norm_zero, zero_pow two_ne_zero]
    rw [hsub, sum_product, sum_product]
    calc _ ≤ ∑ x ∈ S, ∑ _ν : ι, ∑ i' : κ, C ^ 2 * ‖b i'‖ ^ 2 :=
          sum_le_sum fun x _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun i' _ ↦ (hent i ((x, ν), i')).1
      _ = (S.card : ℝ) * (Fintype.card ι * (C ^ 2 * ∑ i', ‖b i'‖ ^ 2)) := by
          simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
            (Fintype.card ι * (C ^ 2 * ∑ i', ‖b i'‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (sq_nonneg C) (sum_nonneg fun _ _ ↦ sq_nonneg _)))
      _ = C ^ 2 * (2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * Fintype.card ι *
            ∑ a', ‖b a'‖ ^ 2) := by ring
  have hC2 : C ^ 2 = levelBondWeight (Fintype.card ι) L c.1.1.1 a * χ ^ 2 *
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 * Λ ^ 2 := by
    rw [hC, show (√(levelBondWeight (Fintype.card ι) L c.1.1.1 a) * χ *
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 * Λ) ^ 2 =
        √(levelBondWeight (Fintype.card ι) L c.1.1.1 a) ^ 2 * χ ^ 2 *
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 * Λ ^ 2 by ring, Real.sq_sqrt hW0]
  have hW : levelBondWeight (Fintype.card ι) L c.1.1.1 a * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 *
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι = a := by
    rw [levelBondWeight, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hm0)]
    ring
  have key : (Fintype.card κ : ℝ) * (C ^ 2 * (2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
      Fintype.card ι * ∑ a', ‖b a'‖ ^ 2)) =
      (χ * Λ) ^ 2 * (2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2) := by
    calc (Fintype.card κ : ℝ) * (C ^ 2 * (2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          Fintype.card ι * ∑ a', ‖b a'‖ ^ 2))
        = (χ * Λ) ^ 2 * (2 * Fintype.card ι * Fintype.card κ *
          (levelBondWeight (Fintype.card ι) L c.1.1.1 a * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 *
            ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι) * ∑ a', ‖b a'‖ ^ 2) := by
          rw [hC2]
          ring
      _ = (χ * Λ) ^ 2 * (2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2) := by
          rw [hW]
  refine (Matrix.l2_blockNorm_le_sqrt_sum_sum_norm_sq _ _ _ _ _).trans ?_
  rw [sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single c (fun c' _ hc' ↦ by
      exact sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hc' (Sum.inr_injective h))
    (fun h ↦ absurd (mem_univ c) h)]
  calc √(∑ i, _) ≤ √(∑ _i : κ, C ^ 2 * (2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          Fintype.card ι * ∑ a', ‖b a'‖ ^ 2)) :=
        Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
    _ = χ * Λ * √(2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul, key, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hχ hΛ)]
  split_ifs with hci
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _).trans (hrow i)
  · exact mul_nonneg (sq_nonneg C) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)) (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **The support bound of the row of every bond of the levels** (of the form of (146) of T.
Bałaban, CMP 98 (1985), 17, and WEAKER than it as
`exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer` is, whose radius `r` is
the one here; no printed counterpart at the bonds of the levels): for `L ≥ 3`, on every tower with
the volume hypotheses of that theorem, for every geometry of depth `k ≤ K` whose domains are nested
and separated by `ϱ ≥ ((d + 1) (3 s + 5 L + 2) + 1) L`, every field `U` with `‖U(∂p) - 1‖ ≤ ε₁
ℓ(p)⁻²` on every plaquette, the smallness conditions of that theorem at `ε₀ = L² ε₁`, and `E` as
there, the row of every bond `(j, y, μ)` of the levels obeys `‖P_{K-j}(U) Y (c)‖ ≤ (1 + 3 E) L^{-d
j} ∑_{pair} ‖Y‖`, `c` the coarse link of `y` along `μ`: that theorem at the geometry with every
domain the torus and depth `j`, where the corner of `c` has layer `j` and scale `L^j`, and the
plaquette bound near the bond from `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₁) ≤ 1 / 3 →
    2 * ((L : ℝ) ^ 2 * ε₁) < stepCompareRadius ι A L →
    8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₁) < r →
    ∀ {E : ℝ}, stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) *
          ((L : ℝ) ^ 2 * ε₁) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A),
      ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
          ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
        (1 + 3 * E) * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω ϱ hΩ hsep s hs hsN hϱ U ε₁ hε₁ hU hC hρ hεr E hE hdE c Y ↦
    ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hjK : (c.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ c.1.1.1.2).trans hkK
  have hKj : K - (K - (c.1.1.1 : ℕ)) = c.1.1.1 := Nat.sub_sub_self hjK
  have hm0 : ((L : ℝ) ^ (c.1.1.1 : ℕ)) ≠ 0 := (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne'
  have hls : ∀ x : ι → ZMod (towerSize L N K), layerScale L c.1.1.1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) x = (L : ℝ) ^ (c.1.1.1 : ℕ) :=
    fun x ↦ by rw [layerScale, layer_const_univ]
  have hcorner : towerCorner L N K (K - c.1.1.1) (towerIndex L N K (K - c.1.1.1) c.1.1.2) =
      c.1.1.2 :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K _) (by rw [hKj]; exact c.2.1)
  have hR0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  have h := (H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U
    (ε₀ := (L : ℝ) ^ 2 * ε₁) (mul_nonneg (sq_nonneg _) hε₁) hC hρ hεr hs hsN hE hdE
    (Nat.sub_le K _) ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩
    (by simp only [layer_const_univ, le_refl])
    (fun p hp ↦ by
      have hp' : torusDist p.site c.1.1.2 ≤
          ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
        simpa only [hls, hcorner] using hp
      rw [hls]
      exact norm_plaquetteHolonomy_sub_one_le_of_isLevelBond hΩ hsep hL1 hR0 hϱ hε₁ hU c.2 p
        hp')).1 Y
  rw [hKj, hls, div_self hm0, mul_one] at h
  exact h

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The row-to-cell bound of the line mass of the print's line sums** (the premise on `S Qᴴ W Q S`
of the endpoint reductions at the matrix `Q` of the print's line sums: the carrier's block-sum
averages `Q^B_{K-j}(U)`, a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389, (3.15); the form
of `norm_euclideanField_scale_lineMass_scale_mulVec_le`, proved there for the covariant model; an
intermediate of this route with no printed counterpart; the hypothesis on the field is the plaquette
bound `ε₁ ℓ(p)⁻²`, the plaquette form of CMP 99 (3.35) of this route): for `L ≥ 3` and coordinates
with `∑_a b_a(z)² ≤ χ² ‖z‖²` there is `r > 0`, bound after `L` and the colour algebra (that of
`exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond`), such that on every tower with
its volume hypotheses, for every multiscale geometry of depth `k ≤ K` separated by `ϱ ≥ ((d + 1) (3
s + 5 L + 2) + 1) L`, every field `U` with `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` on every plaquette and the
smallness conditions of that theorem, every coupling `a ≥ 0` and rate `μ ≥ 0`, the row of `S Qᴴ W Q
S` at a fine bond `(x, ν)` maps a `1`-form `w` to a colour vector of norm at most `4 d β₁ β₂ e^{μ (4
d L + 2 d)} ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`, `β₁ = √a χ (1 + 3 E) √(|κ| B₂)`, `β₂ = χ (1 + 3
E) √(2 d |κ| a B₂)`, `B₂ = ∑_a ‖b_a‖²`: `norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows`
with the four local facts of the print's rows. -/
theorem exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {χ : ℝ} (hχ : 0 ≤ χ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {ϱ : ℝ},
    IsMultiscaleGeometry L k Ω →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₁) ≤ 1 / 3 →
    2 * ((L : ℝ) ^ 2 * ε₁) < stepCompareRadius ι A L →
    8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₁) < r →
    ∀ {E : ℝ}, stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) *
          ((L : ℝ) ^ 2 * ε₁) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
    Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ {a : ℝ}, 0 ≤ a → ∀ {μ : ℝ}, 0 ≤ μ →
    ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          (layerScale L k Ω p.1.1 : ℂ)) *
          (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
          diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω p.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        ((4 * Fintype.card ι : ℕ) : ℝ) *
          (√a * χ * (1 + 3 * E) * √(Fintype.card κ * ∑ a', ‖b a'‖ ^ 2)) *
          (χ * (1 + 3 * E) * √(2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2)) *
          Real.exp (μ * (4 * Fintype.card ι * L + 2 * Fintype.card ι)) *
          (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
            √(∑ p ∈ univ.filter (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              layerCorner L k Ω p.1.1 = z), ‖w p‖ ^ 2) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω ϱ hgeom hsep s hs hsN hϱ U ε₁ hε₁ hU hC hρ hεr E hE hdE
    Q hQ a ha μ hμ w x ν ↦ ?_⟩
  have hrow := H N K hN hkK Ω hgeom.nested hsep hs hsN hϱ U hε₁ hU hC hρ hεr hE hdE
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity))
      (mul_nonneg (sq_nonneg _) hε₁)) (by positivity)) hE
  have hΛ : 0 ≤ 1 + 3 * E := by linarith
  have hϱ4 : 4 * Fintype.card ι * L ≤ ϱ := by
    have hs' : (2 * Fintype.card ι + 3 : ℝ) ≤ s := by exact_mod_cast hs
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h2 : (3 * s + 5 * L + 2 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
    have h1 : (4 * Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 := by
      linarith
    calc (4 * Fintype.card ι * L : ℝ) = (4 * Fintype.card ι : ℝ) * L := rfl
      _ ≤ (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L :=
          mul_le_mul_of_nonneg_right h1 hL0
      _ ≤ ϱ := hϱ
  exact norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows Q (4 * Fintype.card ι) ha
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hχ) hΛ) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg hχ hΛ) (Real.sqrt_nonneg _)) hμ
    (fun x ν ↦ exists_card_le_and_mem_of_towerLevelLineSumMatrix_ne_zero b hkK hgeom hϱ4 hsep U Q
      hQ x ν)
    (fun c x ν ↦ blockNorm_towerLineMass_bond_le b hkK U Q hQ a hχ hΛ hb c (hrow c) x ν)
    (fun c z ↦ blockNorm_towerLineMass_cell_le b hkK U Q hQ ha hχ hΛ hb c (hrow c) z)
    (fun r p r' p' hr' h h' ↦ layerDist_layerCorner_le_of_towerLevelLineSumMatrix_ne_zero b hkK
      hgeom hϱ4 hsep U Q hQ r r' p p' hr' h h') w x ν

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The premises of `exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le` hold
jointly** (with those of `exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer`
inside them): on every tower of side `N ≥ 4 d + 8`, at the flat field `U = 1`, `ε₁ = 0`, `E = 0`,
the geometry `Ω` with every domain the torus at depth `0`, `s = 2 d + 3` and
`ϱ = ((d + 1) (3 s + 5 L + 2) + 1) L`, for every depth `K`, coupling `a ≥ 0` and rate `μ ≥ 0`, its
conclusion holds at the matrix of the print's line sums.
Exercises: (i) PREMISE SATISFIABILITY only: every premise of that theorem holds at one instance
together; nothing is claimed about the conclusion beyond the theorem. The regime-dependent
premises (the plaquette bound `ε₁ ℓ(p)⁻²` and the smallness conditions on `ε₁`, `E`) hold here at
`ε₁ = 0`; at a curved field they are the frame's, not compiled here. -/
theorem exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_flat {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {χ : ℝ} (hχ : 0 ≤ χ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) (N : ℕ) [NeZero N]
    (hN : 4 * Fintype.card ι + 8 ≤ N) (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (hΩ : Ω = fun _ ↦ univ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L 0 Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily (fun _ ↦ (1 : unitary A)) (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    {a : ℝ} (ha : 0 ≤ a) {μ : ℝ} (hμ : 0 ≤ μ)
    (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    ‖euclideanField ((diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (layerScale L 0 Ω p.1.1 : ℂ)) *
        (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L 0 Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
        diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          (layerScale L 0 Ω p.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
      ((4 * Fintype.card ι : ℕ) : ℝ) *
        (√a * χ * (1 + 3 * 0) * √(Fintype.card κ * ∑ a', ‖b a'‖ ^ 2)) *
        (χ * (1 + 3 * 0) * √(2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2)) *
        Real.exp (μ * (4 * Fintype.card ι * L + 2 * Fintype.card ι)) *
        (√(layerScale L 0 Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) 0 Ω
              (layerCorner L 0 Ω x) z)) *
          √(∑ p ∈ univ.filter (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            layerCorner L 0 Ω p.1.1 = z), ‖w p‖ ^ 2) := by
  subst hΩ
  obtain ⟨r, hr, H⟩ :=
    exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le (ι := ι) hL b hχ hb
  have hL1 : 1 ≤ L := by omega
  have hNL : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by
    nlinarith [Nat.mul_le_mul_left L hN]
  exact H N K hNL (Nat.zero_le K) (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
    (isMultiscaleGeometry_const_univ hL1 (by rw [pow_zero]; exact one_dvd _))
    (fun j _ hjk ↦ absurd hjk (Nat.not_lt_zero j)) (s := 2 * Fintype.card ι + 3) le_rfl
    (by omega) le_rfl (fun _ ↦ (1 : unitary A)) le_rfl
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (by norm_num)
    (by simpa using stepCompareRadius_pos (ι := ι) (A := A) L) (by simpa using hr) (E := 0)
    (by simp) (by simp) Q hQ ha hμ w x ν

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.abs_toMatrix_towerBlockSumAverage_le_of_pair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.abs_toMatrix_towerBlockSumAverage_le_of_pair

/-- info:
'Matrix.l2_blockNorm_le_sqrt_sum_sum_norm_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.l2_blockNorm_le_sqrt_sum_sum_norm_sq

/-- info:
'LatticeGauge.Multiscale.toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_pair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.toMatrix_towerBlockSumAverage_apply_eq_zero_of_not_pair

/-- info:
'LatticeGauge.Multiscale.blockCorner_eq_or_eq_add_of_towerLevelLineSum_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockCorner_eq_or_eq_add_of_towerLevelLineSum_ne_zero

/-- info:
'LatticeGauge.Multiscale.blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero

/-- info:
'LatticeGauge.Multiscale.exists_card_le_and_mem_of_towerLevelLineSumMatrix_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_card_le_and_mem_of_towerLevelLineSumMatrix_ne_zero

/-- info:
'LatticeGauge.Multiscale.layerDist_layerCorner_le_of_towerLevelLineSumMatrix_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layerDist_layerCorner_le_of_towerLevelLineSumMatrix_ne_zero

/-- info:
'LatticeGauge.Multiscale.sqrt_levelBondWeight_mul_pow_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_levelBondWeight_mul_pow_mul_le

/-- info:
'LatticeGauge.Multiscale.norm_towerLineMass_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_towerLineMass_apply_le

/-- info:
'LatticeGauge.Multiscale.blockNorm_towerLineMass_bond_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_towerLineMass_bond_le

/-- info:
'LatticeGauge.Multiscale.card_filter_blockCorner_eq_or_eq_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.card_filter_blockCorner_eq_or_eq_add_le

/-- info:
'LatticeGauge.Multiscale.blockNorm_towerLineMass_cell_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockNorm_towerLineMass_cell_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_flat
