/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryGauge
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.LieExpMeanDet
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.SeriesLogLipschitz
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanThreshold
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OperatorNorm

/-!
# The unique group mean of a family of small diameter

`YM3/YM3_main.tex` (upstream `5d883a6`), Proposition I-3-28 (L907–956, proof L1562–1691), the
clause on `G = SU(n)`: "If `V_i ∈ G` for every `i`, then `Y_* ∈ i𝔤` and `av(𝐕) ∈ G`; in this case
it is the only mean in `G` satisfying (I-3-23), without the additional `1/10` condition. We denote
this mean also by `Av(𝐕)`" (L940–946), at `#n ≤ 3` (the source's `n = 2`):

* `hasUniqueGroupMean_of_norm_mul_inv_sub_one_le`: a nonempty family of `SU(n)` of diameter
  `d(𝐕) = max_{i,j} |V_i V_j⁻¹ - 1| ≤ d ≤ 1/40` (I-3-26) has exactly one group mean
  (`HasUniqueGroupMean`, the set `𝖤_n` of lem:unique-group-mean), it is the carrier's mean
  `lieExpMean ⊤` (the source's `av`), and `|V_i Av(𝐕)⁻¹ - 1| ≤ 4d` (I-3-31). Existence: the mean
  `lieExpMean ⊤` is unitary (`NormedSpace.lieExpMean_top_mem_unitary`) of determinant one
  (`Matrix.det_lieExpMean_top_eq_one`, `#n ≤ 3`). Uniqueness without the `1/10` condition
  (L1657–1667): for an admissible mean `V'` in `G`, `U_i = V_i V'⁻¹` are unitaries within `1` of
  `1`, `|U_i - U_1| ≤ d`, so the unitary logarithm estimate of I-3-15
  (`CStarRing.norm_seriesLog_sub_seriesLog_le_two_mul`) and `∑ log U_i = 0` give
  `|log U_1| ≤ 2d`, `|U_1 - 1| ≤ e^{2d} - 1 < 1/10`, and the local uniqueness
  (`NormedSpace.eq_lieExpMean_top_of_sum_seriesLog_eq_zero`) applies.
* `coe_groupMean_eq_lieExpMean_top_of_le`: `Av(𝐕) = av(𝐕)` on families of diameter at most
  `1/40` (I-3-48, L985–986: "on families of diameter at most `1/40` it equals `av`"), WITHOUT the
  `1/10` premise of `coe_groupMean_eq_lieExpMean_top` (the uniqueness owed there, Divergences row
  YM3-HIST-CONSTANTS, is proved here).

Lemma I-3-37 (L990–1001), its mean assertion, at `d = #ι ≤ 3`, `#n ≤ 3`:

* `norm_blockContours_mul_inv_sub_one_le`: if the plaquettes with all corners in the block of `x`
  are within `ω` of `1`, the contour family `{U(Γ) : Γ ∈ 𝒢(y, x)}` (`blockContours`) has diameter
  at most `C(d, 2) (L/2)² ω` (the area of the rearrangement,
  `norm_pathHolonomy_sub_le_of_contourFamily_area`);
* `hasUniqueGroupMean_blockContours_of_isPlaquetteBoundOver`: for `0 ≤ ω ≤ ω_M = 1/(200 L²)` the
  family has diameter at most `1/160` (I-3-38; the area gives `3/800`), has exactly one group
  mean `U(y, x)` (`contourVariable`), and `|U(Γ) U(y, x)⁻¹ - 1| ≤ 1/40` (I-3-40). The hypothesis
  reads only the block of `x`;
* `hasUniqueGroupMean_blockContours_of_mem_doubleBlockSmallSetOf`: **Lemma I-3-37's mean
  assertion** as printed: for `0 < ω ≤ ω_M`, `U ∈ S_c(ω)` (operator norm,
  `doubleBlockSmallSetOf … ‖·‖`), `y ∈ {c₋, c₊}` and `x ∈ B(y)`.
-/

@[expose] public section

open Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section Mean

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- **Proposition I-3-28 on `G = SU(n)`, `#n ≤ 3`** (YM3_main.tex L940–946, proof L1648–1667): a
nonempty family of `SU(n)` with `‖V_i V_j⁻¹ - 1‖ ≤ d ≤ 1/40` for all `i, j` has exactly one group
mean (I-3-23, no `1/10` condition), the carrier's mean `lieExpMean ⊤`, within `4d` of every member
(I-3-31). -/
theorem hasUniqueGroupMean_of_norm_mul_inv_sub_one_le [Nonempty n] [Nonempty κ]
    (hn : Fintype.card n < 4) {V : κ → Matrix.specialUnitaryGroup n ℂ} {d : ℝ} (hd : d ≤ 1 / 40)
    (hV : ∀ i j, ‖((V i * (V j)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ d) :
    HasUniqueGroupMean V ∧
      (groupMean V : Matrix n n ℂ) =
        lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) (fun i ↦ (V i : Matrix n n ℂ)) ∧
      ∀ i, ‖((V i * (groupMean V)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        4 * d := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  set av : Matrix n n ℂ :=
    lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) (fun i ↦ (V i : Matrix n n ℂ)) with hav
  let toU : Matrix.specialUnitaryGroup n ℂ → (Matrix n n ℂ)ˣ :=
    fun g ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g)
  have hmul (g g' : Matrix.specialUnitaryGroup n ℂ) :
      (toU g : Matrix n n ℂ) * (((toU g')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        ((g * g'⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
    rw [Submonoid.coe_mul]
    rfl
  let Vu : κ → (Matrix n n ℂ)ˣ := fun i ↦ toU (V i)
  have hVu (i j : κ) :
      ‖(Vu i : Matrix n n ℂ) * (((Vu j)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ d := by
    rw [hmul]
    exact hV i j
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hV j₀ j₀)
  -- the existence: `av` is a unit, within `4d` of every member, of logarithmic sum zero
  obtain ⟨u, hu, hu4, husum⟩ := exists_units_lieExpMean_top Vu j₀ hd fun j ↦ hVu j j₀
  have hunit : av ∈ unitary (Matrix n n ℂ) := by
    refine lieExpMean_top_mem_unitary
      (fun i ↦ (⟨(V i : Matrix n n ℂ), (V i).2.1⟩ : unitary (Matrix n n ℂ))) j₀ fun j ↦ ?_
    have h := (hVu j j₀).trans hd
    rwa [hmul] at h
  have hdet : av.det = 1 :=
    Matrix.det_lieExpMean_top_eq_one Vu j₀ (fun j ↦ (hVu j j₀).trans hd)
      (fun j ↦ (V j).2.2) hn
  let W₀ : Matrix.specialUnitaryGroup n ℂ :=
    ⟨av, Matrix.mem_specialUnitaryGroup_iff.2 ⟨hunit, hdet⟩⟩
  have huinv : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star av := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hu]
    exact Unitary.mul_star_self_of_mem hunit
  have hcoe (i : κ) : ((V i * W₀⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      (Vu i : Matrix n n ℂ) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [huinv, Submonoid.coe_mul]
    rfl
  have hW₀ : IsGroupMean V W₀ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hcoe]
      exact (hu4 i).trans_lt (by linarith)
    · simp_rw [hcoe]
      exact husum
  -- the uniqueness without the `1/10` condition
  have huniq : ∀ W, IsGroupMean V W → W = W₀ := by
    intro W hW
    let U : κ → Matrix n n ℂ := fun i ↦ ((V i * W⁻¹ : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ)
    have hUu (i : κ) : U i ∈ unitary (Matrix n n ℂ) := (V i * W⁻¹).2.1
    have hU1 (i : κ) : ‖U i - 1‖ < 1 := hW.1 i
    have hUd (i : κ) : ‖U i - U j₀‖ ≤ d := by
      have he : U i - U j₀ =
          (((V i * (V j₀)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1) * U j₀ := by
        have hg : V i * W⁻¹ = (V i * (V j₀)⁻¹) * (V j₀ * W⁻¹) := by group
        simp only [U, sub_mul, one_mul]
        rw [← Submonoid.coe_mul, ← hg]
      rw [he]
      have h := CStarRing.norm_mul_coe_unitary
        (((V i * (V j₀)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1)
        (⟨U j₀, hUu j₀⟩ : unitary (Matrix n n ℂ))
      rw [h]
      exact hV i j₀
    have hlog (i : κ) : ‖seriesLog ℂ (U j₀) - seriesLog ℂ (U i)‖ ≤ 2 * d := by
      have h := CStarRing.norm_seriesLog_sub_seriesLog_le_two_mul (hUu j₀) (hUu i) (hU1 j₀)
        (hU1 i)
      rw [norm_sub_rev (U j₀)] at h
      exact h.trans (by linarith [hUd i])
    have hsum : ∑ i, seriesLog ℂ (U i) = 0 := hW.2
    have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have hlog0 : ‖seriesLog ℂ (U j₀)‖ ≤ 2 * d := by
      have he : (Fintype.card κ : ℂ) • seriesLog ℂ (U j₀) =
          ∑ i, (seriesLog ℂ (U j₀) - seriesLog ℂ (U i)) := by
        rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ,
          Nat.cast_smul_eq_nsmul]
      have h1 : ‖∑ i, (seriesLog ℂ (U j₀) - seriesLog ℂ (U i))‖ ≤ Fintype.card κ * (2 * d) := by
        refine (norm_sum_le _ _).trans ?_
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i _ ↦ hlog i
      rw [← he, norm_smul, Complex.norm_natCast] at h1
      exact le_of_mul_le_mul_left h1 hcard
    have hU0 : ‖U j₀ - 1‖ ≤ 1 / 10 := by
      have h := norm_exp_sub_one_le (𝔸 := Matrix n n ℂ) (seriesLog ℂ (U j₀))
      rw [exp_seriesLog (hU1 j₀)] at h
      have h2 : Real.exp (2 * d) ≤ 1 + 1 / 10 := by
        have h3 : Real.exp (1 / 20) ≤ 1 / (1 - 1 / 20) :=
          Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
        have h4 : Real.exp (2 * d) ≤ Real.exp (1 / 20) := Real.exp_le_exp.2 (by linarith)
        linarith [show (1 : ℝ) / (1 - 1 / 20) ≤ 1 + 1 / 10 by norm_num]
      have h5 : Real.exp ‖seriesLog ℂ (U j₀)‖ ≤ Real.exp (2 * d) := Real.exp_le_exp.2 hlog0
      linarith
    have hWav : (W : Matrix n n ℂ) = av := by
      have h := eq_lieExpMean_top_of_sum_seriesLog_eq_zero Vu
        (fun i j ↦ (hVu i j).trans hd) (toU W) j₀
        hU0 hsum
      exact h
    exact Subtype.ext hWav
  have hUnique : HasUniqueGroupMean V := ⟨W₀, hW₀, huniq⟩
  have hmean : groupMean V = W₀ := huniq _ (isGroupMean_groupMean hUnique)
  refine ⟨hUnique, by rw [hmean], fun i ↦ ?_⟩
  rw [hmean, hcoe]
  exact hu4 i

/-- **`Av(𝐕) = av(𝐕)` on families of diameter at most `1/40`** (YM3_main.tex I-3-48, L985–986), for
`#n ≤ 3`: `coe_groupMean_eq_lieExpMean_top` without its `1/10` premise. -/
theorem coe_groupMean_eq_lieExpMean_top_of_le [Nonempty n] [Nonempty κ] (hn : Fintype.card n < 4)
    {V : κ → Matrix.specialUnitaryGroup n ℂ}
    (hd : ∀ i j, ‖((V i * (V j)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      1 / 40) :
    (groupMean V : Matrix n n ℂ) =
      lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) (fun i ↦ (V i : Matrix n n ℂ)) :=
  (hasUniqueGroupMean_of_norm_mul_inv_sub_one_le hn le_rfl hd).2.1

end Mean

section Contour

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The contour family of a flat block has small diameter** (YM3 I-3-38 by the area): if the
plaquettes with all corners in the block of `x` are within `ω ≥ 0` of `1`, any two contour
transports `U(Γ)`, `U(Γ')`, `Γ, Γ' ∈ 𝒢(y, x)`, satisfy `|U(Γ) U(Γ')⁻¹ - 1| ≤ C(d, 2) (L/2)² ω`. -/
theorem norm_blockContours_mul_inv_sub_one_le
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ} {ω : ℝ} (hω : 0 ≤ ω)
    {x : ι → ZMod (L * N)}
    (hW : IsPlaquetteBoundOver L N {torusBlockIndex L N x} ω (toUnitaryField W))
    (Γ Γ' : contourFamily (torusBlockOffset L N x)) :
    ‖((blockContours L N W x Γ * (blockContours L N W x Γ')⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      (((Fintype.card ι).choose 2 * (L / 2) ^ 2 : ℕ) : ℝ) * ω := by
  have h := norm_pathHolonomy_sub_le_of_contourFamily_area hW hω (Set.mem_singleton _)
    (torusBlockOffset_mem_blockOffsets x) Γ.2 Γ'.2
  simp only [pathHolonomy_toUnitaryField, Matrix.specialUnitaryGroup.coe_toUnitary] at h
  have he : ((blockContours L N W x Γ * (blockContours L N W x Γ')⁻¹ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1 =
      ((blockContours L N W x Γ : Matrix n n ℂ) - blockContours L N W x Γ') *
        ((blockContours L N W x Γ')⁻¹ : Matrix.specialUnitaryGroup n ℂ) := by
    rw [sub_mul, ← Submonoid.coe_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  rw [he]
  have hu := CStarRing.norm_mul_coe_unitary
    ((blockContours L N W x Γ : Matrix n n ℂ) - blockContours L N W x Γ')
    (Matrix.specialUnitaryGroup.toUnitary ((blockContours L N W x Γ')⁻¹))
  rw [Matrix.specialUnitaryGroup.coe_toUnitary] at hu
  rw [hu]
  exact h

/-- **Lemma I-3-37, mean assertion, on one block** (YM3_main.tex L990–1001, I-3-38, I-3-40), for
`d = #ι ≤ 3`, `#n ≤ 3`: if `0 ≤ ω ≤ ω_M = 1/(200 L²)` bounds the plaquettes with all corners in the
block of `x`, the contour family of `x` has diameter at most `1/160`, exactly one group mean
`U(y, x)` (`contourVariable`), and `|U(Γ) U(y, x)⁻¹ - 1| ≤ 1/40` for every contour `Γ`. -/
theorem hasUniqueGroupMean_blockContours_of_isPlaquetteBoundOver [Nonempty n]
    (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ω ≤ meanThreshold L) {x : ι → ZMod (L * N)}
    (hW : IsPlaquetteBoundOver L N {torusBlockIndex L N x} ω (toUnitaryField W)) :
    (∀ Γ Γ', ‖((blockContours L N W x Γ * (blockContours L N W x Γ')⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1 / 160) ∧
      HasUniqueGroupMean (blockContours L N W x) ∧
      ∀ Γ, ‖((blockContours L N W x Γ * (contourVariable L N W x)⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hc : (((Fintype.card ι).choose 2 * (L / 2) ^ 2 : ℕ) : ℝ) * ω ≤ 1 / 160 := by
    have h1 : (Fintype.card ι).choose 2 ≤ 3 :=
      (Nat.choose_le_choose 2 hd).trans (by decide)
    have h2 : 4 * (L / 2) ^ 2 ≤ L ^ 2 :=
      calc 4 * (L / 2) ^ 2 = (2 * (L / 2)) ^ 2 := by ring
        _ ≤ L ^ 2 := Nat.pow_le_pow_left (Nat.mul_div_le L 2) 2
    have h3 : ((((Fintype.card ι).choose 2 * (L / 2) ^ 2 : ℕ) : ℝ)) * 4 ≤ 3 * (L : ℝ) ^ 2 := by
      have : (Fintype.card ι).choose 2 * (L / 2) ^ 2 * 4 ≤ 3 * L ^ 2 := by nlinarith
      exact_mod_cast this
    have h4 : ω * (200 * (L : ℝ) ^ 2) ≤ 1 := by
      have := hω
      rw [meanThreshold, le_div_iff₀ (by positivity)] at this
      exact this
    have h5 : (0 : ℝ) ≤ (((Fintype.card ι).choose 2 * (L / 2) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiam (Γ Γ' : contourFamily (torusBlockOffset L N x)) :
      ‖((blockContours L N W x Γ * (blockContours L N W x Γ')⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1 / 160 :=
    (norm_blockContours_mul_inv_sub_one_le hω0 hW Γ Γ').trans hc
  have : Nonempty (contourFamily (torusBlockOffset L N x)) :=
    ⟨⟨_, axialWord_mem_contourFamily (torusBlockOffset L N x)⟩⟩
  obtain ⟨hU, -, h4⟩ := hasUniqueGroupMean_of_norm_mul_inv_sub_one_le hn
    (by norm_num : (1 / 160 : ℝ) ≤ 1 / 40) hdiam
  exact ⟨hdiam, hU, fun Γ ↦ (h4 Γ).trans (by norm_num)⟩

/-- **Lemma I-3-37, mean assertion** (YM3_main.tex L990–1001: "Let `0 ≤ k < K` and
`0 < ω ≤ ω_M`. For `U ∈ S_c(ω)`, `y ∈ {c₋, c₊}` and `x ∈ B(y)`, the contour family has diameter at
most `1/160`. Its unique mean satisfies (I-3-40)"), for `d = #ι ≤ 3`, `#n ≤ 3`, `S_c(ω)` read in the
operator norm (L824). -/
theorem hasUniqueGroupMean_blockContours_of_mem_doubleBlockSmallSetOf [Nonempty n]
    (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ω ≤ meanThreshold L) {c : LatticeLink (ι → ZMod N) ι}
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hW : W ∈ doubleBlockSmallSetOf n L N (fun Y ↦ ‖Y‖) ω c) {x : ι → ZMod (L * N)}
    (hx : torusBlockIndex L N x = c.site ∨ torusBlockIndex L N x = c.target (Pi.single · 1)) :
    (∀ Γ Γ', ‖((blockContours L N W x Γ * (blockContours L N W x Γ')⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1 / 160) ∧
      HasUniqueGroupMean (blockContours L N W x) ∧
      ∀ Γ, ‖((blockContours L N W x Γ * (contourVariable L N W x)⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40 := by
  refine hasUniqueGroupMean_blockContours_of_isPlaquetteBoundOver hn hd hω0.le hω fun p hp ↦ ?_
  have hc : p.corners (Pi.single · 1) ⊆
      {q | torusBlockIndex L N q = c.site ∨ torusBlockIndex L N q = c.target (Pi.single · 1)} := by
    rw [corners_eq]
    intro q hq
    change torusBlockIndex L N q = c.site ∨ torusBlockIndex L N q = c.target (Pi.single · 1)
    rw [Set.mem_singleton_iff.1 (hp q hq)]
    exact hx
  have h := hW p hc
  have hg : ((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) := by
    simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, pathHolonomy_toUnitaryField,
      Matrix.specialUnitaryGroup.coe_toUnitary]
  rw [hg]
  exact h.le

end Contour

end LatticeGauge.LargeField
