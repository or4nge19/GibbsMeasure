/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuationEntry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Act

/-! # Uniform Schur bounds for the uncurled Landau fluctuation kernel -/

@[expose] public section

noncomputable section

open Finset Matrix Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Exponential localization on unit links bounds every row absolutely. -/
theorem IsExpLocal.sum_abs_link_row_le {N : ℕ} [NeZero N] {I : Type*}
    {P : I → ι → ZMod N} {A : Matrix I (LatticeLink (ι → ZMod N) ι) ℝ} {C γ : ℝ}
    (h : IsExpLocal P LatticeLink.site A C γ) (hC : 0 ≤ C) (hγ : 0 < γ) (i : I) :
    ∑ l, |A i l| ≤ C * (Fintype.card ι * torusExpSum (Fintype.card ι) γ) := by
  calc
    _ ≤ ∑ l : LatticeLink (ι → ZMod N) ι, C * Real.exp (-(γ * torusDist (P i) l.site)) :=
      sum_le_sum fun l _ ↦ h i l
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_link_le _ hγ) hC

/-- Summing an exponentially localized kernel over the fine links counts exactly
`n ^ d` copies of each coarse site in addition to the link directions. -/
theorem IsExpLocal.sum_abs_block_col_le {n N : ℕ} [NeZero n] [NeZero N] {I : Type*}
    {P : I → ι → ZMod N} {A : Matrix (LatticeLink (ι → ZMod (n * N)) ι) I ℝ} {C γ : ℝ}
    (h : IsExpLocal (fun l ↦ torusBlockIndex n N l.site) P A C γ) (hC : 0 ≤ C)
    (hγ : 0 < γ) (i : I) :
    ∑ l, |A l i| ≤ (n : ℝ) ^ Fintype.card ι * (C * (Fintype.card ι *
      torusExpSum (Fintype.card ι) γ)) := by
  let f := fun z : ι → ZMod N ↦ Real.exp (-(γ * torusDist (P i) z))
  have hz : ∑ z, f z ≤ torusExpSum (Fintype.card ι) γ := sum_exp_neg_mul_torusDist_le _ hγ
  calc
    _ ≤ ∑ l : LatticeLink (ι → ZMod (n * N)) ι, C * f (torusBlockIndex n N l.site) :=
      sum_le_sum fun l _ ↦ (h l i).trans_eq (by rw [torusDist_comm])
    _ = C * (Fintype.card ι * ((n : ℝ) ^ Fintype.card ι * ∑ z, f z)) := by
      rw [← mul_sum, sum_latticeLink_eq]
      simp only [sum_comp_torusBlockIndex, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by
      calc
        _ ≤ C * (Fintype.card ι * ((n : ℝ) ^ Fintype.card ι * torusExpSum _ γ)) := by gcongr
        _ = _ := by ring

/-- Uniform row and mesh-volume-weighted column bounds for the physical Landau minimizer. -/
theorem exists_sum_abs_landauMinimizer_rows_cols_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n N : ℕ) [NeZero n] [NeZero N],
      let H : Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℝ :=
        (n : ℝ) • (lineLandauMinimizer (ι := ι) n N 1).toMatrix'
      (∀ x, ∑ y, |H x y| ≤ A) ∧ (∀ y, ∑ x, |H x y| ≤ (n : ℝ) ^ Fintype.card ι * A) := by
  obtain ⟨C, γ, hγ, h⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  let β := γ / (Fintype.card ι + 1)
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨max C 0 * (Fintype.card ι * torusExpSum (Fintype.card ι) β),
    mul_nonneg (le_max_right ..) (mul_nonneg (Nat.cast_nonneg _) (torusExpSum_nonneg _ hβ)),
    ?_⟩
  intro n N _ _ H
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hl : IsExpLocal (fun l ↦ torusBlockIndex n N l.site) LatticeLink.site H (max C 0) β := by
    intro x y
    have h1 := h n N y.site y.dir x.site x.dir
    have h2 := mul_le_mul_of_nonneg_left h1 hn.le
    have h3 := exp_neg_mul_norm_le_exp_neg_mul_torusDist (ι := ι) (by positivity : 0 ≤ β)
      (show β * (Fintype.card ι + 1) ≤ γ by dsimp [β]; rw [div_mul_cancel₀ _ (by positivity)])
      (torusBlockIndex n N x.site) y.site
    change |(n : ℝ) * (lineLandauMinimizer n N 1).toMatrix' x y| ≤ _
    rw [abs_mul, abs_of_pos hn]
    have hxy := LinearMap.toMatrix'_apply (lineLandauMinimizer (ι := ι) n N 1) x y
    rw [hxy]
    apply h2.trans
    calc
      _ = C * Real.exp _ := by field_simp
      _ ≤ max C 0 * Real.exp _ := mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (le_max_right ..)
  exact ⟨hl.sum_abs_link_row_le (le_max_right ..) hβ,
    hl.sum_abs_block_col_le (le_max_right ..) hβ⟩

/-- The real photon fluctuation matrix in physical one-form normalization. Its rows are
fine links and its columns are the orthonormal block-slice coordinates. -/
def landauFluctuationKernel (n L N j : ℕ) [NeZero n] [NeZero L] [NeZero N] {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    Matrix (LatticeLink (ι → ZMod (n * (L * N))) ι) ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ℝ :=
  ((n : ℝ) • (lineLandauMinimizer (ι := ι) n (L * N) 1).toMatrix') *
    (sliceCoordinate ι L N * sliceCovarianceRoot ι L N j) * sliceBasis N b

/-- The real uncurled fluctuation kernel in basis coordinates has uniformly summable rows
and columns (the latter with the fine mesh volume). The constants depend on the block factor
and dimension, uniformly over all positive sides, covariance levels and orthonormal bases. -/
theorem exists_sum_abs_landau_fluctuation_rows_cols_le (L : ℕ) [NeZero L] (hL : Odd L) :
    ∃ κ₁ κcol : ℝ, 0 < κ₁ ∧ 0 < κcol ∧
      ∀ (n N j : ℕ) [NeZero n] [NeZero N] {κ : Type*} [Fintype κ]
        (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)),
      let K := landauFluctuationKernel n L N j b
      (∀ x, ∑ u, |K x u| ≤ κ₁) ∧ (∀ u, ∑ x, |K x u| ≤ (n : ℝ) ^ Fintype.card ι * κcol) := by
  obtain ⟨A, hA, hH⟩ := exists_sum_abs_landauMinimizer_rows_cols_le (ι := ι)
  obtain ⟨R, γ, hR, hγ, hr⟩ := exists_isExpLocal_sliceCovarianceRoot (ι := ι) L hL
  let d := Fintype.card ι
  let a : ℝ := (1 + (L : ℝ) ^ d / L) * Real.exp (d * L + 2 * L)
  let β := min 1 γ / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  let D := (d : ℝ) * torusExpSum d β
  let B := a * R * D * D
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (torusExpSum_nonneg _ hβ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let e : ℝ := Module.finrank ℝ (blockAxialKernel ι L) + 1
  let t : ℝ := Fintype.card (BlockBond ι L) + 1
  have he : 0 ≤ e := by dsimp [e]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨1 + A * B * e, 1 + A * B * t, by positivity, by positivity,
    ?_⟩
  intro n N j _ _ κ _ b K
  let H : Matrix (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
    (n : ℝ) • (lineLandauMinimizer (ι := ι) n (L * N) 1).toMatrix'
  let G := sliceCoordinate ι L N * sliceCovarianceRoot ι L N j
  let E := sliceBasis N b
  obtain ⟨hrr, hcc⟩ := hH n (L * N)
  have hg := (isExpLocal_sliceCoordinate (ι := ι) (N := N) hL).mul_link (hr j N) ha hR
    one_pos hγ
  have hGr : ∀ l, ∑ l', |G l l'| ≤ B :=
    hg.sum_abs_link_row_le (mul_nonneg (mul_nonneg ha hR) hD) hβ
  have hGc : ∀ l, ∑ l', |Gᵀ l l'| ≤ B :=
    hg.transpose.sum_abs_link_row_le (mul_nonneg (mul_nonneg ha hR) hD) hβ
  have hEr : ∀ l, ∑ u, |E l u| ≤ e := by
    dsimp only [e]
    rw [Module.finrank_eq_card_basis b.toBasis]
    exact sum_abs_sliceBasis_le hL b
  have hEc : ∀ u, ∑ l, |Eᵀ u l| ≤ t := sum_abs_sliceBasis_apply_le b
  constructor
  · intro x
    change (∑ u, |((H * G) * E) x u|) ≤ _
    exact (sum_abs_mul_apply_le he (sum_abs_mul_apply_le hB hrr hGr) hEr x).trans (by linarith)
  · intro u
    change (∑ x, |((H * G * E)ᵀ) u x|) ≤ _
    simp only [transpose_mul]
    have hn : 0 ≤ (n : ℝ) ^ d * A := mul_nonneg (by positivity) hA
    have h := sum_abs_mul_apply_le (mul_nonneg hB hn) hEc
      (sum_abs_mul_apply_le (X := Gᵀ) (Y := Hᵀ) hn hGc hcc) u
    calc
      _ ≤ t * (B * ((n : ℝ) ^ d * A)) := h
      _ = (n : ℝ) ^ d * (A * B * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (Nat.cast_nonneg n) d)

/-- Full-strength coordinates of the weakened photon field are exactly the real Landau
kernel, after the mesh rescaling of a one-form. Each of its columns has a nonzero entry. -/
theorem physical_weakenedFluctuation_eq_and_columns_ne_zero {L n N M K M' K' j : ℕ}
    [NeZero L] [NeZero n] [NeZero N] [NeZero K] [NeZero K'] (hL : Odd L)
    (hN : M * K = L * N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    let Z := landauFluctuationKernel n L N j b
    let W := weakenedFluctuation (N := N) n L M K M' K' j b 1 1
    (n : ℂ) • W = Z.map ((↑) : ℝ → ℂ) ∧ ∀ u, ∃ x, Z x u ≠ 0 := by
  intro Z W
  let H₀ : Matrix (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
    (lineLandauMinimizer (ι := ι) n (L * N) 1).toMatrix'
  have hW : W = (H₀ * (sliceCoordinate ι L N * sliceCovarianceRoot ι L N j) * sliceBasis N b).map
      ((↑) : ℝ → ℂ) := by
    dsimp only [W]
    rw [weakenedFluctuation_one hL]
    split_ifs with hn
    · rw [weakenedDiagonal_one, Matrix.one_mul]
      change H₀.map ((↑) : ℝ → ℂ) *
        (sliceCoordinate ι L N * sliceCovarianceRoot ι L N j * sliceBasis N b).map (↑) = _
      simp only [map_ofReal_mul, Matrix.mul_assoc]
    · have hmat : weakenedLineMinimizer n M K (1 : (ι → ZMod K) → ℂ) =
          H₀.map ((↑) : ℝ → ℂ) := by
        ext x y
        exact weakenedLineMinimizer_one hN h2 hK x y
      rw [hmat]
      simp only [map_ofReal_mul, Matrix.mul_assoc]
  have he : (n : ℂ) • W = Z.map ((↑) : ℝ → ℂ) := by
    ext x u
    change (n : ℂ) * W x u = ((Z x u : ℝ) : ℂ)
    change (n : ℂ) * W x u = (((((n : ℝ) • H₀) *
      (sliceCoordinate ι L N * sliceCovarianceRoot ι L N j) * sliceBasis N b) x u : ℝ) : ℂ)
    rw [Matrix.smul_mul, Matrix.smul_mul, hW]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  refine ⟨he, fun u ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_weakenedFluctuation_one_one_apply_ne_zero (M' := M') (K' := K') hL hN
    h2 hK j b u
  refine ⟨x, fun h0 ↦ ?_⟩
  have hk := congrFun (congrFun he x) u
  change (n : ℂ) * W x u = ((Z x u : ℝ) : ℂ) at hk
  rw [h0, Complex.ofReal_zero] at hk
  exact (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) hx) hk

/-- Row sums of the Landau kernel at mesh `L⁻ʲ`, over the prescribed collection of coarse sides.
The corresponding unit torus has side `L * N`. -/
def landauRowSums {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (S : Set ℕ+) : Set ℝ :=
  {r | ∃ (j : ℕ) (N : ℕ+), N ∈ S ∧ ∃ x, r = ∑ u, |landauFluctuationKernel (L ^ j) L N j b x u|}

/-- Column sums in physical mesh volume, over the same sides and levels as the rows. -/
def landauWeightedColumnSums {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (S : Set ℕ+) : Set ℝ :=
  {c | ∃ (j : ℕ) (N : ℕ+), N ∈ S ∧ ∃ u,
    c = (∑ x, |landauFluctuationKernel (L ^ j) L N j b x u|) / ((L : ℝ) ^ j) ^ 3}

/-- Both physical Schur constants are finite positive suprema on any family of sides
containing one coarse torus of side at least two. Already on the unit mesh there is a
nonzero column on that torus, and its nonzero entry witnesses positivity of both constants. -/
theorem isLUB_landauSchurSums_pos {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (hL : Odd L) (h3 : 3 ≤ L) (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {S : Set ℕ+} {N₀ : ℕ+} (hS : N₀ ∈ S) (hN : 2 ≤ (N₀ : ℕ)) :
    let rows := landauRowSums L b S
    let cols := landauWeightedColumnSums L b S
    IsLUB rows (sSup rows) ∧ IsLUB cols (sSup cols) ∧ 0 < sSup rows ∧ 0 < sSup cols := by
  intro rows cols
  obtain ⟨R, C, -, -, h⟩ := exists_sum_abs_landau_fluctuation_rows_cols_le (ι := Fin 3) L hL
  have hr : BddAbove rows := by
    refine ⟨R, ?_⟩
    rintro _ ⟨j, N, -, x, rfl⟩
    exact (h (L ^ j) N j b).1 x
  have hc : BddAbove cols := by
    refine ⟨C, ?_⟩
    rintro _ ⟨j, N, -, u, rfl⟩
    apply (div_le_iff₀ (by positivity)).2
    simpa only [Fintype.card_fin, Nat.cast_pow, mul_comm C] using (h (L ^ j) N j b).2 u
  have hcard := card_sliceBasisIndex (ι := Fin 3) (N := (N₀ : ℕ)) hL b
  obtain ⟨u⟩ : Nonempty (((Fin 3 → ZMod N₀) × κ) ⊕ NoncentralFace (Fin 3) L N₀) := by
    apply Fintype.card_pos_iff.mp
    rw [hcard, Fintype.card_fin]
    have hpow : 1 < L ^ 3 := one_lt_pow₀ (by omega) (by decide)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (pow_pos N₀.pos _)
  let K := landauFluctuationKernel (L ^ 0) L N₀ 0 b
  obtain ⟨x, hx⟩ := (physical_weakenedFluctuation_eq_and_columns_ne_zero
    (n := L ^ 0) (N := (N₀ : ℕ)) (M := L) (K := (N₀ : ℕ)) (M' := 1) (K' := 1)
    (j := 0) hL rfl (by simpa using (show 2 ≤ L by omega)) hN b).2 u
  have hrow : (∑ u', |K x u'|) ∈ rows := ⟨0, N₀, hS, x, rfl⟩
  have hcol : (∑ x', |K x' u|) / ((L : ℝ) ^ 0) ^ 3 ∈ cols := ⟨0, N₀, hS, u, rfl⟩
  have hpos : 0 < |K x u| := abs_pos.2 hx
  refine ⟨isLUB_csSup ⟨_, hrow⟩ hr, isLUB_csSup ⟨_, hcol⟩ hc,
    (hpos.trans_le (single_le_sum (f := fun u' ↦ |K x u'|) (fun _ _ ↦ abs_nonneg _)
      (mem_univ u))).trans_le (le_csSup hr hrow), ?_⟩
  have hp := (hpos.trans_le (single_le_sum (f := fun x' ↦ |K x' u|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ x)))
  exact (div_pos hp (by positivity)).trans_le (le_csSup hc hcol)

end LatticeGauge.Abelian

/-- info: 'LatticeGauge.Abelian.IsExpLocal.sum_abs_link_row_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.IsExpLocal.sum_abs_link_row_le

/-- info: 'LatticeGauge.Abelian.IsExpLocal.sum_abs_block_col_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.IsExpLocal.sum_abs_block_col_le

/-- info: 'LatticeGauge.Abelian.exists_sum_abs_landauMinimizer_rows_cols_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_sum_abs_landauMinimizer_rows_cols_le

/-- info: 'LatticeGauge.Abelian.exists_sum_abs_landau_fluctuation_rows_cols_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_sum_abs_landau_fluctuation_rows_cols_le

/-- info: 'LatticeGauge.Abelian.physical_weakenedFluctuation_eq_and_columns_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.physical_weakenedFluctuation_eq_and_columns_ne_zero

/-- info: 'LatticeGauge.Abelian.landauFluctuationKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.landauFluctuationKernel

/-- info: 'LatticeGauge.Abelian.landauRowSums'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.landauRowSums

/-- info: 'LatticeGauge.Abelian.landauWeightedColumnSums'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.landauWeightedColumnSums

/-- info: 'LatticeGauge.Abelian.isLUB_landauSchurSums_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.isLUB_landauSchurSums_pos
