/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.FiniteOverlap
public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleSlice
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceDescent

/-!
# The adjacent-level error of a lift of the multiscale line averages

On the torus `(ℤ/n)^ι` with nested domains `Ω` of the blocks of side `L ^ j`, the line averages of
level `j` (T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.16); `levelLineSum`, normalised as sums of
`m^{d+1}` terms, `m = L^j`) satisfy:

* **Jensen** (`sum_norm_levelLineSum_sq_le`, and in the volume-weighted normalisation of RS17
  (14.11) `sum_mul_norm_inv_smul_levelLineSum_sq_le`): for every unitary field `U` and every set of
  rows, `∑_c m^d ‖m^{-(d+1)} Q_j v (c)‖² ≤ ∑_b ‖v_b‖²`; each row is an average of `m^{d+1}` pairs
  and each fine link is read with total weight `m^{-d}`. The same count on the corners
  (`sum_norm_sum_sum_subCorner_sq_le`) bounds the coarse average of `L^{d+1}` rows of level `j`,
  the composition `Q_{j+1} = Q_L^{coarse} Q_j` of the flat line sums (`blockLineSum_succ_eq`).

Summing Jensen over the retained rows and levels gives the depth-uniform bound
`lineAverageEnergy ≤ a / (1 - L⁻²) ‖v‖²` for `L ≥ 2`
(`lineAverageEnergy_le_div_one_sub_inv_sq`), on every domain and at every unitary field.

For a **lift by columns** `J₀ b = ∑_c Ψ_c b_c` over the bonds of the levels `c ∈ LevelBond`
(RS17 (14.3)), with the exact moments of the columns on every row of their own level (RS17 (14.4),
in the full form (14.12a)), no reading by the rows of smaller levels (RS17 (14.4)), and the columns
supported in the two blocks of their bond:

* **no skipped levels** (`blockLineSum_eq_zero_of_add_two_le`): under the separation
  `ϱ > 2 d L + 2` of RS17 (14.10), a row of level `≥ j + 2` does not read a column of level `j`;
* **the full-row identity** (`sum_smul_blockLineSum_eq_smul_of_columns`, RS17 (14.12a)):
  `Q_j^{full} J_{0,j} b_j = m_j ι_j b_j`;
* **the error is a shift by one level with norm `≤ L⁻¹`**
  (`sum_mul_norm_inv_smul_levelLineSum_sub_sq_le`, RS17 (14.12)): `E = S⁻¹ Q J₀ - I`,
  `S b (c) = m_c b_c`, satisfies `‖E b‖²_F ≤ L⁻² ‖b‖²_F`, `‖b‖²_F = ∑_c m_c^d ‖b_c‖²`, for every
  volume, depth and nested aligned geometry.

The unit columns of the links satisfy the column hypotheses at depth `k = 0`
(`exists_columns_hyps_depth_zero`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Jensen for the line averages -/

/-- A block of side `L ^ j` has at most `(L ^ j)^d` sites. -/
theorem card_filter_blockCorner_le {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n) (y : ι → ZMod n) :
    #{x | blockCorner L j x = y} ≤ (L ^ j) ^ Fintype.card ι := by
  by_cases h : ∃ x₀, blockCorner L j x₀ = y
  · obtain ⟨x₀, rfl⟩ := h
    exact (card_filter_blockCorner_eq hL hLn x₀).le
  · push Not at h
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ ↦ h x)]
    exact Nat.zero_le _

omit [DecidableEq κ] in
/-- **Jensen for the line sums** (sums form of RS17 (14.11)): for every unitary field `U`,
`∑_y ‖(Q_j v)(y, μ)‖² ≤ (L^j)^{d+2} ∑_x ‖v(x, μ)‖²`. -/
theorem sum_norm_levelLineSum_sq_le (o : List ι) {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (μ : ι) :
    ∑ y, ‖levelLineSum o L j U v y μ‖ ^ 2 ≤
      ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) * ∑ x, ‖euclideanField v (x, μ)‖ ^ 2 := by
  have h := sum_norm_sum_sum_sq_le (univ : Finset (ι → ZMod n)) (univ : Finset (ι → ZMod n))
    (blockCorner L j) (N := (L ^ j) ^ Fintype.card ι) (T := L ^ j)
    (fun y _ ↦ card_filter_blockCorner_le hL hLn y)
    (fun t x ↦ x + t • (Pi.single μ 1 : ι → ZMod n)) (fun _ _ _ _ ↦ mem_univ _)
    (fun _ _ _ _ _ _ h ↦ add_right_cancel h)
    (fun x t ↦ ((blockTransport o L j U x * lineTransport U x μ t : unitary (𝔼 →L[ℂ] 𝔼)) :
      𝔼 →L[ℂ] 𝔼) (euclideanField v (x + t • (Pi.single μ 1 : ι → ZMod n), μ)))
    (fun z ↦ ‖euclideanField v (z, μ)‖) (fun _ _ _ _ ↦ (Unitary.norm_map _ _).le)
  calc ∑ y, ‖levelLineSum o L j U v y μ‖ ^ 2 = _ := rfl
    _ ≤ _ := h
    _ = _ := by push_cast; ring

omit [DecidableEq κ] in
/-- **Jensen for the line averages** (RS17 (14.11)): for every unitary field `U` and every set `T`
of rows `(y, μ)` of level `j`, with `m = L^j`,
`∑_{(y, μ) ∈ T} m^d ‖m^{-(d+1)} (Q_j v)(y, μ)‖² ≤ ∑_b ‖v_b‖²`. -/
theorem sum_mul_norm_inv_smul_levelLineSum_sq_le (o : List ι) {L j : ℕ} (hL : 0 < L)
    (hLn : L ^ j ∣ n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (T : Finset ((ι → ZMod n) × ι)) :
    ∑ r ∈ T, ((L : ℝ) ^ j) ^ Fintype.card ι *
        ‖(((L : ℝ) ^ j) ^ (Fintype.card ι + 1))⁻¹ • levelLineSum o L j U v r.1 r.2‖ ^ 2 ≤
      ∑ p, ‖v p‖ ^ 2 := by
  have hm : 0 < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hL) j
  have hscal : ∀ t : ℝ, ((L : ℝ) ^ j) ^ Fintype.card ι *
      ((((L : ℝ) ^ j) ^ (Fintype.card ι + 1))⁻¹ * t) ^ 2 =
      (((L : ℝ) ^ j) ^ (Fintype.card ι + 2))⁻¹ * t ^ 2 := fun t ↦ by
    field_simp
    ring
  have hterm : ∀ r : (ι → ZMod n) × ι, ((L : ℝ) ^ j) ^ Fintype.card ι *
      ‖(((L : ℝ) ^ j) ^ (Fintype.card ι + 1))⁻¹ • levelLineSum o L j U v r.1 r.2‖ ^ 2 =
      (((L : ℝ) ^ j) ^ (Fintype.card ι + 2))⁻¹ * ‖levelLineSum o L j U v r.1 r.2‖ ^ 2 :=
    fun r ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hm _)), hscal]
  have hnn : ∀ r : (ι → ZMod n) × ι, 0 ≤ ((L : ℝ) ^ j) ^ Fintype.card ι *
      ‖(((L : ℝ) ^ j) ^ (Fintype.card ι + 1))⁻¹ • levelLineSum o L j U v r.1 r.2‖ ^ 2 :=
    fun r ↦ mul_nonneg (pow_nonneg hm.le _) (sq_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun r _ _ ↦ hnn r).trans ?_
  simp only [hterm]
  rw [← mul_sum, Fintype.sum_prod_type, sum_comm, sum_norm_sq_eq_sum_norm_link_sq]
  have hsum := sum_le_sum fun μ (_ : μ ∈ (univ : Finset ι)) ↦
    sum_norm_levelLineSum_sq_le o hL hLn U v μ
  rw [← mul_sum] at hsum
  calc (((L : ℝ) ^ j) ^ (Fintype.card ι + 2))⁻¹ *
        ∑ μ, ∑ y, ‖levelLineSum o L j U v y μ‖ ^ 2
      ≤ (((L : ℝ) ^ j) ^ (Fintype.card ι + 2))⁻¹ * (((L : ℝ) ^ j) ^ (Fintype.card ι + 2) *
        ∑ μ, ∑ x, ‖euclideanField v (x, μ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (pow_nonneg hm.le _))
    _ = ∑ μ, ∑ x, ‖euclideanField v (x, μ)‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hm _).ne', one_mul]

omit [DecidableEq κ] in
/-- The actual averaging energy is bounded by the finite geometric sum of
`a L⁻²ʲ`, for every retained row set and every unitary connection. -/
theorem lineAverageEnergy_le_geometric_sum {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (S : Finset (ι → ZMod n)) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {a : ℝ} (ha : 0 ≤ a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    lineAverageEnergy S o L k Ω U a v ≤
      (∑ j ∈ range (k + 1), a / ((L : ℝ) ^ j) ^ 2) * ∑ p, ‖v p‖ ^ 2 := by
  rw [lineAverageEnergy, sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.1 hj)
  have hLn := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hm : 0 < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hgeom.one_le) _
  have hw : 0 ≤ levelBondWeight (Fintype.card ι) L j a := by
    exact div_nonneg ha (pow_nonneg hm.le _)
  have hsum := sum_le_sum fun μ (_ : μ ∈ (univ : Finset ι)) ↦
    sum_norm_levelLineSum_sq_le o hgeom.one_le hLn U v μ
  rw [← mul_sum] at hsum
  calc ∑ y, ∑ μ, (if IsLevelBond S L k Ω j y μ then
          levelBondWeight (Fintype.card ι) L j a * ‖levelLineSum o L j U v y μ‖ ^ 2 else 0)
      ≤ ∑ y, ∑ μ,
          levelBondWeight (Fintype.card ι) L j a * ‖levelLineSum o L j U v y μ‖ ^ 2 := by
        refine sum_le_sum fun y _ ↦ sum_le_sum fun μ _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hw (sq_nonneg _)
    _ = levelBondWeight (Fintype.card ι) L j a *
        ∑ μ, ∑ y, ‖levelLineSum o L j U v y μ‖ ^ 2 := by
      simp only [← mul_sum]
      rw [sum_comm]
    _ ≤ levelBondWeight (Fintype.card ι) L j a *
        (((L : ℝ) ^ j) ^ (Fintype.card ι + 2) *
          ∑ μ, ∑ x, ‖euclideanField v (x, μ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum hw
    _ = a / ((L : ℝ) ^ j) ^ 2 * ∑ p, ‖v p‖ ^ 2 := by
      rw [sum_norm_sq_eq_sum_norm_link_sq]
      dsimp only [levelBondWeight]
      field_simp
      ring

omit [DecidableEq κ] in
/-- The averaging part of the research reconstruction rs58 (6.1a), uniformly
in depth, outer domain and periodic volume. The same bound holds at every unitary field. -/
theorem lineAverageEnergy_le_div_one_sub_inv_sq {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n)) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {a : ℝ} (ha : 0 ≤ a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    lineAverageEnergy S o L k Ω U a v ≤
      a / (1 - ((L : ℝ) ^ 2)⁻¹) * ∑ p, ‖v p‖ ^ 2 := by
  refine (lineAverageEnergy_le_geometric_sum hgeom S o U ha v).trans ?_
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hq : ((L : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hsum : (∑ j ∈ range (k + 1), (((L : ℝ) ^ 2)⁻¹) ^ j) ≤
      1 / (1 - ((L : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1)
        (inv_nonneg.2 (sq_nonneg (L : ℝ))) hq)
  have he : (∑ j ∈ range (k + 1), a / ((L : ℝ) ^ j) ^ 2) =
      a * ∑ j ∈ range (k + 1), (((L : ℝ) ^ 2)⁻¹) ^ j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [div_eq_mul_inv, inv_pow, ← pow_mul, mul_comm j 2, pow_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hsum ha)
    (sum_nonneg fun p _ ↦ sq_nonneg _)

/-- **Jensen for the coarse line sums of the corners**: the sum of a field `u` over the `L^{d+1}`
corners `y' + s L^j e μ` (`y'` a corner of level `j` in the block of `y`, `s < L`) of the coarse
line from `y` satisfies `∑_y ‖·‖² ≤ L^{d+2} ∑_{y' corner of level j} ‖u y'‖²`. -/
theorem sum_norm_sum_sum_subCorner_sq_le {F : Type*} [SeminormedAddCommGroup F] {L j : ℕ}
    (hL : 0 < L) (hLn : L ^ (j + 1) ∣ n) (u : (ι → ZMod n) → F) (μ : ι) :
    ∑ y, ‖∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
        blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y),
          u (y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n))‖ ^ 2 ≤
      (L : ℝ) ^ (Fintype.card ι + 2) *
        ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦ blockCorner L j y' = y'), ‖u y'‖ ^ 2 := by
  have hLn' : L ^ j ∣ n := (pow_dvd_pow L (Nat.le_succ j)).trans hLn
  set S := univ.filter (fun y' : ι → ZMod n ↦ blockCorner L j y' = y') with hS
  have hN : ∀ y ∈ (univ : Finset (ι → ZMod n)),
      #{y' ∈ S | blockCorner L (j + 1) y' = y} ≤ L ^ Fintype.card ι := by
    intro y _
    rw [hS, filter_filter]
    by_cases hy : blockCorner L (j + 1) y = y
    · exact (card_filter_subCorner hL hLn hy).le
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun y' _ h ↦ hy ?_)]
      · exact Nat.zero_le _
      · rw [← h.2, blockCorner_blockCorner hL]
  have h := sum_norm_sum_sum_sq_le S univ (blockCorner L (j + 1)) hN (T := L)
    (fun s y' ↦ y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n))
    (fun s _ y' hy' ↦ by
      rw [hS, mem_filter] at hy' ⊢
      exact ⟨mem_univ _, by rw [blockCorner_add_mul_pow_smul_single hL hLn', hy'.2]⟩)
    (fun _ _ _ _ _ _ h ↦ add_right_cancel h)
    (fun y' s ↦ u (y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n))) (fun z ↦ ‖u z‖)
    (fun _ _ _ _ ↦ le_rfl)
  have hL' : ∀ y, ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
      blockCorner L j y' = y' ∧ blockCorner L (j + 1) y' = y),
        u (y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      ∑ y' ∈ S with blockCorner L (j + 1) y' = y,
        ∑ s ∈ range L, u (y' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n)) := fun y ↦ by
    rw [sum_comm, hS, filter_filter]
  simp only [hL']
  refine h.trans_eq ?_
  push_cast
  ring

/-! ### Lifts by columns -/

/-- The line sums of a lift by columns: `Q_j (∑_c Ψ_c b_c) = ∑_c (Q_j Ψ_c) b_c`. -/
theorem blockLineSum_sum_smul {R E : Type*} [Fintype R] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L j : ℕ) (Ψ : R → ι → (ι → ZMod n) → ℝ) (b : R → E) (μ : ι)
    (y : ι → ZMod n) :
    blockLineSum L j (fun μ x ↦ ∑ c, Ψ c μ x • b c) μ y =
      ∑ c, blockLineSum L j (Ψ c) μ y • b c := by
  simp only [blockLineSum, sum_smul]
  calc ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ∑ t ∈ range (L ^ j),
        ∑ c, Ψ c μ (x + t • Pi.single μ 1) • b c
      = ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ∑ c, ∑ t ∈ range (L ^ j),
        Ψ c μ (x + t • Pi.single μ 1) • b c := sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := sum_comm

/-! ### No skipped levels -/

omit [Fintype ι] in
/-- A site of one of the two blocks of a row of level `i` is within offsets `< 2 L^i` of the
corner of the row. -/
theorem val_sub_lt_two_mul_of_blockCorner {L i : ℕ} (hL : 0 < L) {p y' : ι → ZMod n} {μ' : ι}
    (hp : blockCorner L i p = y' ∨
      blockCorner L i p = y' + (L ^ i) • (Pi.single μ' 1 : ι → ZMod n)) (ν : ι) :
    (p ν - y' ν).val < 2 * L ^ i := by
  have h1 := val_sub_blockCorner_lt hL i p ν
  rcases hp with h | h
  · rw [← h]
    omega
  · have he : p ν - y' ν = (p ν - blockCorner L i p ν) +
        ((L ^ i) • (Pi.single μ' 1 : ι → ZMod n)) ν := by
      rw [h, Pi.add_apply]
      ring
    have h2 : (((L ^ i) • (Pi.single μ' 1 : ι → ZMod n)) ν).val ≤ L ^ i := by
      rw [Pi.smul_apply, Pi.single_apply]
      split_ifs
      · rw [nsmul_eq_mul, mul_one, ZMod.val_natCast]
        exact Nat.mod_le _ _
      · simp
    rw [he]
    exact (ZMod.val_add_le _ _).trans_lt (by omega)

/-- **No skipped levels** (RS17 §14.3, under the separation (14.10) `ϱ > 2 d L + 2`): a column
supported in the two blocks of a bond of level `j` is not read by a bond of level `i ≥ j + 2`. -/
theorem blockLineSum_eq_zero_of_add_two_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {j : ℕ} {y : ι → ZMod n} {μ : ι} (hc : IsLevelBond univ L k Ω j y μ)
    (Ψ₀ : ι → (ι → ZMod n) → ℝ)
    (hsupp : ∀ ν x, Ψ₀ ν x ≠ 0 → blockCorner L j x = y ∨
      blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))
    {i : ℕ} {y' : ι → ZMod n} {μ' : ι} (hc' : IsLevelBond univ L k Ω i y' μ')
    (hji : j + 2 ≤ i) :
    blockLineSum L i Ψ₀ μ' y' = 0 := by
  obtain ⟨hL1, hLn, hΩ, -⟩ := hgeom
  have hL : 0 < L := hL1
  obtain ⟨-, hlay1, hlay2, -, -⟩ := hc
  obtain ⟨hy', -, -, hlay', -⟩ := hc'
  have hik : i ≤ k := by
    rcases hlay' with h | h <;> exact h ▸ layer_le k Ω _
  have hLni : L ^ i ∣ n := (pow_dvd_pow L hik).trans hLn
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun t ht ↦ ?_
  by_contra hne
  rw [mem_filter] at hx
  set z := x + t • (Pi.single μ' 1 : ι → ZMod n) with hz
  have hlz : layer k Ω z ≤ j := by
    rcases hsupp μ' z hne with h | h
    · exact hlay1 z h
    · exact hlay2 z h
  have hzb : blockCorner L i z = y' ∨
      blockCorner L i z = y' + (L ^ i) • (Pi.single μ' 1 : ι → ZMod n) := by
    have := blockCorner_add_nsmul_single hL hLni x μ' (mem_range.1 ht).le
    rwa [hx.2] at this
  obtain ⟨w, hw, hwl⟩ : ∃ w, (w = y' ∨ w = y' + (L ^ i) • (Pi.single μ' 1 : ι → ZMod n)) ∧
      layer k Ω w = i := by
    rcases hlay' with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have hwb : blockCorner L i w = y' ∨
      blockCorner L i w = y' + (L ^ i) • (Pi.single μ' 1 : ι → ZMod n) := by
    rcases hw with rfl | rfl
    · exact Or.inl hy'
    · exact Or.inr (by rw [blockCorner_add_pow_smul_single hL hLni, hy'])
  have hi1 : 1 ≤ i := by omega
  have hwΩ : w ∈ Ω (i - 1 + 1) := by
    rw [Nat.sub_add_cancel hi1]
    exact mem_of_le_layer hΩ hi1 hwl.ge
  have hzΩ : z ∉ Ω (i - 1) :=
    not_mem_of_layer_lt (k := k) (show layer k Ω z < i - 1 by omega) (by omega)
  have hd := hsep (i - 1) (by omega) (by omega) z hzΩ w hwΩ
  have hdist := dist_le_mul_of_val_sub_lt (p := y') (R := 2 * L ^ i)
    (val_sub_lt_two_mul_of_blockCorner hL hzb) (val_sub_lt_two_mul_of_blockCorner hL hwb)
  have hdist' : (((𝕋 : SimpleGraph (ι → ZMod n)).dist z w : ℕ) : ℝ) ≤
      Fintype.card ι * (2 * L * (L : ℝ) ^ (i - 1)) := by
    have : (𝕋 : SimpleGraph (ι → ZMod n)).dist z w ≤ Fintype.card ι * (2 * L ^ i) :=
      hdist.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hpow : (L : ℝ) ^ i = L * (L : ℝ) ^ (i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hi1]
    calc (((𝕋 : SimpleGraph (ι → ZMod n)).dist z w : ℕ) : ℝ)
        ≤ ((Fintype.card ι * (2 * L ^ i) : ℕ) : ℝ) := by exact_mod_cast this
      _ = Fintype.card ι * (2 * L * (L : ℝ) ^ (i - 1)) := by push_cast; rw [hpow]; ring
  have hLp : 0 < (L : ℝ) ^ (i - 1) := pow_pos (by exact_mod_cast hL) _
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

/-! ### The exact moments and the error of a lift by columns -/

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- Two bonds of the levels with the same level, corner and direction are equal. -/
theorem levelBond_eq_of {c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω}
    (h1 : (c.1.1.1 : ℕ) = c'.1.1.1) (h2 : c.1.1.2 = c'.1.1.2) (h3 : c.1.2 = c'.1.2) : c = c' :=
  Subtype.ext (Prod.ext (Prod.ext (Fin.ext h1) h2) h3)

omit [Fintype κ] [DecidableEq κ] in
/-- **The full-row identity** (RS17 (14.12a), summed form): if every column reads `m_c^{d+2}` on
its own row and `0` on every other row of its level, then on every row `(y, μ)` of level `j`
(selected or not) `∑_{c of level j} (Q_j Ψ_c)(y, μ) b_c = m_j^{d+2} (ι_j b)(y, μ)`. -/
theorem sum_smul_blockLineSum_eq_smul_of_columns
    (Ψ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → (ι → ZMod n) → ℝ)
    (hfull : ∀ c y μ, blockCorner L c.1.1.1 y = y → blockLineSum L c.1.1.1 (Ψ c) μ y =
      if y = c.1.1.2 ∧ μ = c.1.2 then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) (j : ℕ) {y : ι → ZMod n}
    (hy : blockCorner L j y = y) (μ : ι) :
    ∑ c, (if (c.1.1.1 : ℕ) = j then blockLineSum L j (Ψ c) μ y • b c else 0) =
      ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) •
        ∑ c, if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = y ∧ c.1.2 = μ then b c else 0 := by
  rw [smul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hj : (c.1.1.1 : ℕ) = j
  · have h := hfull c y μ (by rw [hj]; exact hy)
    rw [hj] at h
    rw [ite_eq_left hj, h]
    by_cases hc : y = c.1.1.2 ∧ μ = c.1.2
    · rw [ite_eq_left hc, ite_eq_left ⟨hj, hc.1.symm, hc.2.symm⟩]
    · rw [ite_eq_right hc, ite_eq_right fun h' ↦ hc ⟨h'.2.1.symm, h'.2.2.symm⟩, zero_smul,
        smul_zero]
  · rw [ite_eq_right hj, ite_eq_right fun h' ↦ hj h'.1, smul_zero]

/-- **Only the two adjacent levels read a column** (RS17 §14.1, §14.3): the bond `c'` reads the
column of `c` only if `c` has the level of `c'` or the level below. -/
theorem blockLineSum_eq_add_of_columns
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (Ψ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → (ι → ZMod n) → ℝ)
    (hsupp : ∀ c μ x, Ψ c μ x ≠ 0 → blockCorner L c.1.1.1 x = c.1.1.2 ∨
      blockCorner L c.1.1.1 x =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (hlow : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c'.1.1.1 : ℕ) < c.1.1.1 →
      blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 = 0)
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 =
      (if (c.1.1.1 : ℕ) = c'.1.1.1 then blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 else 0) +
      (if (c.1.1.1 : ℕ) + 1 = c'.1.1.1 then blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2
        else 0) := by
  by_cases h1 : (c.1.1.1 : ℕ) = c'.1.1.1
  · rw [ite_eq_left h1, ite_eq_right (by omega), add_zero]
  by_cases h2 : (c.1.1.1 : ℕ) + 1 = c'.1.1.1
  · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
  rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  rcases lt_or_gt_of_ne h1 with h | h
  · exact blockLineSum_eq_zero_of_add_two_le hgeom hϱ hsep c.2 (Ψ c) (hsupp c) c'.2 (by omega)
  · exact hlow c c' h

omit [DecidableEq κ] in
/-- **The error of a lift by columns is its lower-adjacent part** (RS17 (14.12b) before the
composition): `Q_{c'} J₀ b - m^{d+2} b_{c'} = ∑_{c one level below c'} (Q_{c'} Ψ_c) b_c`. -/
theorem levelLineSum_sub_smul_eq_of_columns (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (Ψ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → (ι → ZMod n) → ℝ)
    (hsupp : ∀ c μ x, Ψ c μ x ≠ 0 → blockCorner L c.1.1.1 x = c.1.1.2 ∨
      blockCorner L c.1.1.1 x =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (hlow : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c'.1.1.1 : ℕ) < c.1.1.1 →
      blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 = 0)
    (hfull : ∀ c y μ, blockCorner L c.1.1.1 y = y → blockLineSum L c.1.1.1 (Ψ c) μ y =
      if y = c.1.1.2 ∧ μ = c.1.2 then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x μ, euclideanField v (x, μ) = ∑ c, Ψ c μ x • b c)
    (c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    levelLineSum o L c'.1.1.1 1 v c'.1.1.2 c'.1.2 -
        ((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) • b c' =
      ∑ c, if (c.1.1.1 : ℕ) + 1 = c'.1.1.1 then
        blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 • b c else 0 := by
  have hA : (fun μ x ↦ euclideanField v (x, μ)) = fun μ x ↦ ∑ c, Ψ c μ x • b c :=
    funext fun μ ↦ funext fun x ↦ hv x μ
  rw [levelLineSum_one_eq_blockLineSum, hA, blockLineSum_sum_smul]
  have hsplit : ∀ c, blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 • b c =
      (if (c.1.1.1 : ℕ) = c'.1.1.1 then blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 • b c
        else 0) +
      (if (c.1.1.1 : ℕ) + 1 = c'.1.1.1 then blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 • b c
        else 0) := fun c ↦ by
    conv_lhs => rw [blockLineSum_eq_add_of_columns hgeom hϱ hsep Ψ hsupp hlow c c']
    rw [add_smul, ite_smul, ite_smul, zero_smul]
  rw [sum_congr rfl fun c _ ↦ hsplit c, sum_add_distrib,
    sum_smul_blockLineSum_eq_smul_of_columns Ψ hfull b c'.1.1.1 c'.2.1 c'.1.2]
  have hu : (∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      if (c.1.1.1 : ℕ) = c'.1.1.1 ∧ c.1.1.2 = c'.1.1.2 ∧ c.1.2 = c'.1.2 then b c else 0) =
      b c' := by
    rw [sum_eq_single c' (fun c _ hne ↦ ite_eq_right fun h ↦ hne (levelBond_eq_of h.1 h.2.1
      h.2.2)) (by simp)]
    exact ite_eq_left ⟨rfl, rfl, rfl⟩
  rw [hu, add_sub_cancel_left]

omit [Fintype κ] [DecidableEq κ] in
/-- **The composition with the coarse line sum** (RS17 (14.12a)–(14.12b)): the columns one level
below a bond of level `j + 1` are read through `Q_{j+1} = Q_L^{coarse} Q_j`, so their
contribution is `m_j^{d+2}` times the coarse sum of `ι_j b` over the `L^{d+1}` corners
`y'' + s L^j e μ'`. -/
theorem sum_ite_smul_blockLineSum_succ_eq (hgeom : IsMultiscaleGeometry L k Ω)
    (Ψ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → (ι → ZMod n) → ℝ)
    (hfull : ∀ c y μ, blockCorner L c.1.1.1 y = y → blockLineSum L c.1.1.1 (Ψ c) μ y =
      if y = c.1.1.2 ∧ μ = c.1.2 then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) {j : ℕ} (hj : j + 1 ≤ k)
    (y' : ι → ZMod n) (μ' : ι) :
    (∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      if (c.1.1.1 : ℕ) + 1 = j + 1 then blockLineSum L (j + 1) (Ψ c) μ' y' • b c else 0) =
      ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) • ∑ s ∈ range L,
        ∑ y'' ∈ univ.filter (fun y'' : ι → ZMod n ↦
          blockCorner L j y'' = y'' ∧ blockCorner L (j + 1) y'' = y'),
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          if (c.1.1.1 : ℕ) = j ∧
            c.1.1.2 = y'' + (s * L ^ j) • (Pi.single μ' 1 : ι → ZMod n) ∧ c.1.2 = μ'
          then b c else 0 := by
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ (j + 1) ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have hLn' : L ^ j ∣ n := (pow_dvd_pow L (Nat.le_succ j)).trans hLn
  have hc : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (if (c.1.1.1 : ℕ) + 1 = j + 1 then blockLineSum L (j + 1) (Ψ c) μ' y' • b c else 0) =
      ∑ s ∈ range L, ∑ y'' ∈ univ.filter (fun y'' : ι → ZMod n ↦
          blockCorner L j y'' = y'' ∧ blockCorner L (j + 1) y'' = y'),
        (if (c.1.1.1 : ℕ) = j then blockLineSum L j (Ψ c) μ'
          (y'' + (s * L ^ j) • (Pi.single μ' 1 : ι → ZMod n)) • b c else 0) := fun c ↦ by
    by_cases h : (c.1.1.1 : ℕ) = j
    · rw [ite_eq_left (by omega), blockLineSum_succ_eq hL hLn, sum_smul]
      simp only [ite_eq_left h, sum_smul]
    · rw [ite_eq_right (by omega)]
      simp only [ite_eq_right h, sum_const_zero]
  rw [sum_congr rfl fun c _ ↦ hc c, sum_comm, smul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun y'' hy'' ↦ ?_
  have hcorner : blockCorner L j (y'' + (s * L ^ j) • (Pi.single μ' 1 : ι → ZMod n)) =
      y'' + (s * L ^ j) • (Pi.single μ' 1 : ι → ZMod n) := by
    rw [blockCorner_add_mul_pow_smul_single hL hLn', (mem_filter.1 hy'').2.1]
  exact sum_smul_blockLineSum_eq_smul_of_columns Ψ hfull b j hcorner μ'

omit [DecidableEq κ] in
/-- **The coarse data spread over the rows have norm at most that of the data**: with
`(ι_j b)(z, μ) = ∑_{c of level j, corner z, direction μ} b_c` (at most one term),
`∑_{μ, z} ‖(ι_j b)(z, μ)‖² ≤ ∑_{c of level j} ‖b_c‖²`. -/
theorem sum_norm_sum_ite_levelBond_sq_le
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → EuclideanSpace ℂ κ) (j : ℕ) :
    ∑ μ, ∑ z, ‖∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then b c else 0‖ ^ 2 ≤
      ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        if (c.1.1.1 : ℕ) = j then ‖b c‖ ^ 2 else 0 := by
  have hpt : ∀ μ z, ‖∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then b c else 0‖ ^ 2 ≤
      ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then ‖b c‖ ^ 2 else 0 := by
    intro μ z
    have h := norm_sum_smul_sq_le_card_mul univ
      (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
        if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then (1 : ℝ) else 0) b
    have hcard : #{c ∈ (univ : Finset (LevelBond (univ : Finset (ι → ZMod n)) L k Ω)) |
        (if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then (1 : ℝ) else 0) ≠ 0} ≤ 1 := by
      refine card_le_one.2 fun c hc c' hc' ↦ ?_
      simp only [mem_filter, mem_univ, true_and, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hc hc'
      exact levelBond_eq_of (hc.1.trans hc'.1.symm) (hc.2.1.trans hc'.2.1.symm)
        (hc.2.2.trans hc'.2.2.symm)
    simp only [ite_smul, one_smul, zero_smul, ite_pow, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_mul, one_mul, zero_mul] at h
    refine h.trans ?_
    calc (#{c ∈ (univ : Finset (LevelBond (univ : Finset (ι → ZMod n)) L k Ω)) |
          (if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then (1 : ℝ) else 0) ≠ 0} : ℝ) *
          ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
            (if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then ‖b c‖ ^ 2 else 0)
        ≤ 1 * ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
            (if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then ‖b c‖ ^ 2 else 0) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (sum_nonneg fun c _ ↦ by split_ifs <;> positivity)
      _ = _ := one_mul _
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun z _ ↦ hpt μ z).trans_eq ?_
  rw [sum_comm]
  simp only [sum_comm (γ := ι → ZMod n)]
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hj : (c.1.1.1 : ℕ) = j
  · rw [ite_eq_left hj, sum_eq_single c.1.2 (fun μ _ hμ ↦ sum_eq_zero fun z _ ↦
      ite_eq_right fun h ↦ hμ h.2.2.symm) (by simp),
      sum_eq_single c.1.1.2 (fun z _ hz ↦ ite_eq_right fun h ↦ hz h.2.1.symm) (by simp)]
    exact ite_eq_left ⟨hj, rfl, rfl⟩
  · rw [ite_eq_right hj]
    exact sum_eq_zero fun μ _ ↦ sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hj h.1

omit [DecidableEq κ] in
/-- **The error of a lift by columns has norm at most `L⁻¹`** (RS17 (14.12)): for
`E = S⁻¹ Q J₀ - I`, `(S⁻¹ Q J₀ b)(c) = m_c^{-(d+2)} (Q_{j(c)} J₀ b)(c)`, under the separation
(14.10), `‖E b‖²_F ≤ L⁻² ‖b‖²_F` with `‖b‖²_F = ∑_c m_c^d ‖b_c‖²`, `m_c = L^{j(c)}`, uniformly in
the volume, the depth and the domains. -/
theorem sum_mul_norm_inv_smul_levelLineSum_sub_sq_le (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (Ψ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → (ι → ZMod n) → ℝ)
    (hsupp : ∀ c μ x, Ψ c μ x ≠ 0 → blockCorner L c.1.1.1 x = c.1.1.2 ∨
      blockCorner L c.1.1.1 x =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
    (hlow : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c'.1.1.1 : ℕ) < c.1.1.1 →
      blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 = 0)
    (hfull : ∀ c y μ, blockCorner L c.1.1.1 y = y → blockLineSum L c.1.1.1 (Ψ c) μ y =
      if y = c.1.1.2 ∧ μ = c.1.2 then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → 𝔼) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x μ, euclideanField v (x, μ) = ∑ c, Ψ c μ x • b c) :
    ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          ‖(((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ •
            levelLineSum o L c.1.1.1 1 v c.1.1.2 c.1.2 - b c‖ ^ 2 ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set u : ℕ → (ι → ZMod n) → ι → 𝔼 := fun j z μ ↦
    ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      if (c.1.1.1 : ℕ) = j ∧ c.1.1.2 = z ∧ c.1.2 = μ then b c else 0 with hu
  set W : ℕ → (ι → ZMod n) → ι → 𝔼 := fun j y μ ↦ ∑ s ∈ range L,
    ∑ y'' ∈ univ.filter (fun y'' : ι → ZMod n ↦
      blockCorner L j y'' = y'' ∧ blockCorner L (j + 1) y'' = y),
      u j (y'' + (s * L ^ j) • (Pi.single μ 1 : ι → ZMod n)) μ with hW
  set G : ℕ → (ι → ZMod n) → ι → ℝ := fun i y μ ↦ if i = 0 then 0 else
    ((L : ℝ) ^ (i - 1)) ^ Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 4))⁻¹ *
      ‖W (i - 1) y μ‖ ^ 2 with hG
  have hG0 : ∀ i y μ, 0 ≤ G i y μ := fun i y μ ↦ by
    simp only [hG]
    split_ifs
    · exact le_rfl
    · positivity
  -- each error term is `G` at its bond
  have hterm : ∀ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι *
        ‖(((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ •
          levelLineSum o L c'.1.1.1 1 v c'.1.1.2 c'.1.2 - b c'‖ ^ 2 =
        G c'.1.1.1 c'.1.1.2 c'.1.2 := by
    intro c'
    have hm : (0 : ℝ) < ((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) := by positivity
    have hsub := levelLineSum_sub_smul_eq_of_columns o hgeom hϱ hsep Ψ hsupp hlow hfull b v hv c'
    rw [show (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ •
        levelLineSum o L c'.1.1.1 1 v c'.1.1.2 c'.1.2 - b c' =
        (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ •
          (levelLineSum o L c'.1.1.1 1 v c'.1.1.2 c'.1.2 -
            ((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) • b c') by
      rw [smul_sub, inv_smul_smul₀ hm.ne'], hsub]
    have hk := c'.1.1.1.isLt
    rcases hc : (c'.1.1.1 : ℕ) with _ | j
    · simp [hG]
    · rw [sum_ite_smul_blockLineSum_succ_eq hgeom Ψ hfull b (by omega) c'.1.1.2 c'.1.2]
      simp only [hG, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (by positivity)), abs_of_pos (by positivity)]
      have hscal : ∀ t : ℝ, ((L : ℝ) ^ (j + 1)) ^ Fintype.card ι *
          ((((L : ℝ) ^ (j + 1)) ^ (Fintype.card ι + 2))⁻¹ *
            (((L : ℝ) ^ j) ^ (Fintype.card ι + 2) * t)) ^ 2 =
          ((L : ℝ) ^ j) ^ Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 4))⁻¹ * t ^ 2 :=
        fun t ↦ by
          rw [pow_succ]
          field_simp
          ring
      rw [hscal]
  -- the bound of one level
  have hlev : ∀ j < k, ∑ y, ∑ μ, G (j + 1) y μ ≤ ((L : ℝ) ^ 2)⁻¹ *
      ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        if (c.1.1.1 : ℕ) = j then ((L : ℝ) ^ j) ^ Fintype.card ι * ‖b c‖ ^ 2 else 0 := by
    intro j hj
    have hLn : L ^ (j + 1) ∣ n := (pow_dvd_pow L (by omega)).trans hgeom.pow_dvd
    have hJ : ∀ μ, ∑ y, ‖W j y μ‖ ^ 2 ≤ (L : ℝ) ^ (Fintype.card ι + 2) * ∑ z, ‖u j z μ‖ ^ 2 :=
      fun μ ↦ (sum_norm_sum_sum_subCorner_sq_le hL hLn (fun z ↦ u j z μ) μ).trans
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ ↦ sq_nonneg _) (by positivity))
    have hU := sum_norm_sum_ite_levelBond_sq_le b j
    calc ∑ y, ∑ μ, G (j + 1) y μ
        = ((L : ℝ) ^ j) ^ Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 4))⁻¹ *
            ∑ μ, ∑ y, ‖W j y μ‖ ^ 2 := by
          simp only [hG, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [sum_comm, mul_sum]
          simp only [mul_sum]
      _ ≤ ((L : ℝ) ^ j) ^ Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι + 4))⁻¹ *
            ∑ μ, (L : ℝ) ^ (Fintype.card ι + 2) * ∑ z, ‖u j z μ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun μ _ ↦ hJ μ) (by positivity)
      _ = ((L : ℝ) ^ 2)⁻¹ * (((L : ℝ) ^ j) ^ Fintype.card ι *
            ∑ μ, ∑ z, ‖u j z μ‖ ^ 2) := by
          rw [← mul_sum]
          field_simp
          ring
      _ ≤ ((L : ℝ) ^ 2)⁻¹ * (((L : ℝ) ^ j) ^ Fintype.card ι *
            ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
              if (c.1.1.1 : ℕ) = j then ‖b c‖ ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by positivity))
            (by positivity)
      _ = _ := by
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  have hsum_le : ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      G c'.1.1.1 c'.1.1.2 c'.1.2 ≤ ∑ i ∈ range (k + 1), ∑ y, ∑ μ, G i y μ := by
    calc ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, G c'.1.1.1 c'.1.1.2 c'.1.2
        ≤ ∑ r : (Fin (k + 1) × (ι → ZMod n)) × ι, G r.1.1 r.1.2 r.2 := by
          rw [← Finset.sum_subtype (univ.filter fun r : (Fin (k + 1) × (ι → ZMod n)) × ι ↦
            IsLevelBond univ L k Ω r.1.1 r.1.2 r.2) (fun r ↦ by simp)
            (fun r ↦ G r.1.1 r.1.2 r.2)]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ ↦ hG0 _ _ _
      _ = ∑ i ∈ range (k + 1), ∑ y, ∑ μ, G i y μ := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          exact Fin.sum_univ_eq_sum_range (fun i ↦ ∑ y, ∑ μ, G i y μ) (k + 1)
  calc ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          ‖(((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ •
            levelLineSum o L c.1.1.1 1 v c.1.1.2 c.1.2 - b c‖ ^ 2
      = ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, G c'.1.1.1 c'.1.1.2 c'.1.2 :=
        sum_congr rfl fun c' _ ↦ hterm c'
    _ ≤ ∑ i ∈ range (k + 1), ∑ y, ∑ μ, G i y μ := hsum_le
    _ = ∑ j ∈ range k, ∑ y, ∑ μ, G (j + 1) y μ := by
        rw [sum_range_succ']
        have h0 : ∑ y, ∑ μ, G 0 y μ = 0 := by simp [hG]
        rw [h0, add_zero]
    _ ≤ ∑ j ∈ range k, ((L : ℝ) ^ 2)⁻¹ * ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          if (c.1.1.1 : ℕ) = j then ((L : ℝ) ^ j) ^ Fintype.card ι * ‖b c‖ ^ 2 else 0 :=
        sum_le_sum fun j hj ↦ hlev j (mem_range.1 hj)
    _ ≤ ∑ j ∈ range (k + 1), ((L : ℝ) ^ 2)⁻¹ *
          ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
            if (c.1.1.1 : ℕ) = j then ((L : ℝ) ^ j) ^ Fintype.card ι * ‖b c‖ ^ 2 else 0 :=
        sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ mem_range.2 ((mem_range.1 hx).trans (Nat.lt_succ_self k)))
          fun j _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun c _ ↦ by
            split_ifs <;> positivity)
    _ = ((L : ℝ) ^ 2)⁻¹ * ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun c _ ↦ ?_
        rw [sum_ite_eq]
        exact ite_eq_left (mem_range.2 c.1.1.1.isLt)

/-- **The unit columns are lift columns at depth zero** (witness of the column hypotheses of the
error bound): for `k = 0` every bond of the levels is a link `(y, μ)`, and its unit column
`1_{(y, μ)}` lies in its block, reads `1 = m^{d+2}` on its own row and `0` on the others. -/
theorem exists_columns_hyps_depth_zero (L : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) :
    ∃ Ψ : LevelBond (univ : Finset (ι → ZMod n)) L 0 Ω → ι → (ι → ZMod n) → ℝ,
      (∀ c, Ψ c c.1.2 c.1.1.2 = 1) ∧
      (∀ c μ x, Ψ c μ x ≠ 0 → blockCorner L c.1.1.1 x = c.1.1.2 ∨
        blockCorner L c.1.1.1 x =
          c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) ∧
      (∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L 0 Ω, (c'.1.1.1 : ℕ) < c.1.1.1 →
        blockLineSum L c'.1.1.1 (Ψ c) c'.1.2 c'.1.1.2 = 0) ∧
      (∀ c y μ, blockCorner L c.1.1.1 y = y → blockLineSum L c.1.1.1 (Ψ c) μ y =
        if y = c.1.1.2 ∧ μ = c.1.2 then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)
        else 0) := by
  have hj : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L 0 Ω, (c.1.1.1 : ℕ) = 0 := fun c ↦ by
    have := c.1.1.1.isLt
    omega
  have hbc : ∀ x : ι → ZMod n, blockCorner L 0 x = x := fun x ↦ by
    funext μ
    simp [blockCorner]
  refine ⟨fun c μ x ↦ if μ = c.1.2 ∧ x = c.1.1.2 then 1 else 0, fun c ↦ by simp, ?_, ?_, ?_⟩
  · intro c μ x hx
    left
    rw [hj c, hbc]
    by_contra h
    exact hx (ite_eq_right fun h' ↦ h h'.2)
  · intro c c' h
    rw [hj c, hj c'] at h
    exact absurd h (lt_irrefl 0)
  · intro c y μ _
    rw [hj c]
    simp only [blockLineSum, hbc, pow_zero, one_pow, range_one, sum_singleton, zero_smul,
      add_zero]
    rw [filter_eq' univ y, ite_eq_left (mem_univ y), sum_singleton]
    by_cases h : y = c.1.1.2 ∧ μ = c.1.2
    · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
    · rw [ite_eq_right fun h' ↦ h ⟨h'.2, h'.1⟩, ite_eq_right h]

end LatticeGauge.Multiscale
