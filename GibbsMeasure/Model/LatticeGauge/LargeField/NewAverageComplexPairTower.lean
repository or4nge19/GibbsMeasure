/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairKernelLocal
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartOfChart

/-!
# Composites of one-step kernels along the levels of the tower

The one-step bound of the linear part of a blocking step in the kernel form of T. Bałaban, CMP 98
(1985), 17, (139)-(140) (line sums of the fine field plus `ε` times the double-block sum), iterated
from level `K` down to level `i` on link sets closed under the double blocks.

* `exists_mem_of_doubleBlockLinks_closed`: on link sets closed under the double blocks, a member at
  a level `i ≤ m ≤ K` gives a member at level `K`;
* `norm_le_prod_mul_of_lineSumKernelBound_of_closed`: the rows, `∏ (L + 2 d ε_e)`;
* `sum_norm_le_prod_mul_of_lineSumKernelBound_of_closed`: the columns,
  `∏ L^{-d} (L + 2 d ε_e)`;
* `norm_fderiv_stepChartAt_composite_le_of_kernel`: the same for the linear parts of the pair
  charts `stepChartAt S` of ANY two-argument step `S` whose one-step linear parts have the kernel
  bound at complex backgrounds small on the double blocks (a hypothesis on `S`);
* `exists_norm_fderiv_contourFamily_pairChart_composite_le`: its instance at the new average of
  CMP 109 (0.4) (`stepNewAverageUnits contourFamily`), the one-step bound proved;
* `exists_fderiv_stepChartAt_stepNewAverageUnits_eq_stepBlockSumAverage` (and its component form
  `exists_fderiv_stepChartAt_apply_eq_stepBlockSumAverage`): on the same
  (0.4) map, at Hermitian backgrounds with loops near `1`, the linear part of one step of the pair
  chart on Hermitian directions is the block-sum average `stepBlockSumAverage`, the step of
  `towerBlockSumAverage`.

The first two are stated for an arbitrary family of fields `v m` with the one-step kernel bound at
every level: they read no averaging map, and apply to the linear parts of the steps of any block
average that has that bound (decreasing induction on the level, one level by
`norm_le_of_lineSumKernelBound` and `sum_filter_norm_le_of_lineSumKernelBound` at the field cut to
`P (m + 1)`, `lineLink_mem_doubleBlockLinks`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **A member of a link set closed under the double blocks reaches the finest level**: if the
double block of every `c ∈ P m` lies in `P (m + 1)` (`i ≤ m < K`), a member of `P m` at a level
`i ≤ m ≤ K` gives a member of `P K` (the lines of a block lie in its double block,
`lineLink_mem_doubleBlockLinks`). -/
theorem exists_mem_of_doubleBlockLinks_closed {N : ℕ} [NeZero N] {i K : ℕ}
    (P : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → Prop)
    (hP : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, P (m + 1) l)
    {m : ℕ} (him : i ≤ m) (hmK : m ≤ K) {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hc : P m c) : ∃ l, P K l := by
  have H : ∀ n, m ≤ n → n ≤ K → ∃ l, P n l := by
    intro n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ ↦ ⟨c, hc⟩
    | succ n hmn ih =>
      intro hnK
      obtain ⟨l, hl⟩ := ih (by omega)
      exact ⟨_, hP n (by omega) (by omega) l hl _
        (lineLink_mem_doubleBlockLinks l (torusBlockIndex_torusBlockCenter l.site)
          (t := 0) (NeZero.pos L))⟩
  exact H K hmK le_rfl

/-- **Rows of a composite of line-sum kernels on link sets closed under the double blocks**
(the kernel form of T. Bałaban, CMP 98 (1985), 17, (139)-(140), iterated over the levels; no
averaging map is read): let `P m` be sets of links of level `m` such that the double block of every
`c ∈ P m` lies in `P (m + 1)` (`i ≤ m < K`), and let `v m` be fields on the links of level `m` with
`‖v m c‖ ≤ L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖v (m + 1) ⟨x + t e_μ, μ⟩‖ +
ε m L^{-d} ∑_{b ∈ B(c₋) ∪ B(c₊)} ‖v (m + 1) b‖` at every `c ∈ P m`. If `‖v K‖ ≤ B` on `P K`, then
`‖v m c‖ ≤ ∏_{m ≤ e < K} (L + 2 d ε e) B` on `P m` for `i ≤ m ≤ K`. -/
theorem norm_le_prod_mul_of_lineSumKernelBound_of_closed {E : Type*} [SeminormedAddCommGroup E]
    {N : ℕ} [NeZero N] {i K : ℕ}
    (P : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → Prop)
    (hP : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, P (m + 1) l)
    (v : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → E) {ε : ℕ → ℝ}
    (hε : ∀ m, 0 ≤ ε m)
    (hv : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ‖v m c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
            ∑ t ∈ range L, ‖v (m + 1) ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
        ε m * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖v (m + 1) l‖))
    {B : ℝ} (hB : ∀ l, P K l → ‖v K l‖ ≤ B) {m : ℕ} (him : i ≤ m) (hmK : m ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) (hc : P m c) :
    ‖v m c‖ ≤ (∏ e ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * ε e)) * B := by
  revert c
  revert him
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _ c hc
    rw [Ico_self, prod_empty, one_mul]
    exact hB c hc
  | of_succ m hmK ih =>
    intro him c hc
    have ih' := ih (by omega)
    have hlam0 : ∀ e, 0 ≤ (L : ℝ) + 2 * Fintype.card ι * ε e := fun e ↦ by
      have := hε e
      positivity
    have hB0 : 0 ≤ B := by
      obtain ⟨l, hl⟩ := exists_mem_of_doubleBlockLinks_closed P hP him hmK.le hc
      exact (norm_nonneg _).trans (hB l hl)
    have hB'0 : 0 ≤ (∏ e ∈ Ico (m + 1) K, ((L : ℝ) + 2 * Fintype.card ι * ε e)) * B :=
      mul_nonneg (prod_nonneg fun e _ ↦ hlam0 e) hB0
    classical
    obtain ⟨w, hw⟩ : ∃ w : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → E,
        w = fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
          if P (m + 1) l then v (m + 1) l else 0 := ⟨_, rfl⟩
    have hwB : ‖w‖ ≤ (∏ e ∈ Ico (m + 1) K, ((L : ℝ) + 2 * Fintype.card ι * ε e)) * B := by
      refine (pi_norm_le_iff_of_nonneg hB'0).2 fun l ↦ ?_
      rw [hw]
      by_cases hl : P (m + 1) l
      · simp only [hl, ↓reduceIte]
        exact ih' l hl
      · simp only [hl, ↓reduceIte, norm_zero]
        exact hB'0
    have hwl : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
        ‖v (m + 1) l‖ = ‖w l‖ := fun l hl ↦ by
      rw [hw]
      simp only [hP m him hmK c hc l hl, ↓reduceIte]
    have hline : ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
          ∑ t ∈ range L, ‖v (m + 1) ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ =
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ :=
      sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦
        hwl _ (lineLink_mem_doubleBlockLinks c (mem_filter.1 hx).2 (mem_range.1 ht))
    have hdb : ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖v (m + 1) l‖ =
        ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖w l‖ :=
      sum_congr rfl hwl
    have hcw := hv m him hmK c hc
    rw [hline, hdb] at hcw
    have hstep : ∀ c' : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ‖(if c' = c then v m c else 0 : E)‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c'.site),
            ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c'.dir 1, c'.dir⟩‖ +
          ε m * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c', ‖w l‖) := by
      intro c'
      by_cases hc' : c' = c
      · simp only [hc', ↓reduceIte]
        exact hcw
      · simp only [hc', ↓reduceIte, norm_zero]
        have := hε m
        positivity
    have hv' := norm_le_of_lineSumKernelBound (L := L) (M := towerSize L N m) (hε m) (w := w)
      (v := fun c' ↦ if c' = c then v m c else 0) hstep
    have h1 : ‖v m c‖ ≤ ‖fun c' : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
        if c' = c then v m c else 0‖ := by
      have h := norm_le_pi_norm (fun c' : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
        if c' = c then v m c else 0) c
      simp only [↓reduceIte] at h
      exact h
    rw [prod_eq_prod_Ico_succ_bot hmK, mul_assoc]
    exact h1.trans (hv'.trans (mul_le_mul_of_nonneg_left hwB (hlam0 m)))

/-- **Columns of a composite of line-sum kernels on link sets closed under the double blocks**
(the hypotheses of `norm_le_prod_mul_of_lineSumKernelBound_of_closed`, with a decidable `P`; no
averaging map is read):
`∑_{c ∈ P m} ‖v m c‖ ≤ ∏_{m ≤ e < K} L^{-d} (L + 2 d ε e) ∑_{l ∈ P K} ‖v K l‖` for `i ≤ m ≤ K`. -/
theorem sum_norm_le_prod_mul_of_lineSumKernelBound_of_closed {E : Type*}
    [SeminormedAddCommGroup E] {N : ℕ} [NeZero N] {i K : ℕ}
    (P : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → Prop)
    [∀ m, DecidablePred (P m)]
    (hP : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, P (m + 1) l)
    (v : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → E) {ε : ℕ → ℝ}
    (hε : ∀ m, 0 ≤ ε m)
    (hv : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ‖v m c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
            ∑ t ∈ range L, ‖v (m + 1) ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
        ε m * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖v (m + 1) l‖))
    {m : ℕ} (him : i ≤ m) (hmK : m ≤ K) :
    ∑ c ∈ univ.filter (P m), ‖v m c‖ ≤
      (∏ e ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ((L : ℝ) + 2 * Fintype.card ι * ε e))) * ∑ l ∈ univ.filter (P K), ‖v K l‖ := by
  revert him
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _
    rw [Ico_self, prod_empty, one_mul]
  | of_succ m hmK ih =>
    intro him
    have ih' := ih (by omega)
    have hf0 : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((L : ℝ) + 2 * Fintype.card ι * ε m) := by
      have := hε m
      positivity
    classical
    obtain ⟨w, hw⟩ : ∃ w : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → E,
        w = fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
          if P (m + 1) l then v (m + 1) l else 0 := ⟨_, rfl⟩
    have hwl : ∀ c, P m c → ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c,
        ‖v (m + 1) l‖ = ‖w l‖ := fun c hc l hl ↦ by
      rw [hw]
      simp only [hP m him hmK c hc l hl, ↓reduceIte]
    have hstep : ∀ c, P m c → ‖v m c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
            ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
          ε m * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖w l‖) := by
      intro c hc
      have hline : ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
            ∑ t ∈ range L, ‖v (m + 1) ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ =
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
            ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ :=
        sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦
          hwl c hc _ (lineLink_mem_doubleBlockLinks c (mem_filter.1 hx).2 (mem_range.1 ht))
      have hdb : ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖v (m + 1) l‖ =
          ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖w l‖ :=
        sum_congr rfl (hwl c hc)
      have hcw := hv m him hmK c hc
      rw [hline, hdb] at hcw
      exact hcw
    have h1 := sum_filter_norm_le_of_lineSumKernelBound (L := L) (M := towerSize L N m) (hε m)
      (P m) (w := w) (v := v m) hstep
    have hw1 : ∑ l, ‖w l‖ = ∑ l ∈ univ.filter (P (m + 1)), ‖v (m + 1) l‖ := by
      rw [sum_filter, hw]
      refine sum_congr rfl fun l _ ↦ ?_
      by_cases hl : P (m + 1) l
      · simp only [hl, ↓reduceIte]
      · simp only [hl, ↓reduceIte, norm_zero]
    rw [hw1] at h1
    rw [prod_eq_prod_Ico_succ_bot hmK, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left ih' hf0)

section Charts

variable {A : Type*} [CStarAlgebra A]

/-- **The composite of the linear parts of the pair charts of a two-argument step, along the
levels** (MAP-GENERIC: reduction of the composite bound to the one-step kernel bound of the step;
no averaging map is fixed). For a two-argument step `S`, a radius `ρ₀` and a coefficient `ε ρ ≥ 0`,
assume (`hS`) that on every torus `M ≥ M₀`, at every coarse link `c` and every complex background
`Y` with `‖Y_l‖ ≤ ρ ≤ ρ₀` on the double block of `c`, the derivative at `z = 0` of the pair chart
`z ↦ stepChartAt S M Y z c` has the line-sum kernel bound (the form of CMP 98 (139)-(140)) with
coefficient `ε ρ`. Then on the tower `N ≥ M₀`, on link sets `P m` closed under the double blocks,
with backgrounds `Y (m + 1)` bounded by `ρ m ≤ ρ₀` on the double blocks of `P m`, the composite
`v m c = D_{m, c} (v (m + 1))` has the rows `∏_{m ≤ e < K} (L + 2 d ε (ρ e))` and the columns
`∏_{m ≤ e < K} L^{-d} (L + 2 d ε (ρ e))` (`norm_le_prod_mul_of_lineSumKernelBound_of_closed`,
`sum_norm_le_prod_mul_of_lineSumKernelBound_of_closed`). The premises `hρ0`, `hρ` range over ALL
levels `m`, not only `i ≤ m < K` (`hε` ranges over the radii `ρ ≥ 0`): radii that grow outside
`[i, K)` can be truncated there (the conclusion reads `ρ e` only for `m ≤ e < K`). Instance with
`hS` proved: the new average of CMP 109 (0.4)
(`exists_norm_fderiv_contourFamily_pairChart_composite_le`). Owed: an instance at the plain average
of CMP 109 (0.12) (`complexBlockAverage`). Its raw chart is not the step for it: the linear part of
that average at the flat field also reads the contour means
(`hasDerivAt_coe_complexBlockAverage_expField_smul_eq_pathSum`). The owed instance is the
NORMALISED step on (0.12): `stepNewAverageOf` at `complexBlockAverage` with the averaged contour
transport `complexContourTransport`, already a two-argument step (`stepNewAverageOf_self`); its
chart is `straighteningStep` (`stepNewCoordOf_complexContourTransport`), `toTraceless` of
`-i seriesLog`, on `Matrix n n ℂ` only. The premise `hS` reads the chart `stepChartAt S` instead
(`-i localLog`, no traceless projection, any C⋆-algebra), and no theorem relates `stepChartAt` to
`straighteningStep`: the composite bound at (0.12) is to be obtained from the map-free rows
(`norm_le_prod_mul_of_lineSumKernelBound_of_closed`,
`sum_norm_le_prod_mul_of_lineSumKernelBound_of_closed`) with the one-step kernel bound of
`straighteningStep`, not through this theorem. That one-step bound is not proved here. -/
theorem norm_fderiv_stepChartAt_composite_le_of_kernel {M₀ : ℕ} {ρ₀ : ℝ} {ε : ℝ → ℝ}
    (hε : ∀ ρ, 0 ≤ ρ → 0 ≤ ε ρ)
    (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (hS : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
      (Y : LatticeLink (ι → ZMod (L * M)) ι → A) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
      (∀ l ∈ LargeField.doubleBlockLinks L M c, ‖Y l‖ ≤ ρ) →
      ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
        ‖fderiv ℂ (fun z ↦ stepChartAt S M Y z c) 0 w‖ ≤
          ((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
            ε ρ * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖))
    (N : ℕ) [NeZero N] (hN : M₀ ≤ N) (i K : ℕ)
    (P : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → Prop)
    [∀ m, DecidablePred (P m)]
    (hP : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, P (m + 1) l)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (ρ : ℕ → ℝ)
    (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : ∀ m, ρ m ≤ ρ₀)
    (hY : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖Y (m + 1) l‖ ≤ ρ m)
    (v : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A)
    (hv : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      v m c = fderiv ℂ (fun z ↦ stepChartAt S (towerSize L N m) (Y (m + 1)) z c) 0
        (v (m + 1))) :
    (∀ m, i ≤ m → m ≤ K → ∀ c, P m c → ∀ B : ℝ, (∀ l, P K l → ‖v K l‖ ≤ B) →
      ‖v m c‖ ≤ (∏ e ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * ε (ρ e))) * B) ∧
    ∀ m, i ≤ m → m ≤ K →
      ∑ c ∈ univ.filter (P m), ‖v m c‖ ≤
        (∏ e ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ((L : ℝ) + 2 * Fintype.card ι * ε (ρ e)))) * ∑ l ∈ univ.filter (P K), ‖v K l‖ := by
  have hkb : ∀ m, i ≤ m → m < K → ∀ c, P m c →
      ‖v m c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N m) x = c.site),
            ∑ t ∈ range L, ‖v (m + 1) ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
        ε (ρ m) * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖v (m + 1) l‖) := by
    intro m him hmK c hc
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    rw [hv m him hmK c hc]
    exact hS (towerSize L N m) hM c (Y (m + 1)) (ρ m) (hρ0 m) (hρ m)
      (hY m him hmK c hc) (v (m + 1))
  have hε' : ∀ e, 0 ≤ ε (ρ e) := fun e ↦ hε _ (hρ0 e)
  exact ⟨fun m him hmK c hc B hB ↦ norm_le_prod_mul_of_lineSumKernelBound_of_closed P hP v
      (ε := fun e ↦ ε (ρ e)) hε' hkb hB him hmK c hc,
    fun m him hmK ↦ sum_norm_le_prod_mul_of_lineSumKernelBound_of_closed P hP v
      (ε := fun e ↦ ε (ρ e)) hε' hkb him hmK⟩

variable (A) in
/-- **The composite along the levels for the new average of CMP 109 (0.4)** (the DEFAULT map:
`stepNewAverageUnits contourFamily`, the new average of CMP 98 (63), (89) built on the
double-contour block average (0.4); not the plain average (0.12)): for `L ≥ 2` and
finite-dimensional `A` there is `r > 0` such that for every threshold `M₀` of the flat step, every
tower `N ≥ M₀`, link sets `P m` closed under the double blocks and complex backgrounds `Y (m + 1)`
with `‖Y (m + 1) l‖ ≤ ρ m ≤ r / 4` on the double blocks of `P m`, the composite of the linear parts
of the pair charts has the rows `∏_{m ≤ e < K} (L + 2 d ε_e)` and the columns
`∏_{m ≤ e < K} L^{-d} (L + 2 d ε_e)`, `ε_e = (8 / r²) ρ e L^d`
(`norm_fderiv_stepChartAt_composite_le_of_kernel` with the one-step bound
`exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock`). -/
theorem exists_norm_fderiv_contourFamily_pairChart_composite_le [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ r > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (N : ℕ) [NeZero N], M₀ ≤ N → ∀ (i K : ℕ)
        (P : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → Prop)
        [∀ m, DecidablePred (P m)],
        (∀ m, i ≤ m → m < K → ∀ c, P m c →
          ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, P (m + 1) l) →
        ∀ (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (ρ : ℕ → ℝ),
        (∀ m, 0 ≤ ρ m) → (∀ m, ρ m ≤ r / 4) →
        (∀ m, i ≤ m → m < K → ∀ c, P m c →
          ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, ‖Y (m + 1) l‖ ≤ ρ m) →
        ∀ v : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A,
        (∀ m, i ≤ m → m < K → ∀ c, P m c →
          v m c = fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits contourFamily L)
            (towerSize L N m) (Y (m + 1)) z c) 0 (v (m + 1))) →
        (∀ m, i ≤ m → m ≤ K → ∀ c, P m c → ∀ B : ℝ, (∀ l, P K l → ‖v K l‖ ≤ B) →
          ‖v m c‖ ≤ (∏ e ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι *
            (8 / r ^ 2 * ρ e * (L : ℝ) ^ Fintype.card ι))) * B) ∧
        ∀ m, i ≤ m → m ≤ K →
          ∑ c ∈ univ.filter (P m), ‖v m c‖ ≤
            (∏ e ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ * ((L : ℝ) + 2 * Fintype.card ι *
              (8 / r ^ 2 * ρ e * (L : ℝ) ^ Fintype.card ι)))) *
              ∑ l ∈ univ.filter (P K), ‖v K l‖ := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_fderiv_contourFamily_pairChart_apply_le_of_doubleBlock (ι := ι) A hL
  refine ⟨r, hr, fun M₀ hM₀ N _ hN i K P _ hP Y ρ hρ0 hρ hY v hv ↦ ?_⟩
  have hε : ∀ ρ' : ℝ, 0 ≤ ρ' → 0 ≤ 8 / r ^ 2 * ρ' * (L : ℝ) ^ Fintype.card ι :=
    fun ρ' h ↦ by positivity
  exact norm_fderiv_stepChartAt_composite_le_of_kernel (ρ₀ := r / 4) hε
    (stepNewAverageUnits contourFamily L)
    (fun M _ hM c Y' ρ' h0 h1 hY' w ↦ H M₀ hM₀ M hM c Y' ρ' h0 h1 hY' w)
    N hN i K P hP Y ρ hρ0 hρ hY v hv

end Charts

section Germ

open Complex NormedSpace Filter Topology

variable {A : Type*} [CStarAlgebra A]

/-- **The new average of CMP 109 (0.4) at a unitary background is the root average** (the DEFAULT
map: `stepNewAverageUnits` on `unitBlockAverage`): where the loops of the background are in the
ball on which `log` is `i` times the argument, `S(W₀, W₀)_c` is the unit of the double-contour
average `M(W₀)_c` (`coe_stepNewAverageUnits_toUnits`, `stepNewAverage_self`). -/
theorem stepNewAverageUnits_toUnits_self_of_loops {ρ : ℝ} (hρ : 0 < ρ)
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
    (W₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) :
    stepNewAverageUnits F L M (Unitary.toUnits ∘ W₀) (Unitary.toUnits ∘ W₀) c =
      Unitary.toUnits (torusBlockAverageMap L M W₀ c) := by
  refine Units.ext ((coe_stepNewAverageUnits_toUnits F L M harg W₀ W₀ c hloops
    (fun z n _ Γ _ ↦ by simp [hρ])).trans ?_)
  rw [Unitary.val_toUnits_apply, stepNewAverage_self]

/-- **The pair chart of the new average of CMP 109 (0.4) at a Hermitian background** (the DEFAULT
map): at `V₀ = exp (i Y₀)` with the loops of `V₀` in the ball on which `log` is `i` times the
argument, `stepChartAt (stepNewAverageUnits F L) M Y₀ z c` is
`-i log (S(V₀, e^{iz} V₀)_c M(V₀)_c⁻¹)`, `M` the double-contour average. -/
theorem stepChartAt_stepNewAverageUnits_eq_of_selfAdjoint {ρ : ℝ} (hρ : 0 < ρ)
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
    (W₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (hW₀ : ∀ l, W₀ l = selfAdjoint.expUnitary (Y₀ l))
    (hloops : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ)
    (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A)) z c =
      -(I • localLog ℂ A ((stepNewAverageUnits F L M (Unitary.toUnits ∘ W₀)
        (expField z * (Unitary.toUnits ∘ W₀)) c : A) *
          (((torusBlockAverageMap L M W₀ c)⁻¹ : unitary A) : A))) := by
  have hbg : expField (fun l ↦ (Y₀ l : A)) = Unitary.toUnits ∘ W₀ := by
    funext l
    refine Units.ext ?_
    simp only [coe_expField, Function.comp_apply, Unitary.val_toUnits_apply, hW₀,
      selfAdjoint.expUnitary_coe]
  rw [stepChartAt, hbg, stepNewAverageUnits_toUnits_self_of_loops hρ harg F W₀ c (hloops c),
    ← map_inv, Units.val_mul, Unitary.val_toUnits_apply]

/-- **The pair chart of the new average of CMP 109 (0.4) is holomorphic at `0`** (the DEFAULT map)
at a Hermitian background whose loops lie in a ball of holomorphy of `log` on which `log` is `i`
times the argument (`analyticAt_coe_stepNewAverageUnits`,
`stepChartAt_stepNewAverageUnits_eq_of_selfAdjoint`). -/
theorem analyticAt_stepChartAt_stepNewAverageUnits_of_selfAdjoint {ρ : ℝ} (hρ : 0 < ρ)
    (hlog : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ))
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
    (W₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (hW₀ : ∀ l, W₀ l = selfAdjoint.expUnitary (Y₀ l))
    (hloops : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) :
    AnalyticAt ℂ (stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A))) 0 := by
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  simp only [stepChartAt_stepNewAverageUnits_eq_of_selfAdjoint hρ harg F W₀ Y₀ hW₀ hloops]
  have hq0 : (stepNewAverageUnits F L M (Unitary.toUnits ∘ W₀)
      (expField 0 * (Unitary.toUnits ∘ W₀)) c : A) *
        (((torusBlockAverageMap L M W₀ c)⁻¹ : unitary A) : A) = 1 := by
    rw [expField_zero, one_mul, stepNewAverageUnits_toUnits_self_of_loops hρ harg F W₀ c
      (hloops c), Unitary.val_toUnits_apply, ← Submonoid.coe_mul, mul_inv_cancel,
      OneMemClass.coe_one]
  have hG : ∀ l, AnalyticAt ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      ((expField z * (Unitary.toUnits ∘ W₀)) l : A)) 0 := fun l ↦ by
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
      Unitary.val_toUnits_apply]
    exact (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
        (ι → ZMod (L * M)) ι ↦ A) l).analyticAt 0).fun_const_smul).mul analyticAt_const
  have hM := analyticAt_coe_stepNewAverageUnits F L M hlog
    (G := fun z ↦ expField z * (Unitary.toUnits ∘ W₀)) hG (by rw [expField_zero, one_mul]) c
    fun t ht ↦ by
      have e := coe_pathHolonomy_toUnits (Pi.single · 1) W₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2)
      exact (congrArg (fun a : A ↦ ‖a - 1‖) e).trans_lt (hloops c t ht)
  exact ((localLog_spec ℂ A).1.comp_of_eq (hM.mul analyticAt_const) hq0).fun_const_smul.fun_neg

/-- **On Hermitian directions near `0` the pair chart of the new average of CMP 109 (0.4) is the
coordinate of the new average** (the DEFAULT map): at a Hermitian background `V₀ = exp (i Y₀)`
whose loops lie in the ball of the local logarithm and in the ball of analyticity of the argument,
`stepChartAt (stepNewAverageUnits F L) M Y₀ Y' = stepNewCoord F L M V₀ Y'` for Hermitian `Y'` near
`0` (`coe_stepNewAverageUnits_toUnits`; the one-step form of `exists_towerNewCoordC`). -/
theorem eventually_stepChartAt_stepNewAverageUnits_eq_stepNewCoord {ρ r₁ : ℝ} (hρ : 0 < ρ)
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
    (H : ∀ {f : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) → unitary A}
      {p₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r₁ →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (W₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (Y₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (hW₀ : ∀ l, W₀ l = selfAdjoint.expUnitary (Y₀ l))
    (hloops : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ)
    (hloops₁ : ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r₁) :
    ∀ᶠ Y' in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A),
      stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A)) (fun l ↦ (Y' l : A)) =
        fun c ↦ (stepNewCoord F L M W₀ Y' c : A) := by
  have hW (l : LatticeLink (ι → ZMod (L * M)) ι) : AnalyticAt ℝ
      (fun Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A ↦ (twistField W₀ Y' l : A)) 0 :=
    analyticAt_coe_twistField W₀ l 0
  have hl : ∀ᶠ Y' in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A),
      ∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (twistField W₀ Y') (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
    refine eventually_all.2 fun c ↦ (eventually_all_finset _).2 fun t ht ↦ ?_
    have hc := ((analyticAt_coe_pathHolonomy (Pi.single · 1) hW (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2)).continuousAt.sub
        (continuousAt_const (y := (1 : A)))).norm
    refine hc.eventually (gt_mem_nhds ?_)
    simp only [Pi.sub_apply, twistField_zero]
    exact hloops c t ht
  have hr : ∀ᶠ Y' in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A),
      ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1) (twistField W₀ Y') (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L M z) Γ)⁻¹ :
            unitary A) : A) - 1‖ < ρ := by
    refine eventually_all.2 fun z ↦ (eventually_all_finset _).2 fun n _ ↦
      (eventually_all_finset _).2 fun Γ _ ↦ ?_
    have hc := (((analyticAt_coe_pathHolonomy (Pi.single · 1) hW
      (torusBlockCenter L M z) Γ).continuousAt.mul
        (continuousAt_const (y := (((pathHolonomy (Pi.single · 1)
          W₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A)))).sub
            (continuousAt_const (y := (1 : A)))).norm
    refine (hc.eventually (gt_mem_nhds (show _ < ρ by
      simp only [Pi.sub_apply, Pi.mul_apply, twistField_zero]
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, sub_self, norm_zero]
      exact hρ))).mono fun Y' hY' ↦ ?_
    simpa only [Pi.sub_apply, Pi.mul_apply, Submonoid.coe_mul] using hY'
  have hq : ∀ᶠ Y' in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A),
      ∀ c : LatticeLink (ι → ZMod M) ι,
        ‖((stepNewAverage F L M W₀ (twistField W₀ Y') c * (torusBlockAverageMap L M W₀ c)⁻¹ :
          unitary A) : A) - 1‖ < ρ := by
    refine eventually_all.2 fun c ↦ ?_
    have hN : AnalyticAt ℝ (fun Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A ↦
        (stepNewAverage F L M W₀ (twistField W₀ Y') c : A)) 0 :=
      analyticAt_coe_stepNewAverage_of_arg F L M (fun hf h₀ ↦ H hf h₀) hW (twistField_zero W₀) c
        (hloops₁ c)
    have hc := ((hN.continuousAt.mul (continuousAt_const (y :=
      (((torusBlockAverageMap L M W₀ c)⁻¹ : unitary A) : A)))).sub
        (continuousAt_const (y := (1 : A)))).norm
    refine (hc.eventually (gt_mem_nhds (show _ < ρ by
      simp only [Pi.sub_apply, Pi.mul_apply, twistField_zero, stepNewAverage_self]
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, sub_self, norm_zero]
      exact hρ))).mono fun Y' hY' ↦ ?_
    simpa only [Pi.sub_apply, Pi.mul_apply, Submonoid.coe_mul] using hY'
  filter_upwards [hl, hr, hq] with Y' hlY hrY hqY
  funext c
  have htw : expField (fun l ↦ (Y' l : A)) * (Unitary.toUnits ∘ W₀) =
      Unitary.toUnits ∘ twistField W₀ Y' := by
    funext l
    refine Units.ext ?_
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
      Unitary.val_toUnits_apply, twistField, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
  rw [stepChartAt_stepNewAverageUnits_eq_of_selfAdjoint hρ harg F W₀ Y₀ hW₀ hloops, htw,
    coe_stepNewAverageUnits_toUnits F L M harg W₀ (twistField W₀ Y') c (hlY c) hrY,
    ← Submonoid.coe_mul, harg _ (hqY c), smul_smul, I_mul_I, neg_one_smul, neg_neg]
  rfl

variable (A) in
/-- **K4, the one-step germ, on the (0.4) map**: there is `r > 0`, depending on `ι` and `A` only,
such that for every choice of contours `F`, every torus and every Hermitian background `Y₀` whose
loops of `exp (i Y₀)` are within `r` of `1`, the `ℂ`-derivative at `0` of the pair chart of the new
average of CMP 109 (0.4) (`stepChartAt (stepNewAverageUnits F L) M Y₀`, the DEFAULT map), on a
Hermitian direction `Y`, is the block-sum average `stepBlockSumAverage F (exp (i Y₀)) Y` of that
map (the one-step form of `exists_fderiv_towerNewCoordC`: the chart agrees with the coordinate of
the new average on Hermitian directions near `0`, `exists_hasFDerivAt_stepNewCoord`, and
`HasFDerivAt.unique`). Not on the plain average (0.12). -/
theorem exists_fderiv_stepChartAt_stepNewAverageUnits_eq_stepBlockSumAverage :
    ∃ r > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
      (Y₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A),
      (∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (Y₀ l))
          (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) -
            1‖ < r) →
      ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A,
        fderiv ℂ (stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A))) 0
            (fun l ↦ (Y l : A)) =
          fun c ↦ (stepBlockSumAverage F (fun l ↦ selfAdjoint.expUnitary (Y₀ l)) Y c : A) := by
  obtain ⟨ρ, hρ, hlog, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨r₁, hr₁, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_hasFDerivAt_stepNewCoord (ι := ι) (A := A)
  refine ⟨min ρ (min r₁ r₂), lt_min hρ (lt_min hr₁ hr₂), fun F L M _ _ Y₀ hloops Y ↦ ?_⟩
  have hana := analyticAt_stepChartAt_stepNewAverageUnits_of_selfAdjoint hρ hlog harg F
    (fun l ↦ selfAdjoint.expUnitary (Y₀ l)) Y₀ (fun _ ↦ rfl)
    (fun c t ht ↦ (hloops c t ht).trans_le (min_le_left _ _))
  have hev := eventually_stepChartAt_stepNewAverageUnits_eq_stepNewCoord hρ harg F
    (fun hf h₀ ↦ H hf h₀) (fun l ↦ selfAdjoint.expUnitary (Y₀ l)) Y₀ (fun _ ↦ rfl)
    (fun c t ht ↦ (hloops c t ht).trans_le (min_le_left _ _))
    (fun c t ht ↦ (hloops c t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨f, hf, hfQ⟩ := H₂ F (fun l ↦ selfAdjoint.expUnitary (Y₀ l))
    (fun c t ht ↦ (hloops c t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ιF, hιF⟩ : ∃ ιF : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →L[ℝ]
      LatticeLink (ι → ZMod (L * M)) ι → A, ∀ Y' l, ιF Y' l = (Y' l : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((selfAdjoint.submodule ℝ A).subtypeL :
      selfAdjoint A →L[ℝ] A).comp (ContinuousLinearMap.proj l), fun _ _ ↦ rfl⟩
  obtain ⟨ιC, hιC⟩ : ∃ ιC : (LatticeLink (ι → ZMod M) ι → selfAdjoint A) →L[ℝ]
      LatticeLink (ι → ZMod M) ι → A, ∀ Y' c, ιC Y' c = (Y' c : A) :=
    ⟨ContinuousLinearMap.pi fun c ↦ ((selfAdjoint.submodule ℝ A).subtypeL :
      selfAdjoint A →L[ℝ] A).comp (ContinuousLinearMap.proj c), fun _ _ ↦ rfl⟩
  have hev' : stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A)) ∘ ιF =ᶠ[𝓝 0]
      ιC ∘ stepNewCoord F L M (fun l ↦ selfAdjoint.expUnitary (Y₀ l)) := by
    filter_upwards [hev] with Y' hY'
    have e : ιF Y' = fun l ↦ (Y' l : A) := funext (hιF Y')
    simp only [Function.comp_apply, e, hY']
    exact funext fun c ↦ (hιC _ c).symm
  have hg : HasFDerivAt (stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A)))
      ((fderiv ℂ (stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A))) 0).restrictScalars
        ℝ) (ιF 0) := by
    rw [map_zero]
    exact hana.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h₁ := hg.comp (0 : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) ιF.hasFDerivAt
  have h₃ : HasFDerivAt (ιC ∘ stepNewCoord F L M (fun l ↦ selfAdjoint.expUnitary (Y₀ l)))
      (ιC.comp f) 0 :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
      (F := LatticeLink (ι → ZMod M) ι → selfAdjoint A)
      (G := LatticeLink (ι → ZMod M) ι → A) 0 ιC.hasFDerivAt hf
  have key := congrArg
    (fun T : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →L[ℝ]
      LatticeLink (ι → ZMod M) ι → A ↦ T Y) (h₁.unique (h₃.congr_of_eventuallyEq hev'))
  have e : ιF Y = fun l ↦ (Y l : A) := funext (hιF Y)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', e] at key
  rw [key, ← LinearMap.congr_fun hfQ Y]
  exact funext (hιC _)

variable (A) in
/-- **K4 at one coarse link** (the component form used by the composites of
`norm_fderiv_stepChartAt_composite_le_of_kernel`; the DEFAULT map (0.4)): the `ℂ`-derivative at `0`
of the `c`-component of the pair chart, on a Hermitian direction `Y`, is the `c`-entry of
`stepBlockSumAverage F (exp (i Y₀)) Y` (`hasFDerivAt_pi'` at the analytic chart), with `r > 0`
depending on `ι` and `A` only. -/
theorem exists_fderiv_stepChartAt_apply_eq_stepBlockSumAverage :
    ∃ r > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ} [NeZero L] [NeZero M]
      (Y₀ : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A),
      (∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (Y₀ l))
          (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) -
            1‖ < r) →
      ∀ (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι),
        fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits F L) M (fun l ↦ (Y₀ l : A)) z c) 0
            (fun l ↦ (Y l : A)) =
          (stepBlockSumAverage F (fun l ↦ selfAdjoint.expUnitary (Y₀ l)) Y c : A) := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_stepChartAt_stepNewAverageUnits_eq_stepBlockSumAverage
    (ι := ι) A
  obtain ⟨ρ, hρ, hlog, harg⟩ := exists_ball_localLog_unitary A
  refine ⟨min r ρ, lt_min hr hρ, fun F L M _ _ Y₀ hloops Y c ↦ ?_⟩
  have hana := analyticAt_stepChartAt_stepNewAverageUnits_of_selfAdjoint hρ hlog harg F
    (fun l ↦ selfAdjoint.expUnitary (Y₀ l)) Y₀ (fun _ ↦ rfl)
    (fun c t ht ↦ (hloops c t ht).trans_le (min_le_right _ _))
  have hc := (hasFDerivAt_pi'.1 hana.differentiableAt.hasFDerivAt) c
  rw [hc.fderiv, ContinuousLinearMap.comp_apply,
    H F Y₀ (fun c t ht ↦ (hloops c t ht).trans_le (min_le_left _ _)) Y]
  rfl

end Germ

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_mem_of_doubleBlockLinks_closed' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mem_of_doubleBlockLinks_closed

/-- info:
'LatticeGauge.norm_le_prod_mul_of_lineSumKernelBound_of_closed' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_le_prod_mul_of_lineSumKernelBound_of_closed

/-- info:
'LatticeGauge.sum_norm_le_prod_mul_of_lineSumKernelBound_of_closed' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_norm_le_prod_mul_of_lineSumKernelBound_of_closed

/-- info:
'LatticeGauge.norm_fderiv_stepChartAt_composite_le_of_kernel' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_stepChartAt_composite_le_of_kernel

/-- info:
'LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_composite_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_composite_le

/-- info:
'LatticeGauge.stepNewAverageUnits_toUnits_self_of_loops' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepNewAverageUnits_toUnits_self_of_loops

/-- info:
'LatticeGauge.stepChartAt_stepNewAverageUnits_eq_of_selfAdjoint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepChartAt_stepNewAverageUnits_eq_of_selfAdjoint

/-- info:
'LatticeGauge.analyticAt_stepChartAt_stepNewAverageUnits_of_selfAdjoint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_stepChartAt_stepNewAverageUnits_of_selfAdjoint

/-- info:
'LatticeGauge.eventually_stepChartAt_stepNewAverageUnits_eq_stepNewCoord' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_stepChartAt_stepNewAverageUnits_eq_stepNewCoord

/-- info:
'LatticeGauge.exists_fderiv_stepChartAt_stepNewAverageUnits_eq_stepBlockSumAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_stepChartAt_stepNewAverageUnits_eq_stepBlockSumAverage

/-- info:
'LatticeGauge.exists_fderiv_stepChartAt_apply_eq_stepBlockSumAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_stepChartAt_apply_eq_stepBlockSumAverage
