/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageMajorants
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageMajorantReduction
public import GibbsMeasure.Model.LatticeGauge.DomainSequence

/-!
# CMP 99b (3.81) at one row and on the region, under both inequalities of (3.37)

CMP 99b (3.81) (PDF p. 406) for Hermitian `A`, `A′` at the carrier's averages, with `F_{2,j}(A)A′`
read as `Q_j(U′U)A′ − Q_j(U)A′` (the last equality of (3.80)). The three hypotheses — (52) at
`ε L^{-2(K-i)}`, `‖Y‖ ≤ e`, the forward covariant difference at most `e L^{-(K-i)}` — are asked at
the scale of the row on the whole ball of radius `ρ L^{K-i}`. The print asks (3.35) on cubes of
index `j` and (3.37) on `Ω_j` for every `j` (PDF p. 396); on the part of the ball in `Ω_{j-1} ∖ Ω_j`
these give the bounds of index `j − 1`, larger by `L` (field) and `L²` (plaquettes, gradient): there
the hypotheses here are STRONGER than the print's. They hold for a datum of one index, given (3.35)
⇒ (52), which is not proved here. The use of the second inequality ((52) at `U′U`, then CMP 98 (143)
there) is the print's; the bound on the moves of the averages that this statement composes with is
by an axial gauge on each row, where the print takes no gauge (CMP 98 PDF pp. 39–43). Not stated:
the middle member of (3.81) (the sum over `n`), the analyticity in `A`, the complex form and
`F*_{2,j}`. No datum with a non-zero left side is shown here.

Said first: THE SECOND INEQUALITY OF CMP 99b (3.37) (PDF p. 396) is used, as the forward covariant
difference at unit spacing on a ball at the scale of the row, where the print asks
`|∇_U^η A′| < α₁(L^jη)⁻²` on its domain `Ω_j`. The plaquette bound (52) at `U` is asked on a ball at
the scale of the row (the print: `U` in the class (3.35), a gauge on each cube with bounds on the
potential and its gradient, PDF p. 396; not compiled into it). The carrier's normalised block-sum
averages over the block average (0.4) of CMP 109 (a READING of `Q_j`); HERMITIAN fields (the print's
`A′` takes complex values); the constants depend on `d`, `L` and the colour algebra.

CMP 99b p. 406: "The inequality (143) [5] implies the following bound
`|F_{2,j}(A)A′| ≤ … ≤ O(1) α₁ Q″_j |A′|` on `Λ_j`, (3.81) for `Mα₀`, `α₁` sufficiently small".

* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality`: (3.81) at
  one row, the reduction of `LF/StepChartAtNewAverageMajorantReduction` with its two premises
  discharged by the two majorants of `LF/StepChartAtNewAverageMajorants`;
* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_levelSites`:
  the same at every row of level `i` with its site in `Λ_{K-i}`, the hypotheses on the
  neighbourhood of the region.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- CMP 99b (3.81) (PDF p. 406) for Hermitian `A`, `A′` at the carrier's averages, with
`F_{2,j}(A)A′` read as `Q_j(U′U)A′ − Q_j(U)A′` (the last equality of (3.80)). The three hypotheses —
(52) at `ε L^{-2(K-i)}`, `‖Y‖ ≤ e`, the forward covariant difference at most `e L^{-(K-i)}` — are
asked at the scale of the row on the whole ball of radius `ρ L^{K-i}`. The print asks (3.35) on
cubes of index `j` and (3.37) on `Ω_j` for every `j` (PDF p. 396); on the part of the ball in
`Ω_{j-1} ∖ Ω_j` these give the bounds of index `j − 1`, larger by `L` (field) and `L²` (plaquettes,
gradient): there the hypotheses here are STRONGER than the print's. They hold for a datum of one
index, given (3.35) ⇒ (52), which is not proved here. The use of the second inequality ((52) at
`U′U`, then CMP 98 (143) there) is the print's; the bound on the moves of the averages that this
statement composes with is by an axial gauge on each row, where the print takes no gauge (CMP 98 PDF
pp. 39–43). Not stated: the middle member of (3.81) (the sum over `n`), the analyticity in `A`, the
complex form and `F*_{2,j}`. No datum with a non-zero left side is shown here.

Said first: THE SECOND INEQUALITY OF CMP 99b (3.37) (PDF p. 396) is used, as the bound
`e L^{-(K-i)}` on the forward covariant difference `U(x, ν) Y(l + e ν) U(x, ν)⋆ - Y(l)` at unit
spacing on the links within `ρ L^{K-i} + 1` of `y`, `ρ = 6 d² + (10 d + 10) L + 2 d + 7`, where the
print asks it on its domain `Ω_j`. WEAKER than (3.81) also in: ONE ROW `c` at a time (the print: on
`Λ_j`); three volume conditions on `N`; `e L^{K-i}` for `α₁`; Hermitian fields (the complex form and
`F*_{2,j}` are not stated); the contours `contourFamily` of CMP 109 (0.4); `ε`, `c₀`, `C` chosen
after the dimension type, the algebra and `L`, before the torus and the depth (the print: `O(1)` of
`d` and `L`).

**CMP 99b (3.81) at one row** (PDF p. 406): for `L ≥ 2` and finite-dimensional `A` there are
`ε > 0`, `c₀ > 0` and `C ≥ 0` such that for every torus and depth, every background `U`, every
link `c` of level `i ≤ K` and fine site `y` of the block of `c₋` with (52) on the ball, every
Hermitian `Y` with both inequalities near `y` and `e L^{K-i} ≤ c₀`, and every `Z`,
`‖P_i(e^{iY} U) Z (c) - P_i(U) Z (c)‖ ≤ C (e L^{K-i}) Q″_{K-i}‖Z‖(c)`. The reduction of
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_plaquette_le_of_majorants`
with its premises (b), (c) supplied by
`norm_towerBlockSumAverageNormalized_levelFieldN_le_one_add_of_plaquette_le` and
`norm_towerBlockSumAverageNormalized_twistField_le_one_add_of_secondInequality` at `K₀ = 1 + E`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ), i ≤ K →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (y : ι → ZMod (towerSize L N K)),
        towerIndex L N K i y = c.site →
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site y ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
            2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          torusDist l.site y ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
            2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) + 1 → ‖(Y l : A)‖ ≤ e) →
        (∀ (ν : ι) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          torusDist l.site y ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
            2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) + 1 →
          ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : A)) ν l‖ ≤
            e * ((L : ℝ) ^ (K - i))⁻¹) →
        e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ Z : FineField ι A L N K,
        ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) i Z c : A) -
            towerBlockSumAverageNormalized contourFamily U i Z c‖ ≤
          C * (e * (L : ℝ) ^ (K - i)) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Z l‖) c) := by
  obtain ⟨εR, hεR, c₀R, hc₀R, CR, hCR, R⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_plaquette_le_of_majorants
      (ι := ι) A hL
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hd2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := sq_nonneg _
  have hM0 := stepMajorantConst_nonneg (ι := ι) (A := A) L
  have hrad := stepCompareRadius_pos (ι := ι) (A := A) L
  -- the constants of the majorants: `ε₀`, `E`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    positivity
  have hden1 : (0 : ℝ) < 3 * (κ + 1) := by linarith
  have hden2 : (0 : ℝ) < 16 * (Fintype.card ι + 1) * (stepMajorantConst ι A L + 1) :=
    mul_pos (by positivity) (by linarith)
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min (min (1 / (3 * (κ + 1))) (stepCompareRadius ι A L / 4))
      ((L : ℝ) ^ 4 / (16 * (Fintype.card ι + 1) * (stepMajorantConst ι A L + 1))) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀]
    exact lt_min (lt_min (div_pos one_pos hden1) (by linarith)) (div_pos (pow_pos hL0 4) hden2)
  have hε₀1 : ε₀ ≤ 1 / (3 * (κ + 1)) := by
    rw [hε₀]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₀2 : ε₀ ≤ stepCompareRadius ι A L / 4 := by
    rw [hε₀]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₀3 : ε₀ ≤ (L : ℝ) ^ 4 / (16 * (Fintype.card ι + 1) * (stepMajorantConst ι A L + 1)) := by
    rw [hε₀]
    exact min_le_right _ _
  have hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 := by
    rw [← hκ]
    have h := (le_div_iff₀ hden1).1 hε₀1
    linarith
  have hρ : 2 * ε₀ < stepCompareRadius ι A L := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 * stepMajorantConst ι A L * ε₀ := ⟨_, rfl⟩
  have hE' : 2 * stepMajorantConst ι A L * ε₀ ≤ E := hE.ge
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact mul_nonneg (mul_nonneg zero_le_two hM0) hε₀0.le
  have hdE : 8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4 := by
    rw [hE]
    have h := (le_div_iff₀ hden2).1 hε₀3
    have h' := mul_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card ι + stepMajorantConst ι A L + 1)
      hε₀0.le
    linarith
  -- the constants of the statement
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min εR (ε₀ / 4)) 1 := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = min (min c₀R (ε₀ / 64)) (1 / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min hεR (by linarith)) one_pos
  have hεR' : ε ≤ εR := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ ε₀ / 4 := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := by
    rw [hεdef]
    exact min_le_right _ _
  have hc₀0 : 0 < c₀ := by
    rw [hc₀def]
    exact lt_min (lt_min hc₀R (by linarith)) (by norm_num)
  have hc₀R' : c₀ ≤ c₀R := by
    rw [hc₀def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hc₀64 : c₀ ≤ ε₀ / 64 := by
    rw [hc₀def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hc₀4 : c₀ ≤ 1 / 4 := by
    rw [hc₀def]
    exact min_le_right _ _
  refine ⟨ε, hε0, c₀, hc₀0, (2 * Fintype.card ι) ^ 2 * (1 + E) ^ 2 * CR *
      ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹),
    mul_nonneg (mul_nonneg (by positivity) hCR) (by positivity),
    fun N K _ hN hN₀ hN' U i hiK c y hy hU Y e he hY₁ hY₂ hec Z ↦ ?_⟩
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos hL0 _
  have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by linarith)
  -- the field: `4 e ≤ 1` and the numerical condition of the inner majorant
  have hx0 : 0 ≤ e * (L : ℝ) ^ (K - i) := mul_nonneg he hP0.le
  have hx4 : e * (L : ℝ) ^ (K - i) ≤ 1 / 4 := hec.trans hc₀4
  have he4 : 4 * e ≤ 1 := by
    have := le_mul_of_one_le_right he hP1
    linarith
  have hsum : ε + 2 * (e * (L : ℝ) ^ (K - i)) + 4 * ε * (e * (L : ℝ) ^ (K - i)) +
      16 * (e * (L : ℝ) ^ (K - i)) ^ 2 ≤ ε₀ := by
    have h1 : ε * (e * (L : ℝ) ^ (K - i)) ≤ e * (L : ℝ) ^ (K - i) :=
      mul_le_of_le_one_left hx0 hε1
    have h2 : (e * (L : ℝ) ^ (K - i)) ^ 2 ≤ e * (L : ℝ) ^ (K - i) * (1 / 4) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hx4 hx0
    have h3 : e * (L : ℝ) ^ (K - i) ≤ ε₀ / 64 := hec.trans hc₀64
    linarith
  -- the balls
  have hRb : ((10 * Fintype.card ι + 10) * L + 2 * Fintype.card ι + 5) * (L : ℝ) ^ (K - i) ≤
      (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L + 2 * Fintype.card ι + 7) *
        (L : ℝ) ^ (K - i) :=
    mul_le_mul_of_nonneg_right (by linarith) hP0.le
  have hRc : ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) ≤
      (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L + 2 * Fintype.card ι + 7) *
        (L : ℝ) ^ (K - i) :=
    mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hd0 hL0.le]) hP0.le
  have hU_R : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site y ≤
        ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - i))) + 1 : ℕ) : ℝ) + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        εR * ((L : ℝ) ^ (K - i))⁻¹ ^ 2 := by
    intro p hp
    push_cast at hp
    refine (hU p ?_).trans (mul_le_mul_of_nonneg_right hεR' (by positivity))
    have hLd : (0 : ℝ) ≤ ((10 * Fintype.card ι + 10) * L + 2 * Fintype.card ι) *
        (L : ℝ) ^ (K - i) := by positivity
    linarith
  have hYc : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖(Y l : A)‖ ≤ e := by
    intro l h1 _
    refine hY₁ l ?_
    have h := torusDist_le_of_towerIndex_eq_or hiK c hy (x := l.site)
      ((Finset.mem_insert.1 h1).imp_right Finset.mem_singleton.1)
    have hLd : (0 : ℝ) ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
        Fintype.card ι + 6) * (L : ℝ) ^ (K - i) := by positivity
    linarith
  -- the two majorants of (143)
  have hb : ∀ n ∈ Finset.Ico i K,
      ∀ Z' : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A,
        ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U n) i Z' c : A)‖ ≤
          (1 + E) * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
            blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z' l‖) c) :=
    fun n hn Z' ↦ norm_towerBlockSumAverageNormalized_levelFieldN_le_one_add_of_plaquette_le hL
      hN' U hε₀0.le hC hρ hE' hdE hiK c y hy hε0.le (by linarith)
      (fun p hp ↦ hU p (hp.trans hRb)) (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2.le Z'
  have hc := norm_towerBlockSumAverageNormalized_twistField_le_one_add_of_secondInequality hL hN'
    U Y hε₀0.le hC hρ hE' hdE hiK c y hy hε0.le he he4 hsum (fun p hp ↦ hU p (hp.trans hRc))
    (fun l hl ↦ hY₁ l (by linarith)) (fun ν l hl ↦ hY₂ ν l (by linarith)) Z
  have key := R N K hN hN₀ U i hiK c y hy hU_R Y e he hYc (hec.trans hc₀R') Z
    (by linarith : (0 : ℝ) ≤ 1 + E) hb hc
  refine key.trans (le_of_eq ?_)
  ring

variable (A) in
/-- CMP 99b (3.81) (PDF p. 406) for Hermitian `A`, `A′` at the carrier's averages, with
`F_{2,j}(A)A′` read as `Q_j(U′U)A′ − Q_j(U)A′` (the last equality of (3.80)). The three hypotheses —
(52) at `ε L^{-2(K-i)}`, `‖Y‖ ≤ e`, the forward covariant difference at most `e L^{-(K-i)}` — are
asked at the scale of the row on the whole ball of radius `ρ L^{K-i}`. The print asks (3.35) on
cubes of index `j` and (3.37) on `Ω_j` for every `j` (PDF p. 396); on the part of the ball in
`Ω_{j-1} ∖ Ω_j` these give the bounds of index `j − 1`, larger by `L` (field) and `L²` (plaquettes,
gradient): there the hypotheses here are STRONGER than the print's. They hold for a datum of one
index, given (3.35) ⇒ (52), which is not proved here. The use of the second inequality ((52) at
`U′U`, then CMP 98 (143) there) is the print's; the bound on the moves of the averages that this
statement composes with is by an axial gauge on each row, where the print takes no gauge (CMP 98 PDF
pp. 39–43). Not stated: the middle member of (3.81) (the sum over `n`), the analyticity in `A`, the
complex form and `F*_{2,j}`. No datum with a non-zero left side is shown here.

Said first: THE SECOND INEQUALITY OF CMP 99b (3.37) (PDF p. 396) is used, as the forward covariant
difference at unit spacing on the links within `ρ L^{K-i} + 1` of the fine sites over the region,
where the print asks it on `Ω_j`. WEAKER than (3.81) also in: the region is `levelSites L N K Ω i`
for any family `Ω`; Hermitian fields; the rest as in
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality`.

**CMP 99b (3.81) on `Λ_{K-i}`** (PDF p. 406): with the constants of the one-row statement, for
every link `c` of level `i` whose site lies in `Λ_{K-i}` and every `Z`,
`‖P_i(e^{iY} U) Z (c) - P_i(U) Z (c)‖ ≤ C (e L^{K-i}) Q″_{K-i}‖Z‖(c)`. The one-row statement at
the fine corner of the block of `c₋`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality_levelSites
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ), i ≤ K →
        (∀ y : ι → ZMod (towerSize L N K), towerIndex L N K i y ∈ levelSites L N K Ω i →
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site y ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
            2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
        (∀ y : ι → ZMod (towerSize L N K), towerIndex L N K i y ∈ levelSites L N K Ω i →
          ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          torusDist l.site y ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
            2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) + 1 → ‖(Y l : A)‖ ≤ e) →
        (∀ y : ι → ZMod (towerSize L N K), towerIndex L N K i y ∈ levelSites L N K Ω i →
          ∀ (ν : ι) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          torusDist l.site y ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
            2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) + 1 →
          ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : A)) ν l‖ ≤
            e * ((L : ℝ) ^ (K - i))⁻¹) →
        e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, c.site ∈ levelSites L N K Ω i →
      ∀ Z : FineField ι A L N K,
        ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) i Z c : A) -
            towerBlockSumAverageNormalized contourFamily U i Z c‖ ≤
          C * (e * (L : ℝ) ^ (K - i)) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Z l‖) c) := by
  obtain ⟨ε, hε, c₀, hc₀, C, hC, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality (ι := ι) A hL
  refine ⟨ε, hε, c₀, hc₀, C, hC,
    fun N K _ hN hN₀ hN' Ω U i hiK hU Y e he hY₁ hY₂ hec c hc Z ↦ ?_⟩
  have hy : towerIndex L N K i (towerCorner L N K i c.site) = c.site :=
    towerIndex_towerCorner hiK c.site
  have hy' : towerIndex L N K i (towerCorner L N K i c.site) ∈ levelSites L N K Ω i := by
    rw [hy]
    exact hc
  exact H N K hN hN₀ hN' U i hiK c _ hy (hU _ hy') Y e he (hY₁ _ hy') (hY₂ _ hy') hec Z

end LatticeGauge
