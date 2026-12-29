/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTwistLocal

/-!
# CMP 99b (3.81) at one row at the plaquette bound (52), at the scale of the row: a reduction

Said first: a REDUCTION on the two majorants of CMP 98 (143) that (3.81) consumes (the outer
towers at the averaged backgrounds, the inner towers at the twisted field), which stay premises;
the carrier's normalised block-sum averages over the block average (0.4) of CMP 109 (a READING
of the print's `Q_j(U)` and `Ū^n`), Hermitian fields (the print's `A′` has values in the
complexified algebra, CMP 99b PDF p. 396: the complex form is owed); ONE ROW `c` at a time, the
conclusion at `c` (the print: on `Λ_j`).

CMP 99b p. 406: "The inequality (143) [5] implies the following bound
`|F_{2,j}(A)A′| ≤ Σ_{n=0}^{j-1} O(1) Q″_{j-1-n} α₁ Lⁿ ξ Q″ Q″_{n-1}|A′| ≤ O(1) α₁ Q″_j |A′|`
on `Λ_j`, (3.81) for `Mα₀`, `α₁` sufficiently small". The local reduction of (3.81) to the
hypotheses of (3.79) on the cone
(`exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops_local`) asks the loops of the
averaged background on the cone, the moves of the averages on the cone at the scale
`α L^{K-n-1} L^{-(K-i)}`, and the two majorants. Here the first two are discharged at
the plaquette bound (52) on a ball around the row, at the scale of the row: the loops from the
cut-off axial logarithm of the row
(`exists_axialCutoffLog_cubeField_of_plaquette_le`, the level logarithms of
`exists_levelLogCN_levelHypothesis_of_le`, carried to the background on the cone by the gauge
invariance of the loops), the moves from
`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` with
`α = C e L^{K-i}`.

A REDUCTION of CMP 99b (3.81) at one row to two premises, (b) and (c), which are CMP 98 (143) in
majorant form at the averaged backgrounds and at the twisted field. (3.81) is printed for the class
(3.37) with BOTH its inequalities, `|A′| < α₁(L^jη)⁻¹` and `|∇^η_U A′| < α₁(L^jη)⁻²` on `Ω_j` (PDF
p. 396; 'analytic on the domain (3.37)', PDF p. 406); the sentence of p. 406 that names the first
inequality alone is about the averages `Ũ′ⁿ` and `B_n`. Here the hypotheses on `Y` are the first
inequality on the cone of the row, and what is proved from it is what that sentence covers: the
loops of the averaged background on the cone and the moves of the averages. Premise (c), (143) at
the twisted field, is where the second inequality of the print enters ((52) at `U′U`); it is not
proved here and does not follow from the first inequality.

* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_plaquette_le_of_majorants`
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- Said first: REDUCTION; its premises, named first: (b) CMP 98 (143) in majorant form `K₀` for the
outer towers `P^{(n)}_i(Ū^n(U))` at `c`, and (c) the same for the inner towers `P_{n+1}(exp (i Y)
U)` on the links of level `n + 1` read from the cone of `c` (under the first inequality alone the
carrier's layer form of (143) does not supply (c): it asks the fine plaquettes of the twisted field
within `ε₀ L^{-2(K-n-1)}`). A REDUCTION of CMP 99b (3.81) at one row to two premises, (b) and (c),
which are CMP 98 (143) in majorant form at the averaged backgrounds and at the twisted field. (3.81)
is printed for the class (3.37) with BOTH its inequalities, `|A′| < α₁(L^jη)⁻¹` and `|∇^η_U A′| <
α₁(L^jη)⁻²` on `Ω_j` (PDF p. 396; 'analytic on the domain (3.37)', PDF p. 406); the sentence of p.
406 that names the first inequality alone is about the averages `Ũ′ⁿ` and `B_n`. Here the hypotheses
on `Y` are the first inequality on the cone of the row, and what is proved from it is what that
sentence covers: the loops of the averaged background on the cone and the moves of the averages.
Premise (c), (143) at the twisted field, is where the second inequality of the print enters ((52) at
`U′U`); it is not proved here and does not follow from the first inequality. What else separates it
from CMP 99b (3.81) (p. 406): ONE ROW `c` at a time (the print: on `Λ_j`); (52) at `ε L^{-2(K-i)}`
on the `ℓ¹` ball of radius `6 d² L^{K-i} + 2` about a fine site `y` of the block of `c₋` (the print:
`U` in the class (3.35)); the volume `N ≥ 12 d² + 2 d + 4` besides `2 (R + 1) ≤ L N`; `e L^{K-i}`
for `α₁`; Hermitian fields (the print's `A′` has values in the complexified algebra, CMP 99b PDF p.
396 and CMP 98 Proposition 6, PDF p. 43: the complex form is owed); the contours `contourFamily` of
CMP 109 (0.4); the constant carries `K₀²` (the print: `O(1)` of `d` and `L`); `ε`, `c₀`, `C` chosen
after the dimension type, the algebra and `L`. Not the print's route: one axial gauge per row on the
fine lattice.

**(3.81) at one row at the plaquette bound (52), at the scale of the row, from the two
majorants** (CMP 99b p. 406): for `L ≥ 2` and finite-dimensional `A` there are `ε > 0`, `c₀ > 0`
and `C ≥ 0` such that for every torus with `2 (R + 1) ≤ L N` and `N ≥ 12 d² + 2 d + 4`, depth
`K`, background `U`, link `c` of level `i ≤ K` and fine site `y` of the block of `c₋` whose
plaquettes within `R₁ + 1` are within `ε L^{-2(K-i)}` of `1`, every Hermitian `Y` with `‖Y‖ ≤ e`
on the fine links of the cone of `c` and `e L^{K-i} ≤ c₀`, every field `Z` and every `K₀ ≥ 0`
with (b) and (c):
`‖P_i(exp (i Y) U) Z (c) - P_i(U) Z (c)‖ ≤ (2 d)² K₀² C L^{d-1} e L^{K-i} Q_{K-i}''‖Z‖(c)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_plaquette_le_of_majorants
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ), i ≤ K →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (y : ι → ZMod (towerSize L N K)),
        towerIndex L N K i y = c.site →
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site y ≤
            ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - i))) + 1 : ℕ) : ℝ) + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖(Y l : A)‖ ≤ e) →
        e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ (Z : FineField ι A L N K) {K₀ : ℝ}, 0 ≤ K₀ →
      (∀ n ∈ Finset.Ico i K,
        ∀ Z' : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A,
          ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U n) i Z' c :
              A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
              blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z' l‖) c)) →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        torusBlockIndex L (towerSize L N n) l.site ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
          ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) (n + 1) Z l : A)‖ ≤
            K₀ * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
              blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Z l‖) l)) →
        ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) i Z c : A) -
            towerBlockSumAverageNormalized contourFamily U i Z c‖ ≤
          (2 * Fintype.card ι) ^ 2 * K₀ ^ 2 * C * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) *
            (e * (L : ℝ) ^ (K - i)) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Z l‖) c) := by
  obtain ⟨rT, CT, hrT, hCT, T⟩ :=
    exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops_local (ι := ι) (A := A) L hL
  obtain ⟨ε₁, hε₁, c₀₁, hc₀₁, C₁, hC₁, H⟩ :=
    exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le (ι := ι) A hL
  obtain ⟨Cl, hCl, _, _, _, sl, hsl, HL⟩ := exists_levelLogCN_levelHypothesis_of_le (ι := ι) A hL
  obtain ⟨x₀, hx₀, hx₀r⟩ := exists_pos_lt_of_continuous
    (f := fun x ↦ Real.exp ((2 * Fintype.card ι * L + 2 * L) * x) - 1) (by fun_prop)
    (by simp) hrT
  have hx₀r' : Real.exp ((2 * Fintype.card ι * L + 2 * L) * x₀) - 1 < rT := hx₀r
  have hCl1 : (0 : ℝ) < Cl + 1 := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min sl (x₀ / (Cl + 1)) := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ lt_min hsl (div_pos hx₀ hCl1)
  have hssl : s ≤ sl := hsdef ▸ min_le_left _ _
  have hsx : s ≤ x₀ / (Cl + 1) := hsdef ▸ min_le_right _ _
  obtain ⟨ε₂, hε₂, Hax⟩ := exists_axialCutoffLog_cubeField_of_plaquette_le (ι := ι) A L hs
  have hC₁1 : (0 : ℝ) < C₁ + 1 := by linarith
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min c₀₁ (rT * (C₁ + 1)⁻¹),
    lt_min hc₀₁ (mul_pos hrT (inv_pos.2 hC₁1)), CT * C₁, mul_nonneg hCT hC₁,
    fun N K _ hN hN₀ U i hiK c y hy hU Y e he hY hec Z K₀ hK₀ hb hc ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos hL0 _
  have hη : (0 : ℝ) < ((L : ℝ) ^ (K - i))⁻¹ := inv_pos.2 hP0
  have hU₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site y ≤
        ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - i))) + 1 : ℕ) : ℝ) + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ * ((L : ℝ) ^ (K - i))⁻¹ ^ 2 := fun p hp ↦
    (hU p hp).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hU₂ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site y ≤
        ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - i))) + 1 : ℕ) : ℝ) + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₂ * ((L : ℝ) ^ (K - i))⁻¹ ^ 2 := fun p hp ↦
    (hU p hp).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  -- the cut-off axial logarithm of the row and its level logarithms
  obtain ⟨hXl, hXc, hg⟩ := Hax N K hN₀ U i hiK c y hy hU₂
  set X : FineField ι A L N K := fun l ↦
    ⟨axialCutoffLog U y (2 * Fintype.card ι * L ^ (K - i)) l,
      congrFun (fieldStar_axialCutoffLog U y _) l⟩ with hX
  obtain ⟨hlev, -⟩ := HL N K hN i ((L : ℝ) ^ (K - i))⁻¹ hη
    (le_of_eq (mul_inv_cancel₀ hP0.ne')) X s hs hssl hXl hXc
  have hCs : Cl * s ≤ x₀ := by
    have h := (le_div_iff₀ hCl1).1 hsx
    nlinarith
  have hCs0 : 0 ≤ Cl * s := mul_nonneg hCl hs.le
  have hsc : ∀ n, i ≤ n → n ≤ K → (L : ℝ) ^ (K - n) * ((L : ℝ) ^ (K - i))⁻¹ ≤ 1 := by
    intro n hin hnK
    calc (L : ℝ) ^ (K - n) * ((L : ℝ) ^ (K - i))⁻¹
        ≤ (L : ℝ) ^ (K - i) * ((L : ℝ) ^ (K - i))⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hη.le
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  have hbd : ∀ n, i ≤ n → n ≤ K →
      ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) n l‖ ≤ Cl * s := by
    intro n hin hnK l
    calc ‖levelLogCN A L N K (fun l ↦ (X l : A)) n l‖
        ≤ (L : ℝ) ^ (K - n) * ((L : ℝ) ^ (K - i))⁻¹ * (Cl * s) := (hlev n hin hnK).2.2 l
      _ ≤ 1 * (Cl * s) := mul_le_mul_of_nonneg_right (hsc n hin hnK) hCs0
      _ = Cl * s := one_mul _
  -- the loops of the levels of `exp (i X)`, then of `U` on the cone
  have hk : (0 : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by positivity
  have hloopr : Real.exp ((2 * Fintype.card ι * L + 2 * L) * (Cl * s)) - 1 < rT := by
    have h := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hCs hk)
    linarith
  have hloops := norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq
    (fun l ↦ selfAdjoint.expUnitary (X l)) (levelLogCN A L N K (fun l ↦ (X l : A))) hCs0
    (fun n hin hnK ↦ (hlev n hin hnK).1) hbd hloopr
  have hS : ∀ j < K, ∀ c'' ∈ (fun ℓ ↦ {c'' : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι |
      i ≤ ℓ ∧ towerIndex L N ℓ i c''.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      towerIndex L N ℓ i (c''.site + Pi.single c''.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _)}) j,
      ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c'',
        l ∈ (fun ℓ ↦ {c'' : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι |
          i ≤ ℓ ∧ towerIndex L N ℓ i c''.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N ℓ i (c''.site + Pi.single c''.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)}) (j + 1) :=
    fun _ _ _ hc'' _ hl ↦ ⟨Nat.le_succ_of_le hc''.1,
      towerIndex_mem_of_mem_blockAverageReadLinks hc''.1 c hc''.2.1 hc''.2.2 hl⟩
  have hloopU : ∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (n + 1))
        (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ ≤ rT := by
    intro n hn c' h1 h2 t ht
    obtain ⟨hin, hnK⟩ := Finset.mem_Ico.1 hn
    rw [norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_eq_of_eqOn hS (baseFrame U y)
      (V := fun l ↦ selfAdjoint.expUnitary (X l))
      (fun l hl ↦ hg l ((Finset.mem_insert.1 hl.2.1).imp_right Finset.mem_singleton.1))
      hnK c' ⟨hin, h1, h2⟩ ht]
    exact (hloops n hin hnK c' t ht).le
  -- the moves of the levels on the cone, at `α = C₁ e L^{K-i}`
  have hmove : ∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
      torusBlockIndex L (towerSize L N n) l.site ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      ‖((levelFieldN A L N K (twistField U Y) (n + 1) l : unitary A) : A) -
          levelFieldN A L N K U (n + 1) l‖ ≤
        C₁ * e * (L : ℝ) ^ (K - i) * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹ := by
    intro n hn c' h1 h2 l h3 h4
    obtain ⟨hin, hnK⟩ := Finset.mem_Ico.1 hn
    have step : ∀ z : ι → ZMod (towerSize L N (n + 1)),
        torusBlockIndex L (towerSize L N n) z ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        towerIndex L N (n + 1) i z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
      intro z hz
      rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hin z]
      rcases Finset.mem_insert.1 hz with hz | hz
      · rw [hz]
        exact h1
      · rw [Finset.mem_singleton.1 hz]
        exact h2
    have key := H N K hN hN₀ U i hiK c y hy hU₁ Y e he hY (hec.trans (min_le_left _ _))
      (n + 1) (by omega) (by omega) l (step _ h3) (step _ h4)
    refine key.trans (le_of_eq ?_)
    calc C₁ * e * (L : ℝ) ^ (K - (n + 1))
        = C₁ * e * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i) * ((L : ℝ) ^ (K - i))⁻¹) := by
          rw [mul_inv_cancel₀ hP0.ne', mul_one]
      _ = C₁ * e * (L : ℝ) ^ (K - i) * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹ := by
          ring
  -- `α ≤ r`
  have hα0 : 0 ≤ C₁ * e * (L : ℝ) ^ (K - i) := mul_nonneg (mul_nonneg hC₁ he) hP0.le
  have hαr : C₁ * e * (L : ℝ) ^ (K - i) ≤ rT := by
    have h1 : e * (L : ℝ) ^ (K - i) ≤ rT * (C₁ + 1)⁻¹ := hec.trans (min_le_right _ _)
    have h2 : C₁ * (C₁ + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hC₁1]
      linarith
    calc C₁ * e * (L : ℝ) ^ (K - i) = C₁ * (e * (L : ℝ) ^ (K - i)) := by ring
      _ ≤ C₁ * (rT * (C₁ + 1)⁻¹) := mul_le_mul_of_nonneg_left h1 hC₁
      _ = rT * (C₁ * (C₁ + 1)⁻¹) := by ring
      _ ≤ rT * 1 := mul_le_mul_of_nonneg_left h2 hrT.le
      _ = rT := mul_one _
  have key := T N K U (twistField U Y) hiK Z hK₀ hα0 hαr c hloopU hmove hb hc
  refine key.trans (le_of_eq ?_)
  ring

end LatticeGauge
