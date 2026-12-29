/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.BlockSumAveragedTwist
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageLocality
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# The bound on `B_n` on the region `B^j(Λ_j)` at the plaquette bound (52), with the logarithm

Said first: the carrier's averages (`levelFieldN`, the root average (0.4) of T. Bałaban, CMP 109
(1987), with its contour family: a READING of the averages of CMP 98 (1985), 17, and of `Ũ′ⁿ` of CMP
99b (1985), p. 406), Hermitian fields (the print's `A` has values in the complexified algebra, CMP
99b PDF p. 396 and CMP 98 Proposition 6, PDF p. 43: the complex form is owed); the plaquette bound
(52) is asked on a NEIGHBOURHOOD of the region, of radius `6 d² L^{K-i} + 2` fine steps, where the
print gives less: its class (3.35) is not a plaquette bound but, on every cube of index `j` (a cube
inside `B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})` that meets `B^j(Λ_j)`), a gauge in which `|A| <
O(1)Mα₀(L^jη)⁻¹` and `|∇^ηA| < O(1)Mα₀(L^jη)⁻²` (CMP 99b PDF p. 396); on the finer side of the
region only the cubes of index `j − 1` reach, with `L^{j−1}η` for `L^jη`, so the plaquettes are
controlled there at a scale `L²` larger.

CMP 99b p. 406: "By Proposition 6 [5] the averages `Ũ′ⁿ`, `n = j - 1, …, 0`, are analytic
functions of `A` on configurations satisfying the first inequality in (3.37), i.e.
`|A| < α₁ (L^j η)⁻¹` on `B^j(Λ_j)`. Denoting `Ũ′ⁿ = exp iB_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`,
`ξ = L^{-j}`." Here the region is the carrier's `levelSites L N K Ω i` (`Λ_{K-i}` of CMP 99
(1985), 75, (1.5); for a domain sequence its blocks are `Ω_{K-i} ∖ Ω_{K-i+1}`,
`mem_levelSites_towerIndex_iff`), the links of the region at level `m` are those both of whose end
points lie over it, `B_n` is `levelCoord U m Y b` (the principal argument of
`Ũ′ⁿ(b) = Ū^m(exp (i Y) U)(b) Ū^m(U)(b)⁻¹`), and the bound comes from the bound at one row
(`exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le`) applied at the
row of each link, with the field cut off outside the region (the averages at a link of the region
read the region only: `towerIndex_mem_set_of_mem_blockAverageReadLinks`), and from
`‖a b⁻¹ - 1‖ = ‖a - b‖` and `‖arg u‖ ≤ π / 2 ‖u - 1‖`
(`Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one`).

* `towerIndex_mem_set_of_mem_blockAverageReadLinks` — the families over a set of sites are
  closed under reading.
* `exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_on` — on the links over any set
  of sites of level `i`.
* `exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites` — on the region
  `B^{K-i}(Λ_{K-i})`.
-/

@[expose] public section

open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: geometry of the carrier's tower and of the links read by its block average (0.4)
of CMP 109 (1987); no printed counterpart.

**The families over a set of sites of level `i` are closed under reading**: if both end points
of a link `c'` of level `t ≥ i` have their sites of level `i` in `S`, so have both end points of
every link read by the block average on `c'`. The cone of a row is the case where `S` is the pair
of end points of the row (`towerIndex_mem_of_mem_blockAverageReadLinks`). -/
theorem towerIndex_mem_set_of_mem_blockAverageReadLinks {L N : ℕ} [NeZero L] [NeZero N]
    {i t : ℕ} (hit : i ≤ t) {S : Set (ι → ZMod (towerSize L N i))}
    {c' : LatticeLink (ι → ZMod (towerSize L N t)) ι}
    (h1 : towerIndex L N t i c'.site ∈ S)
    (h2 : towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈ S)
    {l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι}
    (hl : l ∈ blockAverageReadLinks L (towerSize L N t) c') :
    towerIndex L N (t + 1) i l.site ∈ S ∧
      towerIndex L N (t + 1) i (l.site + Pi.single l.dir 1) ∈ S := by
  have step (y : ι → ZMod (towerSize L N (t + 1)))
      (hy : torusBlockIndex L (towerSize L N t) y = c'.site ∨
        torusBlockIndex L (towerSize L N t) y = c'.site + Pi.single c'.dir 1) :
      towerIndex L N (t + 1) i y ∈ S := by
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
    rcases hy with hy | hy
    · rw [hy]
      exact h1
    · rw [hy]
      exact h2
  obtain ⟨g1, g2⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
  exact ⟨step _ g1, step _ g2⟩

variable (A) in
/-- Said first: AT THE PLAQUETTE BOUND (52) ON THE NEIGHBOURHOOD OF RADIUS `6 d² L^{K-i} + 2` OF THE
FINE SITES OVER `S`, where the print gives less: its class (3.35) is not a plaquette bound but, on
every cube of index `j` (a cube inside `B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})` that meets `B^j(Λ_j)`), a gauge
in which `|A| < O(1)Mα₀(L^jη)⁻¹` and `|∇^ηA| < O(1)Mα₀(L^jη)⁻²` (CMP 99b PDF p. 396); on the finer
side of the region only the cubes of index `j − 1` reach, with `L^{j−1}η` for `L^jη`, so the
plaquettes are controlled there at a scale `L²` larger; the carrier's averages and `levelCoord` (a
READING of `Ũ′ⁿ` and `B_n`), Hermitian fields (the print's `A` has values in the complexified
algebra, CMP 99b PDF p. 396 and CMP 98 Proposition 6, PDF p. 43: the complex form is owed), the
contours `contourFamily` of CMP 109 (0.4); `e` for `α₁ ξ`, the level `m` for `n = K - m`; `ε`, `c₀`,
`C` chosen after the dimension type, the algebra and `L`. The region form, at `S = Λ_{K-i}`, is
`exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites`.

**The bound on `B_n` on the links over a set of sites, with the logarithm** (CMP 99b p. 406): for
`L ≥ 2` and finite-dimensional `A` there are `ε > 0`, `c₀ > 0` and `C ≥ 0` such that for every
torus with `2 (R + 1) ≤ L N` and `N ≥ 12 d² + 2 d + 4`, depth `K`, background `U`, level `i ≤ K`
and set `S` of sites of level `i`, if every plaquette within `R₁ + 1` (`R₁ = 3 d R + 1`,
`R = 2 d L^{K-i}`) of a fine site over `S` is within `ε L^{-2(K-i)}` of `1`, then for every
Hermitian `Y` with `‖Y‖ ≤ e` on the fine links over `S` and `e L^{K-i} ≤ c₀`, every link `b` over
`S` of every level `m ∈ [i, K]` has `‖Ū^m(exp (i Y) U)(b) - Ū^m(U)(b)‖ ≤ C e L^{K-m}`,
`Ū^m(exp (i Y) U)(b) = exp (i B_n(b)) Ū^m(U)(b)` with `B_n = levelCoord U m Y`, and
`‖B_n(b)‖ ≤ π / 2 · C e L^{K-m}`. -/
theorem exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_on
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ), i ≤ K →
      ∀ S : Set (ι → ZMod (towerSize L N i)),
        (∀ y : ι → ZMod (towerSize L N K), towerIndex L N K i y ∈ S →
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site y ≤
            ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - i))) + 1 : ℕ) : ℝ) + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i l.site ∈ S →
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈ S → ‖(Y l : A)‖ ≤ e) →
        e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ m, i ≤ m → m ≤ K → ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        towerIndex L N m i b.site ∈ S → towerIndex L N m i (b.site + Pi.single b.dir 1) ∈ S →
        ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
            levelFieldN A L N K U m b‖ ≤ C * e * (L : ℝ) ^ (K - m) ∧
        levelFieldN A L N K (twistField U Y) m b =
          twistField (levelFieldN A L N K U m) (levelCoord U m Y) b ∧
        ‖levelCoord U m Y b‖ ≤ π / 2 * (C * e * (L : ℝ) ^ (K - m)) := by
  obtain ⟨ε, hε, c₀, hc₀, C, hC, H⟩ :=
    exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le (ι := ι) A hL
  refine ⟨ε, hε, min c₀ (C + 1)⁻¹, lt_min hc₀ (inv_pos.2 (by linarith)), C, hC,
    fun N K _ hN hN₀ U i hiK S hU Y e he hY hec m him hmK b hb1 hb2 ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  -- the row of `b` and its fine corner
  let c : LatticeLink (ι → ZMod (towerSize L N i)) ι := ⟨towerIndex L N m i b.site, b.dir⟩
  have hc1 : towerIndex L N m i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) :=
    Finset.mem_insert_self _ _
  have hc2 : towerIndex L N m i (b.site + Pi.single b.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
    rcases towerIndex_add_single_eq_or (L := L) (N := N) him b.site b.dir with h | h
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hy : towerIndex L N K i (towerCorner L N K i c.site) = c.site :=
    towerIndex_towerCorner hiK c.site
  -- the field cut off outside the links over `S`
  obtain ⟨Y', hY'⟩ : ∃ Y' : FineField ι A L N K, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site ∈ S ∧ towerIndex L N K i (l.site + Pi.single l.dir 1) ∈ S →
        Y' l = Y l) ∧ ‖(Y' l : A)‖ ≤ e := by
    classical
    refine ⟨fun l ↦ if towerIndex L N K i l.site ∈ S ∧
      towerIndex L N K i (l.site + Pi.single l.dir 1) ∈ S then Y l else 0,
      fun l ↦ ⟨fun h ↦ ite_eq_left h, ?_⟩⟩
    dsimp only
    split_ifs with h
    · exact hY l h.1 h.2
    · rw [ZeroMemClass.coe_zero, norm_zero]
      exact he
  have key := H N K hN hN₀ U i hiK c (towerCorner L N K i c.site) hy
    (fun p hp ↦ hU _ (by rw [hy]; exact hb1) p hp) Y' e he (fun l _ _ ↦ (hY' l).2)
    (hec.trans (min_le_left _ _)) m him hmK b hc1 hc2
  -- the average at `b` reads the links over `S` only
  have hcongr : levelFieldN A L N K (twistField U Y) m b =
      levelFieldN A L N K (twistField U Y') m b :=
    levelFieldN_apply_congr (S := fun ℓ ↦ {c'' | i ≤ ℓ ∧ towerIndex L N ℓ i c''.site ∈ S ∧
        towerIndex L N ℓ i (c''.site + Pi.single c''.dir 1) ∈ S})
      (fun _ _ _ hc'' _ hl ↦ ⟨Nat.le_succ_of_le hc''.1,
        towerIndex_mem_set_of_mem_blockAverageReadLinks hc''.1 hc''.2.1 hc''.2.2 hl⟩)
      (fun l hl ↦ by simp only [twistField, (hY' l).1 ⟨hl.2.1, hl.2.2⟩]) hmK b ⟨him, hb1, hb2⟩
  have hdiff : ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
      levelFieldN A L N K U m b‖ ≤ C * e * (L : ℝ) ^ (K - m) := by
    rw [hcongr]
    exact key
  -- `‖a b⁻¹ - 1‖ = ‖a - b‖`
  have hab : ‖((levelFieldN A L N K (twistField U Y) m b *
      (levelFieldN A L N K U m b)⁻¹ : unitary A) : A) - 1‖ =
      ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
        levelFieldN A L N K U m b‖ := by
    have hb' : ((levelFieldN A L N K U m b : unitary A) : A) *
        (((levelFieldN A L N K U m b)⁻¹ : unitary A) : A) = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    have e1 : ((levelFieldN A L N K (twistField U Y) m b *
        (levelFieldN A L N K U m b)⁻¹ : unitary A) : A) - 1 =
        (((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
          levelFieldN A L N K U m b) * (((levelFieldN A L N K U m b)⁻¹ : unitary A) : A) := by
      rw [sub_mul, hb', Submonoid.coe_mul]
    rw [e1, CStarRing.norm_mul_coe_unitary]
  -- the ratio is within `1` of `1`
  have hsmall : C * e * (L : ℝ) ^ (K - m) < 2 := by
    have hLm : (L : ℝ) ^ (K - m) ≤ (L : ℝ) ^ (K - i) := pow_le_pow_right₀ hL1 (by omega)
    have h1 : e * (L : ℝ) ^ (K - m) ≤ (C + 1)⁻¹ :=
      (mul_le_mul_of_nonneg_left hLm he).trans (hec.trans (min_le_right _ _))
    have h2 : C * (C + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    calc C * e * (L : ℝ) ^ (K - m) = C * (e * (L : ℝ) ^ (K - m)) := by ring
      _ ≤ C * (C + 1)⁻¹ := mul_le_mul_of_nonneg_left h1 hC
      _ < 2 := by linarith
  have h2 : ‖((levelFieldN A L N K (twistField U Y) m b *
      (levelFieldN A L N K U m b)⁻¹ : unitary A) : A) - 1‖ < 2 := by
    rw [hab]
    exact hdiff.trans_lt hsmall
  refine ⟨hdiff, (levelFieldN_twistField_apply_eq_and_norm_sub_le U m Y b h2).1, ?_⟩
  calc ‖levelCoord U m Y b‖ = ‖Unitary.argSelfAdjoint (levelFieldN A L N K (twistField U Y) m b *
        (levelFieldN A L N K U m b)⁻¹)‖ := rfl
    _ ≤ π / 2 * ‖((levelFieldN A L N K (twistField U Y) m b *
        (levelFieldN A L N K U m b)⁻¹ : unitary A) : A) - 1‖ :=
      Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _
    _ ≤ π / 2 * (C * e * (L : ℝ) ^ (K - m)) := by
      rw [hab]
      gcongr

variable (A) in
/-- Said first: AT THE PLAQUETTE BOUND (52) ON THE NEIGHBOURHOOD OF RADIUS `6 d² L^{K-i} + 2` OF
`B^{K-i}(Λ_{K-i})`. What still separates it from CMP 99b p. 406: (52) at `ε L^{-2(K-i)}` is asked on
every plaquette within `R₁ + 1 = 6 d² L^{K-i} + 2` fine steps of the region (`6 d²` blocks of the
region and two fine steps beyond it); at the finer boundary of `Ω_{K-i}` this neighbourhood enters
the finer layer by up to `6 d² L` of its blocks, where the print gives less: its class (3.35) is not
a plaquette bound but, on every cube of index `j` (a cube inside `B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})` that
meets `B^j(Λ_j)`), a gauge in which `|A| < O(1)Mα₀(L^jη)⁻¹` and `|∇^ηA| < O(1)Mα₀(L^jη)⁻²` (CMP 99b
PDF p. 396); on the finer side of the region only the cubes of index `j − 1` reach, with `L^{j−1}η`
for `L^jη`, so the plaquettes are controlled there at a scale `L²` larger, and that (3.35) gives
(52) on the region itself is not compiled; the volume `N ≥ 12 d² + 2 d + 4` besides `2 (R + 1) ≤ L
N`; `e` for `α₁ ξ` and the level `m` for `n = K - m`; Hermitian fields (the print's `A` has values
in the complexified algebra, CMP 99b PDF p. 396 and CMP 98 Proposition 6, PDF p. 43: the complex
form is owed); the contours `contourFamily` of CMP 109 (0.4); the levels `n ∈ [0, K - i]` (the
print: `j - 1, …, 0`); the constant `π / 2 · C`, with `ε`, `c₀`, `C` chosen after the dimension
type, the algebra and `L` (the print: `O(1)` of `d` and `L`, said on the page of the constants of
(3.79) and (3.81)). NOT STATED: the analyticity of the averages, of `Q(exp iBV)` and of `Q_j(U′U)`
(the first, the third and the fourth sentences of the passage). NOT WITNESSED: a background with
non-trivial plaquettes. Not the print's route: one axial gauge per row on the fine lattice
(`exists_axialCutoffLog_cubeField_of_plaquette_le`), the print takes no gauge (CMP 98 pp. 39–43).

**CMP 99b p. 406 on the region: the bound on `B_n` with `Ũ′ⁿ = exp (i B_n)`**: for `L ≥ 2` and
finite-dimensional `A` there are `ε > 0`, `c₀ > 0` and `C ≥ 0` such that for every torus with
`2 (R + 1) ≤ L N` and `N ≥ 12 d² + 2 d + 4`, depth `K`, domains `Ω`, background `U` and level
`i ≤ K` whose plaquettes within `R₁ + 1` of the fine sites over `Λ_{K-i} = levelSites L N K Ω i`
are within `ε L^{-2(K-i)}` of `1`, and every Hermitian `Y` with `‖Y‖ ≤ e` on the fine links of
`B^{K-i}(Λ_{K-i})` (both end points over `Λ_{K-i}`) and `e L^{K-i} ≤ c₀`: every link `b` of the
region of every level `m ∈ [i, K]` has `‖Ū^m(exp (i Y) U)(b) - Ū^m(U)(b)‖ ≤ C e L^{K-m}`,
`Ū^m(exp (i Y) U)(b) = exp (i B_n(b)) Ū^m(U)(b)` with `B_n = levelCoord U m Y`, and
`‖B_n(b)‖ ≤ π / 2 · C e L^{K-m}`. BINDERS: `ε`, `c₀`, `C` after the dimension type, the algebra
and `L` only; then `N`, `K`, `Ω`, `U`, `i`, the plaquette bound, `Y`, `e`, `m`, `b`. -/
theorem exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_levelSites
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ), i ≤ K →
        (∀ y : ι → ZMod (towerSize L N K), towerIndex L N K i y ∈ levelSites L N K Ω i →
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site y ≤
            ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - i))) + 1 : ℕ) : ℝ) + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K i l.site ∈ levelSites L N K Ω i →
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈ levelSites L N K Ω i →
          ‖(Y l : A)‖ ≤ e) →
        e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ m, i ≤ m → m ≤ K → ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        towerIndex L N m i b.site ∈ levelSites L N K Ω i →
        towerIndex L N m i (b.site + Pi.single b.dir 1) ∈ levelSites L N K Ω i →
        ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
            levelFieldN A L N K U m b‖ ≤ C * e * (L : ℝ) ^ (K - m) ∧
        levelFieldN A L N K (twistField U Y) m b =
          twistField (levelFieldN A L N K U m) (levelCoord U m Y) b ∧
        ‖levelCoord U m Y b‖ ≤ π / 2 * (C * e * (L : ℝ) ^ (K - m)) := by
  obtain ⟨ε, hε, c₀, hc₀, C, hC, H⟩ :=
    exists_levelCoord_norm_le_of_firstInequality_of_plaquette_le_on (ι := ι) A hL
  exact ⟨ε, hε, c₀, hc₀, C, hC, fun N K _ hN hN₀ Ω U i hiK hU ↦
    H N K hN hN₀ U i hiK (levelSites L N K Ω i : Set (ι → ZMod (towerSize L N i))) hU⟩

end LatticeGauge
