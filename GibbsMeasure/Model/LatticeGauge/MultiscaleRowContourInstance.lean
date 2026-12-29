/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementInverseWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordHessianCorrection
public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Distance
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexAxialBall
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnRowSum
public import GibbsMeasure.Mathlib.Analysis.Matrix.CommonRate
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerLineLowerBound

/-!
# The rows of the print's averages on the bonds of the levels: support, comparison, entry bound

T. Bałaban, CMP 99 (1985), 389: the averages `Q_j(U)` of (3.15) on the bonds of the levels of
(3.16), read as the carrier's tower block-sum averages of the contour family over the block
average (0.4) of CMP 109 (1987), written as the matrix `Q` whose entries on the row of the bond
`(j, y, μ)` are `L^{dj}` times those of `Q^B_{K-j}(U)` in the coordinates `levelBasis b`. The
properties of the rows read by the estimates of the constrained Green operator of the print's form
(`G` of p. 420, `G₀` of p. 421), with the constants bound before the volume:

* `toMatrix_towerBlockSumAverage_apply_eq_zero_of_lt_torusDist`,
  `towerLevelLineSum_block_eq_zero_of_lt_dist`: the row of a bond `c` of level `j` vanishes at the
  fine links farther than `R L^j` from the corner of `c`, `R ≥ d + 1`;
* `exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond`,
  `norm_towerLevelLineSum_block_le_of_single`: the entry bound (147) of CMP 98 (1985), 17, at every
  bond of the levels, and the colour blocks of `Q` bounded by a constant times `L^j`;
* `blockPairSum_le_sum_filter_dist`, `norm_sq_towerLevelLineSum_row_sub_le_of_real`: one unitary
  per row against the covariant line sums, for complex `1`-forms, with the sum over the ball of
  radius `R L^j`;
* `exists_pos_rowCompare_smallness`: the smallness parameter of the rows;
* `exists_towerLevelLineSum_rows_of_plaquette`: these together with `Q₁ D G' R = 0` (the kernel
  form of (3.115)), the reduction of the local bound (3.137) of `Δ^{(2)}` to the bound of its
  multiplier and the Hermitian property of `Δ^{(2)}` for a real multiplier, at every background
  with `‖W(∂p) - 1‖ ≤ α₁ ℓ(p)⁻²`, the constants first;
* `towerLevelLineSum_rows_of_plaquette_witness`: the joint witness of its hypotheses at a curved
  background.

Against the print: all links of the torus in the place of a domain with Dirichlet conditions,
`L ≥ 3`, the plaquette bound in the place of (3.35), constants of the colour algebra.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows

/-- **An entry of the matrix of a tower block-sum average vanishes off the two blocks of its
row**: for a link `c` of level `i ≤ K` and a fine site `y` of the block of `c₋`, the entry of the
matrix of `Q^B_i(U)` (coordinates `levelBasis b`) at a fine link `l` is `0` whenever
`torusDist l.site y > (d + 1) L^{K-i} - d`, at every background and every contour choice. The row
reads only the links of the two blocks of `c` (`towerBlockSumAverage_apply_congr_of_towerIndex`,
the support of T. Bałaban, CMP 98 (1985), 17, (124), iterated), whose sites lie within that
distance of `y` (`torusDist_le_of_towerIndex_eq_or`). -/
theorem toMatrix_towerBlockSumAverage_apply_eq_zero_of_lt_torusDist {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : κ) {y : ι → ZMod (towerSize L N K)}
    (hy : towerIndex L N K i y = c.site) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a' : κ)
    (hl : (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) - Fintype.card ι < torusDist l.site y) :
    LinearMap.toMatrix (levelBasis b K) (levelBasis b i) (towerBlockSumAverage F U i) (c, a)
      (l, a') = 0 := by
  simp only [LinearMap.toMatrix_apply, levelBasis_repr_apply, levelBasis_apply]
  have h0 : towerBlockSumAverage F U i (Pi.single l (b a')) c =
      towerBlockSumAverage F U i 0 c := by
    refine towerBlockSumAverage_apply_congr_of_towerIndex hF U hi c fun l' h1 _ ↦ ?_
    by_cases hl' : l' = l
    · rw [hl'] at h1
      refine absurd (torusDist_le_of_towerIndex_eq_or hi c hy ?_) (not_le.2 hl)
      rcases mem_insert.1 h1 with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton.1 h)
    · rw [Pi.single_eq_of_ne hl', Pi.zero_apply]
  rw [h0, map_zero]
  simp

omit [Fintype κ] [DecidableEq κ] in
/-- **The support sum of a row lies in a ball**: the links with both end points in the two blocks
of a link `c` of level `i` have their sites within `(d + 1) L^{K-i} - d` of every fine site `y` of
the block of `c₋` (`torusDist_le_of_towerIndex_eq_or`); so for `f ≥ 0` the support sum
`blockPairSum f c` is at most the sum of `f` over the sites and directions within graph distance
`R` of `y`, for every `R ≥ (d + 1) L^{K-i}`. -/
theorem blockPairSum_le_sum_filter_dist {L N K : ℕ} [NeZero L] [NeZero N] {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {y : ι → ZMod (towerSize L N K)}
    (hy : towerIndex L N K i y = c.site) {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ}
    (hf : ∀ l, 0 ≤ f l) {R : ℝ} (hR : (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) ≤ R) :
    blockPairSum (towerIndex L N K i) f c ≤
      ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 y : ℝ) ≤ R), f ⟨x.1, x.2⟩ := by
  rw [blockPairSum_apply]
  calc ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)), f l
      ≤ ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist l.site y : ℝ) ≤ R), f l := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ hf l
        rw [mem_filter] at hl ⊢
        refine ⟨mem_univ _, ?_⟩
        have h1 : torusDist l.site y ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) -
            Fintype.card ι := by
          refine torusDist_le_of_towerIndex_eq_or hi c hy ?_
          rcases mem_insert.1 hl.2.1 with h | h
          · exact Or.inl h
          · exact Or.inr (mem_singleton.1 h)
        rw [← torusDist_eq_dist]
        have h2 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        linarith
    _ = ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 y : ℝ) ≤ R),
          f ⟨x.1, x.2⟩ :=
        Finset.sum_equiv LatticeLink.equivProd (fun l ↦ by simp) fun l _ ↦ rfl

/-- Said first: the print's averages are read as the carrier's tower block-sum averages of the
contour family (a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389, (3.15)); NO PRINTED
COUNTERPART for the form of the statement.

**The colour blocks of the print's averages vanish beyond `R L^j`**: for `Q` the matrix of the
averages on the bonds of the levels at a background `U` (entries `L^{dj}` times those of
`Q^B_{K-j}(U)` in the coordinates `levelBasis b`), `R ≥ d + 1`, a bond `c` of level `j` and a fine
site and direction `x` with `R L^j` below the graph distance of `x` to the corner of `c`, the
`κ × κ` block of `Q` at `(c, x)` is `0`
(`toMatrix_towerBlockSumAverage_apply_eq_zero_of_lt_torusDist`, `torusDist_eq_dist`). -/
theorem towerLevelLineSum_block_eq_zero_of_lt_dist {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} (hk : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    {R : ℝ} (hR : (Fintype.card ι : ℝ) + 1 ≤ R)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
    (x : (ι → ZMod (towerSize L N K)) × ι)
    (hx : R * (L : ℝ) ^ (c.1.1.1 : ℕ) <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ)) :
    (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0 := by
  have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hk
  have hd : torusDist x.1 c.1.1.2 = ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) :=
    torusDist_eq_dist x.1 c.1.1.2
  have hpow : (0 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  have hlt : (Fintype.card ι + 1) * (L : ℝ) ^ (K - (K - (c.1.1.1 : ℕ))) - Fintype.card ι <
      torusDist (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι).site c.1.1.2 := by
    rw [Nat.sub_sub_self hj]
    change _ < torusDist x.1 c.1.1.2
    rw [hd]
    have h1 := mul_le_mul_of_nonneg_right hR hpow
    have h2 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  ext i i'
  rw [hQ]
  simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [toMatrix_towerBlockSumAverage_apply_eq_zero_of_lt_torusDist b
    isContourChoice_contourFamily U (Nat.sub_le K (c.1.1.1 : ℕ))
    ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ i (y := c.1.1.2) rfl ⟨x.1, x.2⟩ i' hlt,
    mul_zero, Complex.ofReal_zero]

omit [Fintype κ] [DecidableEq κ] in
/-- Said first: the carrier's normalised block-sum averages over the block average (0.4) of CMP 109
(a READING of `Q_j(U₀)` of T. Bałaban, CMP 98 (1985), 17, over (42)); as
`exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond` (Hermitian fields, `3 ≤ L`, the
constants of the colour algebra, the plaquette bound of a separated geometry in the place of CMP 99
(3.35), the volume hypotheses).

**The entry bound (147) at every bond of the levels**: under the hypotheses of
`exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond`, at a bond `(j, y, μ)` of the
levels, for every fine link `l` and every `e`,
`L^{dj} |Q_{K-j}(U) (δ_l e)(c)| ≤ (1 + 3 E) |e|`, `c = (towerIndex y, μ)`: that theorem at
`Y = δ_l e`, with the line majorant below the pair majorant
(`towerLineMajorant_le_towerPairMajorant`) and the pair majorant of one link at most `|e|`
(`blockPairSum_norm_single_le`). -/
theorem exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond
    {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (e : selfAdjoint A),
      (L : ℝ) ^ (Fintype.card ι * j) *
          ‖(towerBlockSumAverageNormalized contourFamily U (K - j) (Pi.single l e)
            ⟨towerIndex L N K (K - j) y, μ⟩ : A)‖ ≤ (1 + 3 * E) * ‖e‖ := by
  obtain ⟨r, hr, H⟩ := exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond (ι := ι)
    (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hρ hεr s hs hsN hϱ E hE hdE j
    hjK S y μ hb l e ↦ ?_⟩
  have h := H N K hN hΩ hsep U hε₁ hU hε hC hρ hεr hs hsN hϱ hE hdE hjK hb
    (Pi.single l e : FineField ι A L N K)
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  have hcs : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hb.1)
  have hline : ((L : ℝ) ^ ((Fintype.card ι + 1) * j))⁻¹ *
        Multiscale.blockLineSum L j
          (fun μ x ↦ ‖(Pi.single l e : FineField ι A L N K) ⟨x, μ⟩‖) μ y ≤
      ((L : ℝ) ^ (Fintype.card ι * j))⁻¹ *
        blockPairSum (towerIndex L N K (K - j))
          (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
          ⟨towerIndex L N K (K - j) y, μ⟩ := by
    have h0 := towerLineMajorant_le_towerPairMajorant (Nat.sub_le K j)
      (f := fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖) (fun _ ↦ norm_nonneg _)
      (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
    rwa [Nat.sub_sub_self hjK, hcs] at h0
  have hpair : blockPairSum (towerIndex L N K (K - j))
      (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
      ⟨towerIndex L N K (K - j) y, μ⟩ ≤ ‖e‖ := by
    refine (blockPairSum_norm_single_le (towerIndex L N K (K - j)) l e
      ⟨towerIndex L N K (K - j) y, μ⟩).trans ?_
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hP : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * j) := by positivity
  have hB0 : 0 ≤ blockPairSum (towerIndex L N K (K - j))
      (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
      ⟨towerIndex L N K (K - j) y, μ⟩ := by
    rw [blockPairSum_apply]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h1 : ‖(towerBlockSumAverageNormalized contourFamily U (K - j) (Pi.single l e)
        ⟨towerIndex L N K (K - j) y, μ⟩ : A)‖ ≤
      (1 + 3 * E) * (((L : ℝ) ^ (Fintype.card ι * j))⁻¹ *
        blockPairSum (towerIndex L N K (K - j))
          (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
          ⟨towerIndex L N K (K - j) y, μ⟩) := by
    linarith
  calc (L : ℝ) ^ (Fintype.card ι * j) *
        ‖(towerBlockSumAverageNormalized contourFamily U (K - j) (Pi.single l e)
          ⟨towerIndex L N K (K - j) y, μ⟩ : A)‖
      ≤ (L : ℝ) ^ (Fintype.card ι * j) * ((1 + 3 * E) * (((L : ℝ) ^ (Fintype.card ι * j))⁻¹ *
        blockPairSum (towerIndex L N K (K - j))
          (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
          ⟨towerIndex L N K (K - j) y, μ⟩)) := mul_le_mul_of_nonneg_left h1 hP.le
    _ = (1 + 3 * E) * ((L : ℝ) ^ (Fintype.card ι * j) * ((L : ℝ) ^ (Fintype.card ι * j))⁻¹ *
        blockPairSum (towerIndex L N K (K - j))
          (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
          ⟨towerIndex L N K (K - j) y, μ⟩) := by ring
    _ = (1 + 3 * E) * blockPairSum (towerIndex L N K (K - j))
          (fun l' ↦ ‖(Pi.single l e : FineField ι A L N K) l'‖)
          ⟨towerIndex L N K (K - j) y, μ⟩ := by rw [mul_inv_cancel₀ hP.ne', one_mul]
    _ ≤ (1 + 3 * E) * ‖e‖ := mul_le_mul_of_nonneg_left hpair (by linarith)

open scoped Matrix.Norms.L2Operator in
/-- Said first: linear algebra in the carrier's coordinates; NO PRINTED COUNTERPART.

**The colour blocks of the print's averages are bounded by a constant times `L^j`**: if
`∑_a b_a(z)² ≤ χ² ‖z‖²` for every `z` and the row of the bond `c` of level `j` has the entry bound
`L^{dj} |Q_{K-j}(U) (δ_l e)(c)| ≤ B |e|` for every fine link `l` and every `e`, then every
`κ × κ` block of `Q` on the row of `c` has `L²` operator norm at most `|κ| χ B (∑_a ‖b_a‖) L^j`:
on the row `Q^B_{K-j} = L^j Q_{K-j}`, the coordinates are bounded by `χ`, and
`Matrix.l2_opNorm_le_card_mul`. -/
theorem norm_towerLevelLineSum_block_le_of_single {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} (hk : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (e : selfAdjoint A),
      (L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)) *
        ‖(towerBlockSumAverageNormalized contourFamily U (K - (c.1.1.1 : ℕ)) (Pi.single l e)
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ : A)‖ ≤ B * ‖e‖)
    (x : (ι → ZMod (towerSize L N K)) × ι) :
    ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤
      Fintype.card κ * (χ * B * ∑ a, ‖b a‖) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
  subst hQ
  have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hk
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hnb : 0 ≤ ∑ a, ‖b a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcoord : ∀ (z : selfAdjoint A) (a : κ), |b.repr z a| ≤ χ * ‖(z : A)‖ := fun z a ↦ by
    have h1 : b.repr z a ^ 2 ≤ (χ * ‖(z : A)‖) ^ 2 :=
      (Finset.single_le_sum (f := fun a ↦ b.repr z a ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ a)).trans ((hχ z).trans (le_of_eq (by ring)))
    exact abs_le_of_sq_le_sq h1 (mul_nonneg hχ0 (norm_nonneg _))
  refine (Matrix.l2_opNorm_le_card_mul (c := χ * B * (∑ a, ‖b a‖) * (L : ℝ) ^ (c.1.1.1 : ℕ))
    (by positivity) fun i i' ↦ ?_).trans (le_of_eq (by ring))
  simp only [Matrix.of_apply]
  rw [Complex.norm_real, Real.norm_eq_abs]
  simp only [LinearMap.toMatrix_apply, levelBasis_repr_apply, levelBasis_apply]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))]
  have hA := hcoord (towerBlockSumAverage contourFamily U (K - (c.1.1.1 : ℕ))
    (Pi.single ⟨x.1, x.2⟩ (b i')) ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) i
  have hN : ‖(towerBlockSumAverage contourFamily U (K - (c.1.1.1 : ℕ))
      (Pi.single ⟨x.1, x.2⟩ (b i')) ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ : A)‖ =
      (L : ℝ) ^ (c.1.1.1 : ℕ) * ‖(towerBlockSumAverageNormalized contourFamily U
        (K - (c.1.1.1 : ℕ)) (Pi.single ⟨x.1, x.2⟩ (b i'))
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ : A)‖ := by
    rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, norm_smul, Nat.sub_sub_self hj, norm_inv, norm_pow,
      Real.norm_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL0.ne'), one_mul]
  have hS' := hS ⟨x.1, x.2⟩ (b i')
  have hbi : ‖b i'‖ ≤ ∑ a, ‖b a‖ :=
    Finset.single_le_sum (f := fun a ↦ ‖b a‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i')
  have hP : (0 : ℝ) ≤ (L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)) := by positivity
  calc (L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)) *
        |b.repr (towerBlockSumAverage contourFamily U (K - (c.1.1.1 : ℕ))
          (Pi.single ⟨x.1, x.2⟩ (b i')) ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) i|
      ≤ (L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)) *
        (χ * ‖(towerBlockSumAverage contourFamily U (K - (c.1.1.1 : ℕ))
          (Pi.single ⟨x.1, x.2⟩ (b i')) ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ :
            A)‖) := mul_le_mul_of_nonneg_left hA hP
    _ = χ * (L : ℝ) ^ (c.1.1.1 : ℕ) * ((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)) *
        ‖(towerBlockSumAverageNormalized contourFamily U (K - (c.1.1.1 : ℕ))
          (Pi.single ⟨x.1, x.2⟩ (b i')) ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ :
            A)‖) := by rw [hN]; ring
    _ ≤ χ * (L : ℝ) ^ (c.1.1.1 : ℕ) * (B * ‖b i'‖) :=
        mul_le_mul_of_nonneg_left hS' (by positivity)
    _ ≤ χ * (L : ℝ) ^ (c.1.1.1 : ℕ) * (B * ∑ a, ‖b a‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbi hB) (by positivity)
    _ = χ * B * (∑ a, ‖b a‖) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by ring

/-- Said first: the print's averages are read as the carrier's (a READING of `Q_j(U)` of
T. Bałaban, CMP 99 (1985), 389, (3.15)), compared with the covariant model of the line sums
`levelLineSumMatrix`, ANOTHER OBJECT; NO PRINTED COUNTERPART.

**One row against one unitary times the covariant row, for complex `1`-forms**: let `c` be a bond
of level `j`, `V` a colour field, `W_c` a unitary and `C ≥ 0` such that for every real field `Y` the
row of `c` of `L^{dj} Q^B_{K-j}(U) Y` differs from `W_c` applied to the covariant line sum of the
coordinates of `Y` by at most `C L^{(d+2)j}` times the support sum of `|Y|²` (the form of
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond`), and `R ≥ d + 1`. Then
for every complex `1`-form `v`,
`‖(Q v)_c - W_c (Q^m v)_c‖² ≤ 2 C (L^j)^{d+2} ∑_{dist(x, y_c) ≤ R L^j} ‖v(x)‖²`,
`Q^m = levelLineSumMatrix`. The rows of `Q` and `Q^m` at the coordinates of a field are
`towerLevelLineSum_mulVec` and `levelLineSumMatrix_mulVec`; the support sum lies in the ball
(`blockPairSum_le_sum_filter_dist`); both matrices are complex-linear, `v` is the sum of its real
part and `i` times its imaginary part, and `‖x + i y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`. -/
theorem norm_sq_towerLevelLineSum_row_sub_le_of_real {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} (hk : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι)
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω) {C R : ℝ} (hC : 0 ≤ C)
    (hR : (Fintype.card ι : ℝ) + 1 ≤ R) (W : unitary (𝔼 →L[ℂ] 𝔼))
    (hW : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ‖((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ))) • WithLp.toLp 2 (fun a ↦ (b.repr
          (towerBlockSumAverage contourFamily U (K - (c.1.1.1 : ℕ)) Y
            ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) a : ℂ)) -
        (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L (c.1.1.1 : ℕ) V
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) c.1.1.2 c.1.2)‖ ^ 2 ≤
        C * (L : ℝ) ^ ((Fintype.card ι + 2) * (c.1.1.1 : ℕ)) *
          blockPairSum (towerIndex L N K (K - (c.1.1.1 : ℕ)))
            (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)
            ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :
    ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) - (W : 𝔼 →L[ℂ] 𝔼)
        (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ v) (c, i)))‖ ^ 2 ≤
      2 * C * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
        ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
              R * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v x‖ ^ 2 := by
  have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hk
  have hreal : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (c, i)) -
          (W : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ
            fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (c, i)))‖ ^ 2 ≤
        C * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                R * (L : ℝ) ^ (c.1.1.1 : ℕ)),
            ‖euclideanField (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) x‖ ^ 2 := by
    intro Y
    have e1 : WithLp.toLp 2 (fun i ↦ (Q *ᵥ fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (c, i)) =
        ((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ))) • WithLp.toLp 2 (fun a ↦ (b.repr
          (towerBlockSumAverage contourFamily U (K - (c.1.1.1 : ℕ)) Y
            ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) a : ℂ)) := by
      ext i
      rw [PiLp.toLp_apply, towerLevelLineSum_mulVec b U Q hQ Y (c, i)]
      simp only [PiLp.smul_apply, Complex.real_smul, Complex.ofReal_mul]
    have e2 : WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ
          fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (c, i)) =
        levelLineSum o L (c.1.1.1 : ℕ) V (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
          c.1.1.2 c.1.2 := by
      ext i
      rw [PiLp.toLp_apply, levelLineSumMatrix_mulVec]
    have hsupp := blockPairSum_le_sum_filter_dist (Nat.sub_le K (c.1.1.1 : ℕ))
      ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ (y := c.1.1.2) rfl
      (f := fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) (R := R * (L : ℝ) ^ (c.1.1.1 : ℕ))
      (by rw [Nat.sub_sub_self hj]; exact mul_le_mul_of_nonneg_right hR (by positivity))
    rw [e1, e2]
    refine (hW Y).trans ?_
    rw [show (L : ℝ) ^ ((Fintype.card ι + 2) * (c.1.1.1 : ℕ)) =
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) by rw [← pow_mul, Nat.mul_comm]]
    exact mul_le_mul_of_nonneg_left hsupp (by positivity)
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ∀ l α, b.repr (Y₁ l) α = (v ((l.site, l.dir), α)).re :=
    ⟨fun l ↦ b.equivFun.symm (fun α ↦ (v ((l.site, l.dir), α)).re), fun l α ↦ by
      change b.repr (b.equivFun.symm _) α = _
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ∀ l α, b.repr (Y₂ l) α = (v ((l.site, l.dir), α)).im :=
    ⟨fun l ↦ b.equivFun.symm (fun α ↦ (v ((l.site, l.dir), α)).im), fun l α ↦ by
      change b.repr (b.equivFun.symm _) α = _
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]⟩
  have hc₁ : (fun r ↦ (b.repr (Y₁ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) = fun r ↦ ((v r).re : ℂ) := by
    funext r
    exact congrArg (fun x : ℝ ↦ (x : ℂ)) (hY₁ _ _)
  have hc₂ : (fun r ↦ (b.repr (Y₂ ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) = fun r ↦ ((v r).im : ℂ) := by
    funext r
    exact congrArg (fun x : ℝ ↦ (x : ℂ)) (hY₂ _ _)
  have h1 := hreal Y₁
  have h2 := hreal Y₂
  rw [hc₁] at h1
  rw [hc₂] at h2
  have hv : v = (fun r ↦ ((v r).re : ℂ)) + Complex.I • (fun r ↦ ((v r).im : ℂ)) := by
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im (v r)).symm
  have hlin : ∀ (M : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (w w' : ((ι → ZMod (towerSize L N K)) × ι) ×
        κ → ℂ), WithLp.toLp 2 (fun i ↦ (M *ᵥ (w + Complex.I • w')) (c, i)) =
      WithLp.toLp 2 (fun i ↦ (M *ᵥ w) (c, i)) +
        Complex.I • WithLp.toLp 2 (fun i ↦ (M *ᵥ w') (c, i)) := fun M w w' ↦ by
    ext i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, PiLp.add_apply, PiLp.smul_apply,
      Pi.add_apply, Pi.smul_apply]
  have hD : WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) - (W : 𝔼 →L[ℂ] 𝔼)
        (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ v) (c, i))) =
      (WithLp.toLp 2 (fun i ↦ (Q *ᵥ fun r ↦ ((v r).re : ℂ)) (c, i)) - (W : 𝔼 →L[ℂ] 𝔼)
        (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ
          fun r ↦ ((v r).re : ℂ)) (c, i)))) +
      Complex.I • (WithLp.toLp 2 (fun i ↦ (Q *ᵥ fun r ↦ ((v r).im : ℂ)) (c, i)) -
        (W : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ
          fun r ↦ ((v r).im : ℂ)) (c, i)))) := by
    have e := hlin Q (fun r ↦ ((v r).re : ℂ)) (fun r ↦ ((v r).im : ℂ))
    have e' := hlin (levelLineSumMatrix univ o L k Ω V) (fun r ↦ ((v r).re : ℂ))
      (fun r ↦ ((v r).im : ℂ))
    rw [← hv] at e e'
    rw [e, e', map_add, map_smul, smul_sub]
    abel
  have key : ∀ x y : 𝔼, ‖x + Complex.I • y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
    have h := norm_add_le x (Complex.I • y)
    rw [norm_smul, Complex.norm_I, one_mul] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hsplit : ∀ x : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField v x‖ ^ 2 =
      ‖euclideanField (fun r ↦ ((v r).re : ℂ)) x‖ ^ 2 +
        ‖euclideanField (fun r ↦ ((v r).im : ℂ)) x‖ ^ 2 := fun x ↦ by
    simp only [euclideanField, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hD, Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib]
  refine (key _ _).trans ?_
  calc 2 * ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ fun r ↦ ((v r).re : ℂ)) (c, i)) - (W : 𝔼 →L[ℂ] 𝔼)
          (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ
            fun r ↦ ((v r).re : ℂ)) (c, i)))‖ ^ 2 +
        2 * ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ fun r ↦ ((v r).im : ℂ)) (c, i)) - (W : 𝔼 →L[ℂ] 𝔼)
          (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω V *ᵥ
            fun r ↦ ((v r).im : ℂ)) (c, i)))‖ ^ 2
      ≤ 2 * (C * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                R * (L : ℝ) ^ (c.1.1.1 : ℕ)),
            ‖euclideanField (fun r ↦ ((v r).re : ℂ)) x‖ ^ 2) +
        2 * (C * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                R * (L : ℝ) ^ (c.1.1.1 : ℕ)),
            ‖euclideanField (fun r ↦ ((v r).im : ℂ)) x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
          (mul_le_mul_of_nonneg_left h2 zero_le_two)
    _ = _ := by ring

open Filter Topology in
/-- **The smallness parameter of the rows**: for every `r > 0` there is `ε₀ > 0` with the
smallness conditions of the row theorems at `s = 8 d + 6`: `432 (π (d + 1)(2 d + 3))² ε₀ < 1/3`,
`2 ε₀` below the step comparison radius, `8 (d + 1)² ε₀ < r` and `d E < 1` for
`E = C_B (2 + C_s) ε₀ L^d L⁻¹`, `C_B = stepBlockSumConst`, `C_s = 2 d (s + 1) + 8 π (d + 1)²`;
and `f ε₀ < c` for a given continuous `f` with `f 0 = 0` and `c > 0`; each left side is
continuous in `ε₀` and vanishes at `0`. -/
theorem exists_pos_rowCompare_smallness (A : Type*) [CStarAlgebra A] (L : ℕ) [NeZero L] {r : ℝ}
    (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ < 1 / 3 ∧
      2 * ε₀ < stepCompareRadius ι A L ∧ 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r ∧
      (Fintype.card ι : ℝ) * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
            (Fintype.card ι + 1) ^ 2))) * ε₀ * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) < 1 ∧
      f ε₀ < c := by
  have hev : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < c := fun f hf h0 c hc ↦
    (hf.tendsto 0).eventually (gt_mem_nhds (by rw [h0]; exact hc))
  have ev1 := hev (fun ε ↦ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε)
    (by fun_prop) (by simp) (1 / 3) (by norm_num)
  have ev2 := hev (fun ε ↦ 2 * ε) (by fun_prop) (by simp) (stepCompareRadius ι A L)
    (stepCompareRadius_pos L)
  have ev3 := hev (fun ε ↦ 8 * (Fintype.card ι + 1) ^ 2 * ε) (by fun_prop) (by simp) r hr
  have ev4 := hev (fun ε ↦ (Fintype.card ι : ℝ) * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2))) * ε *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) (by fun_prop) (by simp) 1 one_pos
  have ev5 := hev f hf hf0 c hc
  obtain ⟨ε₀, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hpos⟩ :=
    ((((((ev1.and ev2).and ev3).and ev4).and ev5).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  exact ⟨ε₀, hpos, h1, h2, h3, h4, h5⟩

section Instance

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389); the covariant model
of the line sums is ANOTHER OBJECT; all links of the torus stand in the place of a domain with
Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`. Conclusion
(5) is a REDUCTION of (3.137) to the bound of the multiplier of `Δ^{(2)}`: in the print the
multiplier is `(L^jη)^{d+1} (H*J)(b)` of (3.136), bounded there from (3.36) and (3.133); here its
bound is a premise. NO PRINTED COUNTERPART for the comparison (2).

**The rows of the print's averages at small plaquettes**: for `L ≥ 3` and `a > 0` there are
`K_Q ≥ 0` and `C_Ξ ≥ 0`, depending on `d`, `L` and the colour algebra with `b`, and for every
`q > 0` there are `α₁ > 0`, `ϱ₂` and `ν₁`, depending on `q`, `d`, `L`, `a` and the colour algebra
with `b`, `τ`, all bound before the volume, the depth, the geometry, the separation, the order of
the directions and the background, such that on every multiscale geometry `(k, Ω)` of the tower
torus with `k ≤ K`, `N ≥ ν₁`, separated at `ϱ ≥ ϱ₂`, at every background `W` with
`‖W(∂p) - 1‖ ≤ α₁ ℓ(p)⁻²`, with `Q` the matrix of the averages on the bonds of the levels and
the natural number `R = 2 (d + 1) L`:
(1) the colour block of `Q` at `(c, x)` is `0` when the graph distance of `x` to the corner of `c`
exceeds `R L^{j(c)}`;
(2) for every bond `c` there is one unitary `W_c` with
`‖(Q v)_c - W_c (Q^m v)_c‖² ≤ q² (L^{j(c)})^{d+2} ∑_{dist(x, y_c) ≤ R L^{j(c)}} ‖v(x)‖²` for every
complex `1`-form `v`, `Q^m` the covariant line sums at `Ad W`;
(3) every colour block of `Q` on the row of `c` has norm at most `K_Q L^{j(c)}`;
(4) `Q₁ D G' R = 0`: the averages annihilate the covariant differences of the columns of `G' R`
(the kernel form of (3.115), p. 418), `G'` the inverse of the multiscale operator and `R` the
Landau projection of the cell averages of the contour family at `a`;
(5) for every multiplier `φ` with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, the matrix `Ξ` of the
second jets at `0` of the rows (the print's `Δ^{(2)}` of (3.134), (3.136), at the carrier's real
coordinate `towerNewCoord`) has `‖(Ξ v)(x)‖ ≤ C_Ξ B_φ ℓ(x)⁻² sup_{dist(x', x) ≤ R ℓ(x)} ‖v(x')‖`;
(6) for every real multiplier (`star φ_c = φ_c`) the matrix `Ξ` is Hermitian ((3.134) defines
`Δ^{(2)}` by a quadratic form).
Proofs: `towerLevelLineSum_block_eq_zero_of_lt_dist`;
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond` with
`norm_sq_towerLevelLineSum_row_sub_le_of_real`;
`exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond` with
`norm_towerLevelLineSum_block_le_of_single` at `1 + 3 E ≤ 4`;
`exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_plaquette` with the invertibility of
`Q' G'² Q'*` from `exists_gaugeComplementHessian_premises_of_plaquette`;
`exists_norm_euclideanField_towerNewCoordHessian_mulVec_le`;
`exists_isHermitian_towerNewCoordHessian`; the smallness parameter of the rows
from `exists_pos_rowCompare_smallness`, where the comparison constant of the rows tends to `0` with
it (so `q` is arbitrary). -/
theorem exists_towerLevelLineSum_rows_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ KQ CΞ : ℝ, 0 ≤ KQ ∧ 0 ≤ CΞ ∧ ∀ q : ℝ, 0 < q → ∃ α₁ ϱ₂ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α₁ / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0) ∧
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (𝔼 →L[ℂ] 𝔼), ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) - (Wc : 𝔼 →L[ℂ] 𝔼)
            (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦ 𝒜 (W l)) *ᵥ v)
              (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2) ∧
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) ∧
      Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ) *
        (torusDiffMatrix (fun e ↦ 𝒜 (W e))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
            ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
              (ι → ZMod (towerSize L N K)) × κ) *
        (multiscaleOperatorOn univ L k Ω (fun e ↦ 𝒜 (W e))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
            a)⁻¹ *
        multiscaleLandauProjection univ L k Ω (fun e ↦ 𝒜 (W e))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
            a = 0 ∧
      (∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) →
        ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι),
          ‖euclideanField ((Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
              fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
                (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                  0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                    ℝ) : ℂ)) *ᵥ v) x‖ ≤
            CΞ * Bφ / layerScale L k Ω x.1 ^ 2 *
              ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
                  ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
                ‖euclideanField v b'.1‖) ∧
      ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
        (∀ c i, star (φm c i) = φm c i) →
          (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
              fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
                (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                  0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                    ℝ) : ℂ)).IsHermitian := by
  obtain ⟨ϱ₀, εR, hεR, HR⟩ := exists_gaugeComplementHessian_premises_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨r₃, hr₃, H3⟩ := exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_plaquette
    (ι := ι) (A := A) (κ := κ) (by omega : 2 ≤ L) b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨χ₁, hχ₁, r₁, hr₁, H1⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond (ι := ι) (A := A)
      (κ := κ) hL b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨r₂, hr₂, H2⟩ :=
    exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond (ι := ι) (A := A)
      hL
  obtain ⟨α₅, hα₅, CΞ, hCΞ, ν₅, H5⟩ :=
    exists_norm_euclideanField_towerNewCoordHessian_mulVec_le (ι := ι) (A := A) b
      (by omega : 2 ≤ L)
  obtain ⟨α₆, hα₆, ν₆, H6⟩ := exists_isHermitian_towerNewCoordHessian (ι := ι) (A := A) b
    (by omega : 2 ≤ L)
  obtain ⟨α₀, hα₀, hα₀5, hα₀6⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ α₅ ∧ α ≤ α₆ :=
    ⟨min α₅ α₆, lt_min hα₅ hα₆, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ν₀, hν5, hν6⟩ : ∃ ν : ℕ, ν₅ ≤ ν ∧ ν₆ ≤ ν :=
    ⟨max ν₅ ν₆, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨χ, hχ, Hχ⟩ := exists_norm_sq_le_sum_repr_sq b
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hnb : 0 ≤ ∑ a, ‖b a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card κ * (χ * 4 * ∑ a, ‖b a‖), CΞ, by positivity, hCΞ, fun q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h1, h2, h3, h4, h5⟩ :=
    exists_pos_rowCompare_smallness (ι := ι) A L (lt_min (lt_min hr₁ hr₂) hr₃)
      (f := (fun ε ↦ 2 * (2 * (Fintype.card κ *
        (χ₁ * (blockSumCompareConst ι A L ε
            ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε) *
          Real.exp (blockSumCompareConst ι A L ε
            ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
              (Fintype.card ι + 1) ^ 2)) * ε))) * ∑ a', ‖b a'‖) *
        (2 * χ₁ * (1 + 3 * (stepBlockSumConst ι A L *
          (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
            (Fintype.card ι + 1) ^ 2))) * ε * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹))) *
              ∑ a', ‖b a'‖)) +
      2 * ((4 * ∑ a, ∑ a', ‖τᵣ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
        ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
          2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε))) ^ 2)))
      (by unfold blockSumCompareConst; fun_prop) (by simp [blockSumCompareConst]) (c := q ^ 2)
      (by positivity)
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = stepBlockSumConst ι A L *
      (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
        (Fintype.card ι + 1) ^ 2))) * ε₀ * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (by positivity))
      hε₀.le) (by positivity)
  have hdE : (Fintype.card ι : ℝ) * E ≤ 1 := by
    rw [hEdef]
    exact h4.le
  have hLL : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) := mul_nonneg hL0.le (by linarith)
  have hB0 : 0 ≤ blockSumCompareConst ι A L ε₀
      ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
        (Fintype.card ι + 1) ^ 2)) * ε₀) := by
    unfold blockSumCompareConst
    exact div_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (add_nonneg (add_nonneg
      (by positivity) (by positivity)) (div_nonneg (by positivity) hLL))) hLL
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 2 * (Fintype.card κ *
      (χ₁ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
            (Fintype.card ι + 1) ^ 2)) * ε₀) *
        Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
            (Fintype.card ι + 1) ^ 2)) * ε₀))) * ∑ a', ‖b a'‖) *
      (2 * χ₁ * (1 + 3 * E) * ∑ a', ‖b a'‖)) +
    2 * ((4 * ∑ a, ∑ a', ‖τᵣ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
      ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) +
        2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) ^ 2 := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁def]
    refine add_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg hχ₁.le (mul_nonneg hB0 (Real.exp_pos _).le)) hnb))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hχ₁.le) (by linarith)) hnb)))
      (mul_nonneg zero_le_two (sq_nonneg _))
  have hqC : 2 * C₁ ≤ q ^ 2 := by
    rw [hC₁def, hEdef]
    exact h5.le
  have hE1 : E ≤ 1 := le_trans (le_mul_of_one_le_left hE0 hd1) hdE
  have h13 : 1 + 3 * E ≤ 4 := by linarith only [hE1]
  have hα₁ : 0 < min (min εR α₀) (ε₀ / (L : ℝ) ^ 2) :=
    lt_min (lt_min hεR hα₀) (div_pos hε₀ (by positivity))
  refine ⟨min (min εR α₀) (ε₀ / (L : ℝ) ^ 2),
    max (max ϱ₀ ((((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) +
      5 * L + 2) + 1) * L)) (2 * ((Fintype.card ι : ℝ) + 2) * L),
    max ν₀ (2 * ((2 * Fintype.card ι + 3) * L + 1) + 2 * (8 * Fintype.card ι + 6 + 1)), hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W hW Q hQ ↦ ?_⟩
  -- the volume
  have hNν : ν₀ ≤ N := (le_max_left _ _).trans hN
  have hNb : 2 * ((2 * Fintype.card ι + 3) * L + 1) + 2 * (8 * Fintype.card ι + 6 + 1) ≤ N :=
    (le_max_right _ _).trans hN
  have hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    (by omega : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ N).trans
      (Nat.le_mul_of_pos_left N (by omega))
  have hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N := by omega
  have h4L : 4 * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq, Nat.mul_comm (L ^ K)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hkK)
  -- the separation
  have hϱ' := (le_max_left _ _).trans hϱ
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ'
  have hϱQ : (((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) +
      1) * L ≤ ϱ := (le_max_right _ _).trans hϱ'
  have hϱE : 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := (le_max_right _ _).trans hϱ
  -- the plaquettes
  have hα0 : (0 : ℝ) ≤ min (min εR α₀) (ε₀ / (L : ℝ) ^ 2) := hα₁.le
  have hε : (L : ℝ) ^ 2 * min (min εR α₀) (ε₀ / (L : ℝ) ^ 2) ≤ ε₀ :=
    (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  have hWR : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        εR / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (sq_nonneg _))
  have hreg := HR N K hN1 hN2 k Ω hkK hgeom h4L ϱ hϱ0 hsep W hWR Q hQ
  have h3r : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r₃ := h3.trans_le (min_le_right _ _)
  have h1r : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r₁ :=
    h3.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2r : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r₂ :=
    h3.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hRc : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) = 2 * ((Fintype.card ι : ℝ) + 1) * L := by
    push_cast
    ring
  have hR1 : (Fintype.card ι : ℝ) + 1 ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have hd : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by positivity
    rw [hRc]
    calc (Fintype.card ι : ℝ) + 1 = ((Fintype.card ι : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((Fintype.card ι : ℝ) + 1) * (2 * L) :=
          mul_le_mul_of_nonneg_left (by linarith only [hL3]) hd
      _ = 2 * ((Fintype.card ι : ℝ) + 1) * L := by ring
  refine ⟨fun c x hx ↦ towerLevelLineSum_block_eq_zero_of_lt_dist b hkK W hQ hR1 c x hx,
    fun c ↦ ?_, fun c x ↦ ?_, ?_, fun φm Bφ hBφ hφ v x ↦ ?_, fun φm hreal ↦ ?_⟩
  · have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK
    obtain ⟨Wc, hWc⟩ := H1 N K hN1 hgeom.nested hsep W hα0 hW hε h1.le h2 h1r
      (s := 8 * Fintype.card ι + 6) le_rfl hN2 hϱQ (E := E) hEdef.ge hdE hj c.2 ho ho'
    rw [← hC₁def] at hWc
    refine ⟨Wc, fun v ↦ (norm_sq_towerLevelLineSum_row_sub_le_of_real b hkK W
      (fun l ↦ 𝒜 (W l)) o hQ c hC₁ hR1 Wc hWc v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqC (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hj : (c.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 c.1.1.1.2).trans hkK
    exact norm_towerLevelLineSum_block_le_of_single b hχ.le (fun z ↦ (Hχ z).2) hkK W hQ c
      (B := 4) (by norm_num) (fun l e ↦ (H2 N K hN1 hgeom.nested hsep W hα0 hW hε h1.le h2 h2r
        (s := 8 * Fintype.card ι + 6) (by omega) hN2 hϱQ (E := E) hEdef.ge hdE hj c.2 l e).trans
          (mul_le_mul_of_nonneg_right h13 (norm_nonneg _))) x
  · exact H3 N K hN1 hkK hgeom hsep W hα0 hW hε h1.le h3r (s := 8 * Fintype.card ι + 6) (by omega)
      hϱQ hQ a hreg.2.1
  · rw [hRc]
    exact H5 N K (hν5.trans hNν) hkK hgeom.nested hϱE hsep W _ hα0
      (((min_le_left _ _).trans (min_le_right _ _)).trans hα₀5) hW φm Bφ hBφ hφ v x
  · have h0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    exact H6 N K (hν6.trans hNν) hkK hgeom.nested (by linarith only [h0, hϱE]) hsep W _ hα0
      (((min_le_left _ _).trans (min_le_right _ _)).trans hα₀6) hW φm hreal

end Instance

omit [Fintype κ] [DecidableEq κ] in
open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS.

**The hypotheses of `exists_towerLevelLineSum_rows_of_plaquette` hold together at a curved
background**: for every `α₁ > 0` and every `ν₁` (in particular the theorem's), every `B_φ > 0` and
directions `μ₀ < ν₀`, on the tower of depth `K = 1` with base `N = ν₁ + 1`, with the geometry of
depth `k = 1` whose domains are the whole torus (a multiscale geometry; separated at every `ϱ`, in
particular at the theorem's `ϱ₂`), the order `univ.toList` of the directions, a background `W` of
`2 × 2` unitaries whose plaquettes are within `α₁ ℓ(p)⁻²` of `1`, and the real multiplier
`B_φ L^{dj} / L^{4j}` (the bound of conclusion (5), with equality; real, as conclusion (6)
assumes): every hypothesis of the theorem
holds, `Q` being its expression (`rfl`); the plaquette of `W` in the plane `(μ₀, ν₀)` is not `1` at
any site; there are bonds of the levels; the multiplier vanishes nowhere. The colour algebra of the
`2 × 2` matrices carries the binders `b`, `τ` of the theorem (`Matrix.hermitianBasis`,
`Matrix.tracePositiveLinearMap`; `reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul`).

Exercises: (i) premise satisfiability, jointly, at every value of the theorem's constants `α₁`,
`ν₁`, `ϱ₂`; the regime-dependent conditions of the five conclusions (the smallness parameter, the
invertibility of `Q' G'² Q'*`, the volume) are compiled implications inside the theorem;
(iii) non-degeneracy: the background is curved, stated in the same example, and the multiplier is
nonzero. Not (ii). -/
theorem towerLevelLineSum_rows_of_plaquette_witness {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (ν₁ : ℕ) {α₁ : ℝ} (hα₁ : 0 < α₁) {Bφ : ℝ} (hBφ : 0 < Bφ) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1))) L 1 Ω → κ → ℂ),
      IsMultiscaleGeometry L 1 Ω ∧
      (∀ ϱ : ℝ, ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (ν₁ + 1) 1)))).dist x y : ℝ)) ∧
      (univ.toList : List ι).Nodup ∧ (∀ μ, μ ∈ (univ.toList : List ι)) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α₁ / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧ (∀ c i, star (φm c i) = φm c i) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1))) L 1 Ω) ∧
      ∀ c i, φm c i ≠ 0 := by
  have hls : ∀ x, layerScale L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))) x = (L : ℝ) ^ 1 :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₁ + 1) 1)) (Pi.single · 1) hμν
    (η := α₁ / ((L : ℝ) ^ 1) ^ 2)
    (div_pos hα₁ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hb0 : blockCorner L 1 (0 : ι → ZMod (towerSize L (ν₁ + 1) 1)) = 0 := by
    funext μ
    simp [blockCorner]
  refine ⟨fun _ ↦ univ, W, fun c _ ↦ ((Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ),
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₁ + 1, towerSize_eq 1⟩,
    fun _ _ h1j hj1 ↦ absurd (h1j.trans_lt hj1) (lt_irrefl 1),
    nodup_toList _, fun μ ↦ mem_toList.2 (mem_univ μ), fun p ↦ ?_, fun c _ ↦ ?_, fun c _ ↦ ?_, h3,
    ⟨⟨((⟨1, Nat.lt_succ_self 1⟩, 0), μ₀), hb0, fun x _ ↦ (layer_const_univ 1 x).le,
      fun x _ ↦ (layer_const_univ 1 x).le, Or.inl (layer_const_univ 1 _),
      Or.inl (mem_univ _)⟩⟩, fun c _ ↦ ?_⟩
  · rw [hls]
    exact h1 p
  · have h0 : (0 : ℝ) ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) := by positivity
    exact (Complex.norm_real _).trans_le (Real.norm_of_nonneg h0).le
  · simp only [Complex.star_def, Complex.conj_ofReal]
  · have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    exact Complex.ofReal_ne_zero.2 (mul_pos hBφ (div_pos (pow_pos (pow_pos hL0 _) _)
      (pow_pos (pow_pos hL0 _) _))).ne'

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.toMatrix_towerBlockSumAverage_apply_eq_zero_of_lt_torusDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.toMatrix_towerBlockSumAverage_apply_eq_zero_of_lt_torusDist

/-- info:
'LatticeGauge.Multiscale.blockPairSum_le_sum_filter_dist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockPairSum_le_sum_filter_dist

/-- info:
'LatticeGauge.Multiscale.towerLevelLineSum_block_eq_zero_of_lt_dist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.towerLevelLineSum_block_eq_zero_of_lt_dist

/-- info:
'LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_single_le_of_isLevelBond

/-- info:
'LatticeGauge.Multiscale.norm_towerLevelLineSum_block_le_of_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_towerLevelLineSum_block_le_of_single

/-- info:
'LatticeGauge.Multiscale.norm_sq_towerLevelLineSum_row_sub_le_of_real'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_sq_towerLevelLineSum_row_sub_le_of_real

/-- info:
'LatticeGauge.Multiscale.exists_pos_rowCompare_smallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_rowCompare_smallness

/-- info:
'LatticeGauge.Multiscale.exists_towerLevelLineSum_rows_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_towerLevelLineSum_rows_of_plaquette

/-- info:
'LatticeGauge.Multiscale.towerLevelLineSum_rows_of_plaquette_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.towerLevelLineSum_rows_of_plaquette_witness
