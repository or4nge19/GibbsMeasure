/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CylinderSlabKernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTraceSigma
public import GibbsMeasure.Model.ChamberDirac.ChamberChainSlab

/-!
# The weight of the cells cut by a level of a chain, as the weight of the cut cells of a mirror

A torus cut along a chain of levels of its cylinder (`CubicalCochain.torusCutSplit`, offsets
`o_j`) carries at the level `j` the weight of the cells cut by it
(`CubicalCochain.torusCutWeight`): the Gaussian of the cut `(k + 1)`-cells and the closedness of the
cut `(k + 2)`-cells. In the data of the two slabs of half-width `0` of the level, the slab `j`
above it and the slab below it, and of the cut variables `(a, z)` read at the level, the field
strength at a cut cell is `cutUpper - cutLower + D₁ a + r z` and the curl at a cut cell is
`cutUpper - cutLower + D₂ z` (`CubicalCochain.coboundary_cut_eq_mulVec`). Hence, with a charge `c`
on the cut `k`-cells, **the weight of the cut cells of the level times the charge character is
the weight of the cut cells of a mirror** (`crossingIntegrand`, the definition of the weight
`cutWeight` of the cut cells of a split reflection) at the differences of the data of the two
slabs (`torusCutWeight_mul_eq_levelWeight`), whose integral over the cut variables is the
charged crossing kernel (`integral_crossingIntegrand`) and so a Gram kernel in the data of the two
slabs (`chargedCrossing_sub`). This is the photon gluing of [LP1] `eq:slab-photon-gluing` at every
level of a chain: site planes (no cut cells), link planes (cut links, charged) and diagonal levels.

## Main results

* `AbelianGauge.torusCutWeight_mul_eq_levelWeight`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-dual-measure`, `eq:slab-photon-gluing`, `eq:slab-boundary-measure`).
-/

@[expose] public section

open Finset MeasureTheory CubicalCochain CubicalCell
open scoped Matrix ComplexConjugate ENNReal

namespace AbelianGauge

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] [DecidableEq X] [LinearOrder ι]
  [Fintype ι] {π : X →+ T} {h : X →+ ℤ} {e : ι → X} {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite}
  {r : ℕ} {s : Fin (r + 1) → X} {o : Fin (r + 1) → ℤ} {k : ℕ}

omit [DecidableEq X] [LinearOrder ι] [Fintype ι] in
/-- The point after the slab `j`, read on the torus, is the point of the next slab. -/
theorem map_succ_eq_map_castSucc_finRotate (hπ : π (s (Fin.last r) - s 0) = 0) (j : Fin r) :
    π (s j.succ) = π (s (finRotate r j).castSucc) := by
  rw [castSucc_finRotate_eq]
  split_ifs with hl
  · rw [hl]
    rwa [map_sub, sub_eq_zero] at hπ
  · rfl

variable (e hfin s o) in
/-- **The weight of the cells cut by the level `j` of a chain, with the charge `c`**, at the data
`D` of the slab `j` above the level, the data `D'` of the slab below it, and the cut variables
`ξ` of the level: the weight of the cut cells of a mirror (`crossingIntegrand`) at the differences
of the data of the two slabs at the cut cells (`CubicalCochain.cutUpper`,
`CubicalCochain.cutLower`). -/
noncomputable def levelWeight (q : ℝ) (j : Fin r) (c : cutCells e hfin (o j.castSucc) k → ℤ)
    (D : SlabCellVar e hfin 0 ℝ ℤ k (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ))
    (D' : SlabCellVar e hfin 0 ℝ ℤ k (o ((finRotate r).symm j).castSucc)
      (h (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) +
        o ((finRotate r).symm j).succ))
    (ξ : (cutCells e hfin (o j.castSucc) k → ℝ) × (cutCells e hfin (o j.castSucc) (k + 1) → ℤ)) :
    ℂ :=
  crossingIntegrand q
    (cellIncidence e (Subtype.val : cutCells e hfin (o j.castSucc) (k + 1) → _)
      (Subtype.val : cutCells e hfin (o j.castSucc) k → CubicalCell X ι k))
    (cellIncidence e (Subtype.val : cutCells e hfin (o j.castSucc) (k + 2) → _)
      (Subtype.val : cutCells e hfin (o j.castSucc) (k + 1) → CubicalCell X ι (k + 1))) c
    (cutUpper e hfin D.1 - cutLower e hfin (s ((finRotate r).symm j).succ -
      s ((finRotate r).symm j).castSucc) (o j.castSucc) D'.1)
    (cutUpper e hfin D.2 - cutLower e hfin (s ((finRotate r).symm j).succ -
      s ((finRotate r).symm j).castSucc) (o j.castSucc) D'.2) ξ

/-- **The weight of the cells cut by the level `j` of a chain, times a charge character, is the
weight of the cut cells of a mirror** at the differences of the data of the slab `j` above the
level and the slab `j - 1` below it, at the cut variables of the level (`levelWeight`). -/
theorem torusCutWeight_mul_eq_levelWeight {e' : ι → T}
    (hπe : ∀ i, π (e i) = e' i) (q : ℝ) (ho : o (Fin.last r) = o 0)
    (hπ : π (s (Fin.last r) - s 0) = 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ) (j : Fin r)
    (c : cutCells e hfin (o j.castSucc) k → ℤ)
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) :
    ((torusCutWeight π e hfin (o j.castSucc) e' q (s j.castSucc) p : ℝ) : ℂ) *
        (Circle.exp (2 * Real.pi / q *
          ∑ b, c b * cutRead π e hfin (o j.castSucc) (s j.castSucc) p.1 b) : ℂ) =
      levelWeight e hfin s o q j c
        (readSlab π e hfin 0 (s j.castSucc) (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ)
          p)
        (readSlab π e hfin 0 (s ((finRotate r).symm j).castSucc)
          (o ((finRotate r).symm j).castSucc) (h (s ((finRotate r).symm j).succ -
            s ((finRotate r).symm j).castSucc) + o ((finRotate r).symm j).succ) p)
        (cutRead π e hfin (o j.castSucc) (s j.castSucc) p.1,
          cutRead π e hfin (o j.castSucc) (s j.castSucc) p.2) := by
  unfold levelWeight
  classical
  set j' := (finRotate r).symm j with hj'
  have hv : π (s j'.castSucc + (s j'.succ - s j'.castSucc)) = π (s j.castSucc) := by
    rw [add_sub_cancel, map_succ_eq_map_castSucc_finRotate hπ, hj', Equiv.apply_symm_apply]
  have hHa : o j.castSucc + 1 ≤ h (s j.succ - s j.castSucc) + o j.succ := by
    have := hgap j
    omega
  have hHb : h (s j'.succ - s j'.castSucc) + o j'.succ =
      h (s j'.succ - s j'.castSucc) + o j.castSucc := by
    rw [hj', apply_succ_finRotate_symm ho j]
  have hob : o j'.castSucc + 1 ≤ h (s j'.succ - s j'.castSucc) + o j'.succ := by
    have := hgap j'
    omega
  -- the field strength and the curl at the cut cells
  have hF (σ : cutCells e hfin (o j.castSucc) (k + 1)) :
      torusField q e' p (cellProj π (cellTranslate (s j.castSucc) σ.1)) =
        ((cutUpper e hfin (readSlab π e hfin 0 (s j.castSucc) (o j.castSucc)
            (h (s j.succ - s j.castSucc) + o j.succ) p).1 -
          cutLower e hfin (s j'.succ - s j'.castSucc) (o j.castSucc)
            (readSlab π e hfin 0 (s j'.castSucc) (o j'.castSucc)
              (h (s j'.succ - s j'.castSucc) + o j'.succ) p).1) +
          (cellIncidence e (Subtype.val : cutCells e hfin (o j.castSucc) (k + 1) → _)
            (Subtype.val : cutCells e hfin (o j.castSucc) k → CubicalCell X ι k)).map
              (Int.cast : ℤ → ℝ) *ᵥ cutRead π e hfin (o j.castSucc) (s j.castSucc) p.1) σ +
          q * cutRead π e hfin (o j.castSucc) (s j.castSucc) p.2 σ := by
    rw [torusField, coboundary_cut_eq_mulVec hπe hv hHa hHb hob p.1 σ]
    rfl
  have hC (Q : cutCells e hfin (o j.castSucc) (k + 2)) :
      coboundary e' (k + 1) p.2 (cellProj π (cellTranslate (s j.castSucc) Q.1)) =
        ((cutUpper e hfin (readSlab π e hfin 0 (s j.castSucc) (o j.castSucc)
            (h (s j.succ - s j.castSucc) + o j.succ) p).2 -
          cutLower e hfin (s j'.succ - s j'.castSucc) (o j.castSucc)
            (readSlab π e hfin 0 (s j'.castSucc) (o j'.castSucc)
              (h (s j'.succ - s j'.castSucc) + o j'.succ) p).2) +
          (cellIncidence e (Subtype.val : cutCells e hfin (o j.castSucc) (k + 2) → _)
            (Subtype.val : cutCells e hfin (o j.castSucc) (k + 1) → CubicalCell X ι (k + 1))) *ᵥ
              cutRead π e hfin (o j.castSucc) (s j.castSucc) p.2) Q := by
    have hid (D : Matrix (cutCells e hfin (o j.castSucc) (k + 2))
        (cutCells e hfin (o j.castSucc) (k + 1)) ℤ) : D.map (Int.cast : ℤ → ℤ) = D :=
      Matrix.ext fun _ _ ↦ Int.cast_id
    rw [coboundary_cut_eq_mulVec hπe hv hHa hHb hob p.2 Q, hid]
    rfl
  rw [torusCutWeight, ← Finset.prod_coe_sort (cutCells e hfin (o j.castSucc) (k + 1)),
    ← Finset.prod_coe_sort (cutCells e hfin (o j.castSucc) (k + 2))]
  simp only [hF, hC]
  rw [Finset.prod_boole, crossingIntegrand]
  refine (mul_comm _ _).trans ?_
  congr 2
  split_ifs with h1 h2 h2
  · rw [mul_one, ← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  · exact absurd (funext fun Q ↦ h1 Q (Finset.mem_univ Q)) h2
  · exact absurd (fun Q _ ↦ congrFun h2 Q) h1
  · rw [mul_zero]

/-- **The weight of the cut cells of a level is jointly measurable** in the data of the two slabs
of the level and the cut variables. -/
theorem measurable_levelWeight (q : ℝ) (j : Fin r) (c : cutCells e hfin (o j.castSucc) k → ℤ) :
    Measurable fun x : (SlabCellVar e hfin 0 ℝ ℤ k (o j.castSucc)
        (h (s j.succ - s j.castSucc) + o j.succ) ×
      SlabCellVar e hfin 0 ℝ ℤ k (o ((finRotate r).symm j).castSucc)
        (h (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) +
          o ((finRotate r).symm j).succ)) ×
      ((cutCells e hfin (o j.castSucc) k → ℝ) × (cutCells e hfin (o j.castSucc) (k + 1) → ℤ)) ↦
        levelWeight e hfin s o q j c x.1.1 x.1.2 x.2 := by
  classical
  have h1 := measurable_crossingIntegrand (r := q)
    (cellIncidence e (Subtype.val : cutCells e hfin (o j.castSucc) (k + 1) → _)
      (Subtype.val : cutCells e hfin (o j.castSucc) k → CubicalCell X ι k))
    (cellIncidence e (Subtype.val : cutCells e hfin (o j.castSucc) (k + 2) → _)
      (Subtype.val : cutCells e hfin (o j.castSucc) (k + 1) → CubicalCell X ι (k + 1))) c
  have h2 : Measurable fun x : (SlabCellVar e hfin 0 ℝ ℤ k (o j.castSucc)
        (h (s j.succ - s j.castSucc) + o j.succ) ×
      SlabCellVar e hfin 0 ℝ ℤ k (o ((finRotate r).symm j).castSucc)
        (h (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) +
          o ((finRotate r).symm j).succ)) ×
      ((cutCells e hfin (o j.castSucc) k → ℝ) × (cutCells e hfin (o j.castSucc) (k + 1) → ℤ)) ↦
        (((cutUpper e hfin x.1.1.1 - cutLower e hfin (s ((finRotate r).symm j).succ -
            s ((finRotate r).symm j).castSucc) (o j.castSucc) x.1.2.1 :
              cutCells e hfin (o j.castSucc) (k + 1) → ℝ),
          (cutUpper e hfin x.1.1.2 - cutLower e hfin (s ((finRotate r).symm j).succ -
            s ((finRotate r).symm j).castSucc) (o j.castSucc) x.1.2.2 :
              cutCells e hfin (o j.castSucc) (k + 2) → ℤ)), x.2) := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd
    · exact (((continuous_cutUpper (e := e) (hfin := hfin) (n := k)).measurable).comp
        measurable_fst.fst.fst).sub (((continuous_cutLower (e := e) (hfin := hfin) (n := k)
          _ _).measurable).comp measurable_fst.snd.fst)
    · exact (measurable_of_countable (fun z : (slabWindowCells e hfin 0 (o j.castSucc)
          (h (s j.succ - s j.castSucc) + o j.succ) (k + 1) → ℤ) ×
        (slabWindowCells e hfin 0 (o ((finRotate r).symm j).castSucc)
          (h (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) +
            o ((finRotate r).symm j).succ) (k + 1) → ℤ) ↦
          (cutUpper e hfin z.1 - cutLower e hfin (s ((finRotate r).symm j).succ -
            s ((finRotate r).symm j).castSucc) (o j.castSucc) z.2 :
              cutCells e hfin (o j.castSucc) (k + 2) → ℤ))).comp
        (f := fun x : (SlabCellVar e hfin 0 ℝ ℤ k (o j.castSucc)
            (h (s j.succ - s j.castSucc) + o j.succ) ×
          SlabCellVar e hfin 0 ℝ ℤ k (o ((finRotate r).symm j).castSucc)
            (h (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) +
              o ((finRotate r).symm j).succ)) ×
          ((cutCells e hfin (o j.castSucc) k → ℝ) ×
            (cutCells e hfin (o j.castSucc) (k + 1) → ℤ)) ↦ (x.1.1.2, x.1.2.2)) (by fun_prop)
  have h3 := h1.comp h2
  exact h3

/-! ### The dual mirror space of a level: the Gram vectors of its two slabs -/

variable (e hfin) in
/-- **The Gram variables of the cells cut by the level `a`** ([LP1] the dual variables of a
mirror, `eq:slab-dual-measure`): a real variable on each cut `(k + 1)`-cell and an integer one on
each cut `(k + 2)`-cell (the auxiliary variables of `crossingWeight_sub`). -/
abbrev GramVar (a : ℤ) (k : ℕ) : Type _ :=
  (cutCells e hfin a (k + 1) → ℝ) × (cutCells e hfin a (k + 2) → ℤ)

variable (e hfin) in
/-- **The constant of the Gram pairing of the level `a`**: `q^{-#L} (2/π)^{#S/2}`, `L` the cut
`k`-cells and `S` the cut `(k + 1)`-cells (nonnegative for `q > 0`). -/
noncomputable def gramConst (q : ℝ) (a : ℤ) (k : ℕ) : NNReal :=
  Real.toNNReal ((q ^ Fintype.card (cutCells e hfin a k))⁻¹ *
    √(2 / Real.pi) ^ Fintype.card (cutCells e hfin a (k + 1)))

variable (e hfin) in
/-- **The measure on the Gram variables**: the constant of the Gram pairing (`gramConst`) times
Lebesgue measure on `(0, q]` on each real variable and counting measure on the integer variables,
so that the cut cells of a level integrate to the Gram pairing of its two slabs
(`integral_levelWeight`). -/
noncomputable def gramMeasure (q : ℝ) (a : ℤ) (k : ℕ) : Measure (GramVar e hfin a k) :=
  gramConst e hfin q a k • (volume.restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 q)).prod Measure.count

instance (q : ℝ) (a : ℤ) (k : ℕ) : SigmaFinite (gramMeasure e hfin q a k) := by
  unfold gramMeasure
  infer_instance

variable (e hfin) in
/-- **The Gram vector of the slab above the level `a`**, with the charge `c` on the cut links:
the Gram vector of the charged crossing (`chargedGram`) at the data of the slab at the cut cells
(`CubicalCochain.cutUpper`), at the Gram variables `η`. -/
noncomputable def upperGram (q : ℝ) {a H : ℤ} (c : cutCells e hfin a k → ℤ)
    (D : SlabCellVar e hfin 0 ℝ ℤ k a H) (η : GramVar e hfin a k) : ℂ :=
  chargedGram q (cellIncidence e (Subtype.val : cutCells e hfin a (k + 1) → _)
      (Subtype.val : cutCells e hfin a k → CubicalCell X ι k))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1))) c
    (cutUpper e hfin D.1) (cutUpper e hfin D.2) η.1 η.2

variable (e hfin) in
/-- **The Gram vector of the slab below the level `a`**, the level read on the slab through the
translation `v` (`CubicalCochain.cutLower`). -/
noncomputable def lowerGram (q : ℝ) (v : X) (a : ℤ) {o H : ℤ} (c : cutCells e hfin a k → ℤ)
    (D : SlabCellVar e hfin 0 ℝ ℤ k o H) (η : GramVar e hfin a k) : ℂ :=
  chargedGram q (cellIncidence e (Subtype.val : cutCells e hfin a (k + 1) → _)
      (Subtype.val : cutCells e hfin a k → CubicalCell X ι k))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1))) c
    (cutLower e hfin v a D.1) (cutLower e hfin v a D.2) η.1 η.2

/-- **Integrating out the cut variables of a level** ([LP1] `eq:slab-photon-gluing`): the weight
of the cells cut by the level `j` integrates to the Gram pairing of the two slabs of the level,
`∫ K_j(c; D, D') = ∫ Γ⁺(c; D) conj Γ⁻(c; D') dγ`, `γ` the Gram measure (`gramMeasure`, the
constant `q^{-#L} (2/π)^{#S/2}`, `L` the cut links and `S` the cut plaquettes)
(`integral_crossingIntegrand`, `chargedCrossing_sub`). -/
theorem integral_levelWeight {q : ℝ} (hq : 0 < q) (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (j : Fin r)
    (c : cutCells e hfin (o j.castSucc) k → ℤ)
    (D : SlabCellVar e hfin 0 ℝ ℤ k (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ))
    (D' : SlabCellVar e hfin 0 ℝ ℤ k (o ((finRotate r).symm j).castSucc)
      (h (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) +
        o ((finRotate r).symm j).succ)) :
    ∫ ξ, levelWeight e hfin s o q j c D D' ξ
        ∂(cutMeasure e hfin k (boxReal q 0) (Measure.count : Measure ℤ) (o j.castSucc)) =
      ∫ η, upperGram e hfin q c D η * conj (lowerGram e hfin q
        (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) (o j.castSucc) c
          D' η) ∂(gramMeasure e hfin q (o j.castSucc) k) := by
  have hcut : cutMeasure e hfin k (boxReal q 0) (Measure.count : Measure ℤ) (o j.castSucc) =
      (volume.restrict (Set.univ.pi fun _ : cutCells e hfin (o j.castSucc) k ↦
        Set.Ioc 0 (0 + q))).prod Measure.count := by
    rw [cutMeasure, Measure.pi_count, volume_pi, Measure.restrict_pi_pi]
  have hc : 0 ≤ (q ^ Fintype.card (cutCells e hfin (o j.castSucc) k))⁻¹ *
      √(2 / Real.pi) ^ Fintype.card (cutCells e hfin (o j.castSucc) (k + 1)) := by positivity
  unfold levelWeight
  rw [hcut, integral_crossingIntegrand hq 0 (cellIncidence_mul_cellIncidence_cut hδ _),
    chargedCrossing_sub hq (cellIncidence_mul_cellIncidence_cut hδ _), gramMeasure,
    integral_smul_nnreal_measure, NNReal.smul_def, gramConst, Real.coe_toNNReal _ hc,
    Complex.real_smul]
  rfl

/-- **The weight of the cells cut by a level integrates in norm to at most
`(2 + √(2π)/q)^{#S} q^{#L}`**, uniformly in the charge and the data of the two slabs. -/
theorem lintegral_enorm_levelWeight_le {q : ℝ} (hq : 0 < q) (j : Fin r)
    (c : cutCells e hfin (o j.castSucc) k → ℤ)
    (D : SlabCellVar e hfin 0 ℝ ℤ k (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ))
    (D' : SlabCellVar e hfin 0 ℝ ℤ k (o ((finRotate r).symm j).castSucc)
      (h (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) +
        o ((finRotate r).symm j).succ)) :
    ∫⁻ ξ, ‖levelWeight e hfin s o q j c D D' ξ‖ₑ
        ∂(cutMeasure e hfin k (boxReal q 0) (Measure.count : Measure ℤ) (o j.castSucc)) ≤
      ENNReal.ofReal (2 + √(2 * Real.pi) / q) ^
          Fintype.card (cutCells e hfin (o j.castSucc) (k + 1)) *
        ENNReal.ofReal q ^ Fintype.card (cutCells e hfin (o j.castSucc) k) := by
  rw [cutMeasure, Measure.pi_count, show (Measure.pi fun _ : cutCells e hfin (o j.castSucc) k ↦
    boxReal q 0) = volume.restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 (0 + q)) by
      rw [volume_pi, Measure.restrict_pi_pi]]
  unfold levelWeight
  exact lintegral_enorm_crossingIntegrand_le hq 0 _ _ c _ _

omit [DecidableEq X] in
/-- The data of a slab at the cells cut by its lower level, paired with the Gram variables, depend
measurably on the slab and the Gram variables. -/
theorem measurable_cutUpper_gram {a H : ℤ} :
    Measurable fun x : SlabCellVar e hfin 0 ℝ ℤ k a H × GramVar e hfin a k ↦
      (((cutUpper e hfin x.1.1 : cutCells e hfin a (k + 1) → ℝ), x.2.1),
        ((cutUpper e hfin x.1.2 : cutCells e hfin a (k + 2) → ℤ), x.2.2)) := by
  refine Measurable.prodMk (Measurable.prodMk ?_ measurable_snd.fst)
    (Measurable.prodMk ?_ measurable_snd.snd)
  · exact (continuous_cutUpper (e := e) (hfin := hfin) (n := k) (o := a) (H := H)).measurable.comp
      measurable_fst.fst
  · exact (measurable_of_countable (fun z : slabWindowCells e hfin 0 a H (k + 1) → ℤ ↦
      cutUpper e hfin z)).comp measurable_fst.snd

omit [DecidableEq X] in
/-- The data of a slab at the cells cut by its upper level, paired with the Gram variables, depend
measurably on the slab and the Gram variables. -/
theorem measurable_cutLower_gram (v : X) (a : ℤ) {o' H : ℤ} :
    Measurable fun x : SlabCellVar e hfin 0 ℝ ℤ k o' H × GramVar e hfin a k ↦
      (((cutLower e hfin v a x.1.1 : cutCells e hfin a (k + 1) → ℝ), x.2.1),
        ((cutLower e hfin v a x.1.2 : cutCells e hfin a (k + 2) → ℤ), x.2.2)) := by
  refine Measurable.prodMk (Measurable.prodMk ?_ measurable_snd.fst)
    (Measurable.prodMk ?_ measurable_snd.snd)
  · exact (continuous_cutLower (e := e) (hfin := hfin) (n := k) v a (o := o')
      (H := H)).measurable.comp measurable_fst.fst
  · exact (measurable_of_countable (fun z : slabWindowCells e hfin 0 o' H (k + 1) → ℤ ↦
      cutLower e hfin v a z)).comp measurable_fst.snd

/-- **The Gram vectors of the slab above a level are jointly measurable.** -/
theorem measurable_upperGram (q : ℝ) {a H : ℤ} (c : cutCells e hfin a k → ℤ) :
    Measurable fun x : SlabCellVar e hfin 0 ℝ ℤ k a H × GramVar e hfin a k ↦
      upperGram e hfin q c x.1 x.2 := by
  have h1 := measurable_chargedGram (r := q) (cellIncidence e
    (Subtype.val : cutCells e hfin a (k + 1) → _) (Subtype.val : cutCells e hfin a k → _))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1))) c
  have h3 := h1.comp (measurable_cutUpper_gram (e := e) (hfin := hfin) (k := k) (a := a) (H := H))
  exact h3

/-- **The Gram vectors of the slab below a level are jointly measurable.** -/
theorem measurable_lowerGram (q : ℝ) (v : X) (a : ℤ) {o' H : ℤ} (c : cutCells e hfin a k → ℤ) :
    Measurable fun x : SlabCellVar e hfin 0 ℝ ℤ k o' H × GramVar e hfin a k ↦
      lowerGram e hfin q v a c x.1 x.2 := by
  have h1 := measurable_chargedGram (r := q) (cellIncidence e
    (Subtype.val : cutCells e hfin a (k + 1) → _) (Subtype.val : cutCells e hfin a k → _))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1))) c
  have h3 := h1.comp
    (measurable_cutLower_gram (e := e) (hfin := hfin) (k := k) (o' := o') (H := H) v a)
  exact h3

variable (e hfin) in
/-- **The envelope of the Gram vectors of the slab above the level `a`** (`gramEnvelope`): it
bounds the Gram vectors of every charge (`enorm_upperGram_le`). -/
noncomputable def upperEnvelope (q : ℝ) {a H : ℤ} (D : SlabCellVar e hfin 0 ℝ ℤ k a H)
    (η : GramVar e hfin a k) : ℝ≥0∞ :=
  gramEnvelope q (cellIncidence e (Subtype.val : cutCells e hfin a (k + 1) → _)
      (Subtype.val : cutCells e hfin a k → CubicalCell X ι k))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1)))
    (cutUpper e hfin D.1) (cutUpper e hfin D.2) η.1 η.2

variable (e hfin) in
/-- **The envelope of the Gram vectors of the slab below the level `a`.** -/
noncomputable def lowerEnvelope (q : ℝ) (v : X) (a : ℤ) {o' H : ℤ}
    (D : SlabCellVar e hfin 0 ℝ ℤ k o' H) (η : GramVar e hfin a k) : ℝ≥0∞ :=
  gramEnvelope q (cellIncidence e (Subtype.val : cutCells e hfin a (k + 1) → _)
      (Subtype.val : cutCells e hfin a k → CubicalCell X ι k))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1)))
    (cutLower e hfin v a D.1) (cutLower e hfin v a D.2) η.1 η.2

theorem enorm_upperGram_le (q : ℝ) {a H : ℤ} (c : cutCells e hfin a k → ℤ)
    (D : SlabCellVar e hfin 0 ℝ ℤ k a H) (η : GramVar e hfin a k) :
    ‖upperGram e hfin q c D η‖ₑ ≤ upperEnvelope e hfin q D η :=
  enorm_chargedGram_le_gramEnvelope _ _ c _ _ _ _

theorem enorm_lowerGram_le (q : ℝ) (v : X) (a : ℤ) {o' H : ℤ} (c : cutCells e hfin a k → ℤ)
    (D : SlabCellVar e hfin 0 ℝ ℤ k o' H) (η : GramVar e hfin a k) :
    ‖lowerGram e hfin q v a c D η‖ₑ ≤ lowerEnvelope e hfin q v a D η :=
  enorm_chargedGram_le_gramEnvelope _ _ c _ _ _ _

theorem measurable_upperEnvelope (q : ℝ) {a H : ℤ} :
    Measurable fun x : SlabCellVar e hfin 0 ℝ ℤ k a H × GramVar e hfin a k ↦
      upperEnvelope e hfin q x.1 x.2 := by
  have h1 := measurable_gramEnvelope (r := q) (cellIncidence e
    (Subtype.val : cutCells e hfin a (k + 1) → _) (Subtype.val : cutCells e hfin a k → _))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1)))
  have h3 := h1.comp (measurable_cutUpper_gram (e := e) (hfin := hfin) (k := k) (a := a) (H := H))
  exact h3

theorem measurable_lowerEnvelope (q : ℝ) (v : X) (a : ℤ) {o' H : ℤ} :
    Measurable fun x : SlabCellVar e hfin 0 ℝ ℤ k o' H × GramVar e hfin a k ↦
      lowerEnvelope e hfin q v a x.1 x.2 := by
  have h1 := measurable_gramEnvelope (r := q) (cellIncidence e
    (Subtype.val : cutCells e hfin a (k + 1) → _) (Subtype.val : cutCells e hfin a k → _))
    (cellIncidence e (Subtype.val : cutCells e hfin a (k + 2) → _)
      (Subtype.val : cutCells e hfin a (k + 1) → CubicalCell X ι (k + 1)))
  have h3 := h1.comp
    (measurable_cutLower_gram (e := e) (hfin := hfin) (k := k) (o' := o') (H := H) v a)
  exact h3

/-- The square integral of the envelopes of the Gram vectors of a level, uniformly in the data of
the slab: `c M · q^{#S} M`, `M = (2 + √π / q)^{#S} q^{#L}`, `c` the constant of the Gram measure
(`lintegral_gramEnvelope_sq_le`). -/
noncomputable abbrev envelopeBound (q : ℝ) (a : ℤ) (k : ℕ) : ℝ≥0∞ :=
  (gramConst e hfin q a k : ℝ≥0∞) *
    (ENNReal.ofReal (2 + √Real.pi / q) ^ Fintype.card (cutCells e hfin a (k + 1)) *
        ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a k) *
      (ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a (k + 1)) *
        (ENNReal.ofReal (2 + √Real.pi / q) ^ Fintype.card (cutCells e hfin a (k + 1)) *
          ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a k))))

omit [DecidableEq X] [LinearOrder ι] in
theorem envelopeBound_ne_top (q : ℝ) (a : ℤ) (k : ℕ) :
    envelopeBound (e := e) (hfin := hfin) q a k ≠ ⊤ := by
  unfold envelopeBound
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_)
    (ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top ?_ ?_))) <;>
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem lintegral_upperEnvelope_sq_le {q : ℝ} (hq : 0 < q) {a H : ℤ}
    (D : SlabCellVar e hfin 0 ℝ ℤ k a H) :
    ∫⁻ η, upperEnvelope e hfin q D η ^ 2 ∂(gramMeasure e hfin q a k) ≤
      envelopeBound (e := e) (hfin := hfin) q a k := by
  rw [gramMeasure, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  exact mul_le_mul_right (lintegral_gramEnvelope_sq_le hq _ _ _ _) _

theorem lintegral_lowerEnvelope_sq_le {q : ℝ} (hq : 0 < q) (v : X) (a : ℤ) {o' H : ℤ}
    (D : SlabCellVar e hfin 0 ℝ ℤ k o' H) :
    ∫⁻ η, lowerEnvelope e hfin q v a D η ^ 2 ∂(gramMeasure e hfin q a k) ≤
      envelopeBound (e := e) (hfin := hfin) q a k := by
  rw [gramMeasure, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  exact mul_le_mul_right (lintegral_gramEnvelope_sq_le hq _ _ _ _) _

variable (e hfin) in
/-- The bound of the Gram pairings of a level (`lintegral_enorm_gramPair_le`): the constant of the
Gram measure times the bound of the envelopes times the bound of their integrals. -/
noncomputable def gramPairBound (q : ℝ) (a : ℤ) (k : ℕ) : ℝ≥0∞ :=
  (gramConst e hfin q a k : ℝ≥0∞) *
    ((ENNReal.ofReal (2 + √Real.pi / q) ^ Fintype.card (cutCells e hfin a (k + 1)) *
        ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a k)) *
      (ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a (k + 1)) *
        (ENNReal.ofReal (2 + √Real.pi / q) ^ Fintype.card (cutCells e hfin a (k + 1)) *
          ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a k))))

omit [DecidableEq X] [LinearOrder ι] in
theorem gramPairBound_ne_top (q : ℝ) (a : ℤ) (k : ℕ) : gramPairBound e hfin q a k ≠ ⊤ := by
  unfold gramPairBound
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_)
    (ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top ?_ ?_))) <;>
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- **The Gram pairings of a level are integrable over the Gram variables**, uniformly in the data
of its two slabs and the charges: the envelope of the slab below is bounded (`gramEnvelope_le`) and
that of the slab above is integrable (`lintegral_gramEnvelope_le`). -/
theorem lintegral_enorm_gramPair_le {q : ℝ} (hq : 0 < q) {a H o' H' : ℤ}
    (c c' : cutCells e hfin a k → ℤ) (D : SlabCellVar e hfin 0 ℝ ℤ k a H) (v : X)
    (D' : SlabCellVar e hfin 0 ℝ ℤ k o' H') :
    ∫⁻ η, ‖upperGram e hfin q c D η * conj (lowerGram e hfin q v a c' D' η)‖ₑ
        ∂(gramMeasure e hfin q a k) ≤ gramPairBound e hfin q a k := by
  set M := ENNReal.ofReal (2 + √Real.pi / q) ^ Fintype.card (cutCells e hfin a (k + 1)) *
    ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a k) with hM
  have hMg : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hraw : ∫⁻ η, ‖upperGram e hfin q c D η * conj (lowerGram e hfin q v a c' D' η)‖ₑ
      ∂((volume.restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 q)).prod Measure.count) ≤
      M * (ENNReal.ofReal q ^ Fintype.card (cutCells e hfin a (k + 1)) * M) := by
    calc _ ≤ ∫⁻ η, M * upperEnvelope e hfin q D η
          ∂((volume.restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 q)).prod Measure.count) := by
          refine lintegral_mono fun η ↦ ?_
          rw [enorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm, mul_comm M]
          exact mul_le_mul' (enorm_upperGram_le _ _ _ _)
            ((enorm_lowerGram_le _ _ _ _ _ _).trans (gramEnvelope_le hq _ _ _ _ _ _))
      _ = M * ∫⁻ η, upperEnvelope e hfin q D η
          ∂((volume.restrict (Set.univ.pi fun _ ↦ Set.Ioc 0 q)).prod Measure.count) :=
        lintegral_const_mul' _ _ hMg
      _ ≤ _ := mul_le_mul_right (lintegral_gramEnvelope_le hq _ _ _ _) _
  rw [gramMeasure, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, gramPairBound]
  exact mul_le_mul_right hraw _

/-- **Slab kernels on the dual mirror spaces dominated by the slab Gaussian and the Gram envelopes
are Hilbert–Schmidt** ([LP1] `eq:slab-kernel-bound` on the dual mirror spaces): for a slab of
half-width `0` from the level `o` to the translate by `v` of the level `o'` (`H = h v + o'`,
`o < H`), if `‖g((x, η), y, (x', η'))_{I' I}‖ ≤ C e^{-κ ∑ F²} Ψ⁺(η) Ψ⁻(η')` on the assembled slab,
`Ψ±` the envelopes of the Gram vectors of its two levels, then the absolute kernel of `g` is
square integrable on the two dual mirror spaces with the modes. -/
theorem lintegral_dualSlabKernel_sq_ne_top {J : Type*} [Finite J] [MeasurableSpace J]
    {q : ℝ} (hq : 0 < q) {κ : ℝ} (hκ : 0 < κ) {v : X} {a a' H : ℤ} (hHv : H = h v + a')
    (hH : a + 0 + 0 < h v + a')
    {g : CollarCellVar e hfin 0 ℝ ℤ k a × GramVar e hfin a k →
      InteriorCellVar e hfin 0 ℝ ℤ k a H → CollarCellVar e hfin 0 ℝ ℤ k a' × GramVar e hfin a' k →
        Matrix J J ℂ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hg : ∀ ξ y ξ' I' I, ‖g ξ y ξ' I' I‖ₑ ≤
      C * ENNReal.ofReal (slabGauss e hfin 0 q κ v a' (slabAssemble e hfin 0 v a a' H ξ.1 y ξ'.1)) *
        upperEnvelope e hfin q (slabAssemble e hfin 0 v a a' H ξ.1 y ξ'.1) ξ.2 *
        lowerEnvelope e hfin q v a' (slabAssemble e hfin 0 v a a' H ξ.1 y ξ'.1) ξ'.2) :
    ∫⁻ x, (∫⁻ y, ‖g x.2.1 y x.1.1 x.1.2 x.2.2‖ₑ
        ∂(interiorMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a H)) ^ 2
      ∂((((collarMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a').prod
          (gramMeasure e hfin q a' k)).prod (Measure.count : Measure J)).prod
        (((collarMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a).prod
          (gramMeasure e hfin q a k)).prod Measure.count)) ≠ ⊤ := by
  have := Fintype.ofFinite J
  have hD := measurable_slabAssemble (e := e) (hfin := hfin) (δ := 0) (M₁ := ℝ) (M₂ := ℤ)
    (k := k) v a a' H
  have ham : Measurable fun t : (CollarCellVar e hfin 0 ℝ ℤ k a ×
      InteriorCellVar e hfin 0 ℝ ℤ k a H) × CollarCellVar e hfin 0 ℝ ℤ k a' ↦
        ENNReal.ofReal (slabGauss e hfin 0 q κ v a' (slabAssemble e hfin 0 v a a' H t.1.1 t.1.2
          t.2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_slabGauss (r := q) κ v a').comp hD)
  have hUm : Measurable fun t : ((CollarCellVar e hfin 0 ℝ ℤ k a ×
      InteriorCellVar e hfin 0 ℝ ℤ k a H) × CollarCellVar e hfin 0 ℝ ℤ k a') ×
        GramVar e hfin a k ↦
      upperEnvelope e hfin q (slabAssemble e hfin 0 v a a' H t.1.1.1 t.1.1.2 t.1.2) t.2 :=
    (measurable_upperEnvelope (e := e) (hfin := hfin) q).comp
      (f := fun t : ((CollarCellVar e hfin 0 ℝ ℤ k a × InteriorCellVar e hfin 0 ℝ ℤ k a H) ×
        CollarCellVar e hfin 0 ℝ ℤ k a') × GramVar e hfin a k ↦
          (slabAssemble e hfin 0 v a a' H t.1.1.1 t.1.1.2 t.1.2, t.2))
      (Measurable.prodMk (hD.comp measurable_fst) measurable_snd)
  have hVm : Measurable fun t : ((CollarCellVar e hfin 0 ℝ ℤ k a ×
      InteriorCellVar e hfin 0 ℝ ℤ k a H) × CollarCellVar e hfin 0 ℝ ℤ k a') ×
        GramVar e hfin a' k ↦
      lowerEnvelope e hfin q v a' (slabAssemble e hfin 0 v a a' H t.1.1.1 t.1.1.2 t.1.2) t.2 :=
    (measurable_lowerEnvelope (e := e) (hfin := hfin) q v a').comp
      (f := fun t : ((CollarCellVar e hfin 0 ℝ ℤ k a × InteriorCellVar e hfin 0 ℝ ℤ k a H) ×
        CollarCellVar e hfin 0 ℝ ℤ k a') × GramVar e hfin a' k ↦
          (slabAssemble e hfin 0 v a a' H t.1.1.1 t.1.1.2 t.1.2, t.2))
      (Measurable.prodMk (hD.comp measurable_fst) measurable_snd)
  -- the pointwise Cauchy–Schwarz bound in the interior
  have hpt (x : ((CollarCellVar e hfin 0 ℝ ℤ k a' × GramVar e hfin a' k) × J) ×
      ((CollarCellVar e hfin 0 ℝ ℤ k a × GramVar e hfin a k) × J)) :
      (∫⁻ y, ‖g x.2.1 y x.1.1 x.1.2 x.2.2‖ₑ
        ∂(interiorMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a H)) ^ 2 ≤
      (∫⁻ y, C * ENNReal.ofReal (slabGauss e hfin 0 q κ v a'
          (slabAssemble e hfin 0 v a a' H x.2.1.1 y x.1.1.1))
          ∂(interiorMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a H)) *
        ∫⁻ y, C * ENNReal.ofReal (slabGauss e hfin 0 q κ v a'
          (slabAssemble e hfin 0 v a a' H x.2.1.1 y x.1.1.1)) *
          (upperEnvelope e hfin q (slabAssemble e hfin 0 v a a' H x.2.1.1 y x.1.1.1) x.2.1.2 *
            lowerEnvelope e hfin q v a' (slabAssemble e hfin 0 v a a' H x.2.1.1 y x.1.1.1)
              x.1.1.2) ^ 2
          ∂(interiorMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a H) := by
    refine (pow_le_pow_left₀ zero_le (lintegral_mono fun y ↦ (hg _ y _ _ _).trans_eq
      (mul_assoc _ _ _)) 2).trans ?_
    exact ENNReal.lintegral_mul_sq_le
      ((measurable_const.mul (ham.comp (f := fun y ↦ ((x.2.1.1, y), x.1.1.1))
        (by fun_prop))).aemeasurable)
      (((hUm.comp (f := fun y ↦ (((x.2.1.1, y), x.1.1.1), x.2.1.2)) (by fun_prop)).mul
        (hVm.comp (f := fun y ↦ (((x.2.1.1, y), x.1.1.1), x.1.1.2)) (by fun_prop))).aemeasurable)
  set F : CollarCellVar e hfin 0 ℝ ℤ k a × GramVar e hfin a k →
      CollarCellVar e hfin 0 ℝ ℤ k a' × GramVar e hfin a' k → ℝ≥0∞ := fun ξ ξ' ↦
    (∫⁻ y, C * ENNReal.ofReal (slabGauss e hfin 0 q κ v a'
        (slabAssemble e hfin 0 v a a' H ξ.1 y ξ'.1))
        ∂(interiorMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a H)) *
      ∫⁻ y, C * ENNReal.ofReal (slabGauss e hfin 0 q κ v a'
        (slabAssemble e hfin 0 v a a' H ξ.1 y ξ'.1)) *
        (upperEnvelope e hfin q (slabAssemble e hfin 0 v a a' H ξ.1 y ξ'.1) ξ.2 *
          lowerEnvelope e hfin q v a' (slabAssemble e hfin 0 v a a' H ξ.1 y ξ'.1) ξ'.2) ^ 2
        ∂(interiorMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a H) with hF
  have hfin2 : ∫⁻ ξ', ∫⁻ ξ, F ξ ξ' ∂((collarMeasure e hfin 0 k (boxReal q 0)
      (Measure.count : Measure ℤ) a).prod (gramMeasure e hfin q a k))
      ∂((collarMeasure e hfin 0 k (boxReal q 0) (Measure.count : Measure ℤ) a').prod
        (gramMeasure e hfin q a' k)) ≠ ⊤ :=
    lintegral_lintegral_mul_gram_ne_top _ _ _ _ _ (a := fun x y x' ↦ ENNReal.ofReal
      (slabGauss e hfin 0 q κ v a' (slabAssemble e hfin 0 v a a' H x y x')))
      (U := fun x y x' η ↦ upperEnvelope e hfin q (slabAssemble e hfin 0 v a a' H x y x') η)
      (V := fun x y x' η' ↦ lowerEnvelope e hfin q v a' (slabAssemble e hfin 0 v a a' H x y x')
        η') ham hUm hVm (c := fun x ↦ ENNReal.ofReal (collarGauss e hfin 0 q κ x))
      (c' := fun x' ↦ ENNReal.ofReal (collarGauss e hfin 0 q κ x'))
      (ENNReal.measurable_ofReal.comp (measurable_collarGauss κ a))
      (ENNReal.measurable_ofReal.comp (measurable_collarGauss κ a'))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.add_ne_top.2 ⟨envelopeBound_ne_top q a k, envelopeBound_ne_top q a' k⟩) hC
      (fun x x' ↦ lintegral_slabGauss_slabAssemble_le hq hκ 0 le_rfl hHv hH x x')
      (fun x y x' ↦ (lintegral_upperEnvelope_sq_le hq _).trans le_self_add)
      (fun x y x' ↦ (lintegral_lowerEnvelope_sq_le hq v a' _).trans le_add_self)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (lintegral_collarGauss_sq_le hq hκ 0 a))
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (lintegral_collarGauss_sq_le hq hκ 0 a'))
  refine ne_top_of_le_ne_top ?_ ((lintegral_mono hpt).trans (lintegral_prod_le _))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x ↦ lintegral_prod_count_le (J := J) _
    fun ξ ↦ F ξ x.1)
  refine ne_top_of_le_ne_top ?_ (lintegral_prod_count_le (J := J) _
    fun ξ' ↦ (∫⁻ ξ, F ξ ξ' ∂((collarMeasure e hfin 0 k (boxReal q 0)
      (Measure.count : Measure ℤ) a).prod (gramMeasure e hfin q a k))) * (Fintype.card J : ℝ≥0∞))
  rw [lintegral_mul_const' _ _ (ENNReal.natCast_ne_top _)]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hfin2 (ENNReal.natCast_ne_top _))
    (ENNReal.natCast_ne_top _)

end AbelianGauge

/-! ### The charges of the Fock states at a link level -/

namespace AffineSignedPerm

section Charge

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) {Sp : Type*}

/-- **The link under a bond of type `n + 1` is translated with the photon site.** -/
theorem bondLink_add (x : X × SignedPerm (Fin (n + 1))) (v : X) :
    bondLink p (x.1 + v, x.2) = cellTranslate v (bondLink p x) := by
  by_cases hs : x.2.left (x.2.right 0) = 1
  · simp only [bondLink, hs, ↓reduceIte]
    rfl
  · simp only [bondLink, hs, ↓reduceIte]
    refine CubicalCell.ext ?_ rfl
    simp only [linkEquiv_apply, cellTranslate_site]
    abel

/-- **A bond of type `n + 1` keeps the key, or moves the height and the key by `2 ε`**, `ε = ±1`
the sign of the key at its start: the photon site moves by `2 / ‖m‖² ⟨m, r e₀⟩` in height and the
sign of the key changes with `⟨m, r e₀⟩` (only at an axis normal, `‖m‖² = 1`, does the key move). -/
theorem chamberKey_chamberNeighbor_last_cases (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (x : X × SignedPerm (Fin (n + 1))) :
    chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) = chamberKey h m x ∨
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ chamberKey h m x = 2 * h x.1 + ε ∧
        h (chamberNeighbor p x (Fin.last (n + 1))).1 = h x.1 + 2 * ε ∧
        chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) = chamberKey h m x + 2 * ε := by
  have hw := coord_eq_of_dotProduct_self_dvd
    (show (x.2⁻¹ • m) ⬝ᵥ (x.2⁻¹ • m) ∣ 2 by rw [SignedPerm.dotProduct_smul_smul]; exact hm) 0
  have hc : 2 / (m ⬝ᵥ m) = 1 ∨ 2 / (m ⬝ᵥ m) = 2 := by
    rcases dotProduct_self_eq_one_or_two hm with h | h <;> simp [h]
  have hfst : h (chamberNeighbor p x (Fin.last (n + 1))).1 =
      h x.1 + 2 / (m ⬝ᵥ m) * (x.2⁻¹ • m) 0 := by
    rw [chamberNeighbor_last_fst_eq, map_add, hh, dotProduct_smul_single_zero]
  have happ := inv_smul_chamberNeighbor_last_apply p x m
  by_cases h0 : (x.2⁻¹ • m) 0 = 0
  · left
    have hside : (chamberNeighbor p x (Fin.last (n + 1))).2⁻¹ • m = x.2⁻¹ • m := by
      ext k
      rw [happ]
      split_ifs with hk
      · rw [hk, h0, neg_zero]
      · rfl
    rw [chamberKey, chamberKey, hside, hfst, h0, mul_zero, add_zero]
  · have hs1 : leadSign (x.2⁻¹ • m) = (x.2⁻¹ • m) 0 :=
      leadSign_eq_of h0 fun k hk ↦ absurd hk (Fin.not_lt_zero k)
    have hs2 : leadSign ((chamberNeighbor p x (Fin.last (n + 1))).2⁻¹ • m) =
        -(x.2⁻¹ • m) 0 := by
      rw [leadSign_eq_of (j := 0) (by rw [happ, ite_eq_left rfl]; exact neg_ne_zero.2 h0)
        fun k hk ↦ absurd hk (Fin.not_lt_zero k), happ, ite_eq_left rfl]
    have hk1 : chamberKey h m x = 2 * h x.1 + (x.2⁻¹ • m) 0 := by rw [chamberKey, hs1]
    have hk2 : chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) =
        2 * (h x.1 + 2 / (m ⬝ᵥ m) * (x.2⁻¹ • m) 0) - (x.2⁻¹ • m) 0 := by
      rw [chamberKey, hs2, hfst]
      ring
    rcases hc with hc | hc <;> rw [hc] at hk2 hfst
    · left
      rw [hk1, hk2]
      ring
    · right
      refine ⟨(x.2⁻¹ • m) 0, ?_, hk1, hfst, by rw [hk1, hk2]; ring⟩
      rcases hw with hw | hw | hw
      · exact absurd hw h0
      · exact .inl hw
      · exact .inr hw

/-- **A bond of type `n + 1` that moves the key moves the photon site.** -/
theorem chamberNeighbor_last_fst_ne (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (x : X × SignedPerm (Fin (n + 1)))
    (hk : chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) ≠ chamberKey h m x) :
    (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ x.1 := by
  rcases chamberKey_chamberNeighbor_last_cases p hm hh x with hk0 | ⟨ε, hε, -, hhy, -⟩
  · exact absurd hk0 hk
  · intro hc
    rw [hc] at hhy
    rcases hε with rfl | rfl <;> omega

/-- **A bond of type `n + 1` between sites of keys `2 o' ∓ 1` and `2 o' ± 1` lies over a link cut
by the level `o'`**: its sites lie at the heights `o' - 1` and `o' + 1`
(`chamberKey_chamberNeighbor_last_cases`). -/
theorem bondLink_mem_cutCells (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) {o' : ℤ} (x : X × SignedPerm (Fin (n + 1)))
    (hk : chamberKey h m x = 2 * o' - 1 ∧
        chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) = 2 * o' + 1 ∨
      chamberKey h m x = 2 * o' + 1 ∧
        chamberKey h m (chamberNeighbor p x (Fin.last (n + 1))) = 2 * o' - 1) :
    bondLink p x ∈ cutCells (fun i ↦ p (Pi.single i 1)) hfin o' 1 := by
  obtain ⟨b, hbl, hb⟩ := bondLink_eq_linkEquiv p x
  have hn := chamberNeighbor_last_fst p x
  have hxy : (h x.1 = o' - 1 ∧ h (chamberNeighbor p x (Fin.last (n + 1))).1 = o' + 1) ∨
      (h x.1 = o' + 1 ∧ h (chamberNeighbor p x (Fin.last (n + 1))).1 = o' - 1) := by
    rcases chamberKey_chamberNeighbor_last_cases p hm hh x with hk0 | ⟨ε, hε, hkx, hhy, hky⟩
    · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hε with rfl | rfl <;> omega
  set y := chamberNeighbor p x (Fin.last (n + 1))
  set d := x.2.right 0
  set t := h (p (Pi.single d 1))
  have hmin : (bondLink p x).heightMin h (fun i ↦ p (Pi.single i 1)) = h b + min 0 t := by
    rw [hbl, heightMin, linkEquiv_apply]
    simp [d, t]
  have hmax : (bondLink p x).heightMax h (fun i ↦ p (Pi.single i 1)) = h b + max 0 t := by
    rw [hbl, heightMax, linkEquiv_apply]
    simp [d, t]
  have hyt : h y.1 = h x.1 + ((x.2.left d : ℤˣ) : ℤ) * t := by
    rw [hn, map_add, map_zsmul, smul_eq_mul]
  rw [mem_cutCells]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hmin, hmax] <;>
    rcases hb with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> rw [hs] at hyt <;>
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

variable (h m) in
/-- **The chamber site of a crossing mode from which its bond leaves** (the site of the phase
`crossPhase`): the lower site of the pair for `ε = 0`, the upper one for `ε = 1`. -/
def crossSite {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2) : (X × SignedPerm (Fin (n + 1))) × Sp :=
  if (ofLex q).2 = 0 then (ofLex (ofLex q).1).1.1 else (ofLex (ofLex q).1).2.1

variable (h m) in
/-- The other site of the pair of a crossing mode. -/
def crossPartner {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2) :
    (X × SignedPerm (Fin (n + 1))) × Sp :=
  if (ofLex q).2 = 0 then (ofLex (ofLex q).1).2.1 else (ofLex (ofLex q).1).1.1

/-- The keys of the two sites of a crossing mode of the level `o'`. -/
theorem chamberKey_crossSite {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2) :
    chamberKey h m (crossSite h m q).1 = 2 * o' - 1 ∧
        chamberKey h m (crossPartner h m q).1 = 2 * o' + 1 ∨
      chamberKey h m (crossSite h m q).1 = 2 * o' + 1 ∧
        chamberKey h m (crossPartner h m q).1 = 2 * o' - 1 := by
  unfold crossSite crossPartner
  split_ifs
  · exact .inl ⟨(ofLex (ofLex q).1).1.2, (ofLex (ofLex q).1).2.2⟩
  · exact .inr ⟨(ofLex (ofLex q).1).2.2, (ofLex (ofLex q).1).1.2⟩

theorem crossPhase_eq (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X) {o' : ℤ}
    (q : chainMode h m Sp o' ×ₗ Fin 2) :
    crossPhase h m p u v q = bondPhase p u (siteAdd (crossSite h m q) v).1 (Fin.last (n + 1)) := by
  unfold crossPhase crossSite
  split_ifs <;> rfl

variable [DecidableEq X]

variable (h m) in
/-- **The charge of a crossing mode on the links cut by its level** ([LP1] the charges of the
crossing fermion fields): if the bond of type `n + 1` leaving the site of the mode (`crossSite`)
joins it to the other site of the pair, the sign of that bond on the link under it, and `0` on
every other cut link; `0` if no such bond joins the pair. -/
noncomputable def crossCharge (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) {o' : ℤ}
    (q : chainMode h m Sp o' ×ₗ Fin 2) : cutCells (fun i ↦ p (Pi.single i 1)) hfin o' 1 → ℤ :=
  fun b ↦ if chamberNeighbor p (crossSite h m q).1 (Fin.last (n + 1)) = (crossPartner h m q).1 ∧
      bondLink p (crossSite h m q).1 = b.1 then
    (((crossSite h m q).1.2.left ((crossSite h m q).1.2.right 0) : ℤˣ) : ℤ) else 0

variable (h m) in
/-- **The charge of a Fock state** of the crossing modes of a level, on the links cut by the
level: the sum of the charges of its modes. -/
noncomputable def fockCharge (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) {o' : ℤ}
    (I : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    cutCells (fun i ↦ p (Pi.single i 1)) hfin o' 1 → ℤ :=
  ∑ q ∈ I, crossCharge h m p hfin q

variable [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **An entry of the chamber Dirac matrix off the bonds of type `n + 1` does not depend on the
link field**: every other bond has the phase `1`. -/
theorem chamberDirac_eq_of_chamberNeighbor_last_ne (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {a b : (X × SignedPerm (Fin (n + 1))) × Sp} (hab : a ≠ b)
    (hl : chamberNeighbor p a.1 (Fin.last (n + 1)) ≠ b.1) :
    chamberDirac p γ w ρ M u a b = chamberDirac p γ w ρ M (fun _ ↦ 1) a b := by
  rw [chamberDirac_apply, chamberDirac_apply, ite_eq_right hab]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    simp only [hl, ↓reduceIte]
  · simp [bondPhase, hi]

/-- The crossing coefficient of a mode is the entry of the chamber Dirac matrix from its site to
the other site of its pair, with the sign `-1` for `ε = 0`. -/
theorem slabCross_apply_eq (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (v : X) {o' : ℤ}
    (q : chainMode h m Sp o' ×ₗ Fin 2) :
    slabCross h m p γ w ρ M u v q = (if (ofLex q).2 = 0 then -1 else 1) *
      chamberDirac p γ w ρ M u (siteAdd (crossSite h m q) v) (siteAdd (crossPartner h m q) v) := by
  unfold slabCross ExteriorAlgebra.crossCoeff crossSite crossPartner
  split_ifs <;> ring

/-- **A crossing coefficient is the bond phase of its mode times the coefficient in the trivial
field if a bond of type `n + 1` joins the pair, and the coefficient in the trivial field
otherwise**: such a bond moves the photon site (`chamberNeighbor_last_fst_ne`), and every other
bond has the phase `1` (`chamberDirac_eq_of_chamberNeighbor_last_ne`). -/
theorem slabCross_apply_eq_ite_mul (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (v : X) {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2) :
    slabCross h m p γ w ρ M u v q =
      (if chamberNeighbor p (crossSite h m q).1 (Fin.last (n + 1)) = (crossPartner h m q).1 then
        crossPhase h m p u v q else 1) * slabCross h m p γ w ρ M (fun _ ↦ 1) v q := by
  have hk : chamberKey h m (crossPartner h m q).1 ≠ chamberKey h m (crossSite h m q).1 := by
    rcases chamberKey_crossSite q with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hab : siteAdd (crossSite h m q) v ≠ siteAdd (crossPartner h m q) v := fun hc ↦ hk (by
    have := congrArg (fun z ↦ chamberKey h m z.1) hc
    simp only [siteAdd, chamberKey_translate] at this
    omega)
  have hpair : chamberDirac p γ w ρ M u (siteAdd (crossSite h m q) v)
      (siteAdd (crossPartner h m q) v) =
      (if chamberNeighbor p (crossSite h m q).1 (Fin.last (n + 1)) = (crossPartner h m q).1 then
        crossPhase h m p u v q else 1) * chamberDirac p γ w ρ M (fun _ ↦ 1)
          (siteAdd (crossSite h m q) v) (siteAdd (crossPartner h m q) v) := by
    by_cases hl : chamberNeighbor p (crossSite h m q).1 (Fin.last (n + 1)) = (crossPartner h m q).1
    · have hne : (siteAdd (crossSite h m q) v).1.1 ≠ (siteAdd (crossPartner h m q) v).1.1 := by
        have := chamberNeighbor_last_fst_ne p hm hh (crossSite h m q).1 (by rw [hl]; exact hk)
        rw [hl] at this
        exact fun hc ↦ this (add_right_cancel hc).symm
      rw [ite_eq_left hl, chamberDirac_eq_bondPhase_mul p γ w ρ M u hne, crossPhase_eq]
    · rw [ite_eq_right hl, one_mul]
      refine chamberDirac_eq_of_chamberNeighbor_last_ne p γ w ρ M u hab fun hc ↦ hl ?_
      rw [show (siteAdd (crossSite h m q) v).1 = ((crossSite h m q).1.1 + v,
          (crossSite h m q).1.2) from rfl, chamberNeighbor_add_fst,
        show (siteAdd (crossPartner h m q) v).1 = ((crossPartner h m q).1.1 + v,
          (crossPartner h m q).1.2) from rfl, Prod.mk.injEq] at hc
      exact Prod.ext (add_right_cancel hc.1) hc.2
  rw [slabCross_apply_eq, slabCross_apply_eq, hpair]
  ring

/-- **The crossing coefficients of a level depend on the link field only on the translates of the
links cut by the level**: only the bonds of type `n + 1` joining a pair enter
(`slabCross_apply_eq_ite_mul`), and they lie over cut links (`bondLink_mem_cutCells`). -/
theorem slabCross_congr_cut (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle} (v : X)
    {o' : ℤ} (hu : ∀ b ∈ cutCells (fun i ↦ p (Pi.single i 1)) hfin o' 1,
      u (cellTranslate v b) = u' (cellTranslate v b)) :
    slabCross h m p γ w ρ M u v (o' := o') = slabCross (Sp := Sp) h m p γ w ρ M u' v := by
  funext q
  rw [slabCross_apply_eq_ite_mul p γ w ρ M hm hh u, slabCross_apply_eq_ite_mul p γ w ρ M hm hh u']
  split_ifs with hj
  · have hmem := bondLink_mem_cutCells p hm hh hfin (o' := o') (crossSite h m q).1
      (by rw [hj]; exact chamberKey_crossSite q)
    rw [crossPhase_eq, crossPhase_eq, bondPhase_last_eq_zpow, bondPhase_last_eq_zpow]
    dsimp only [siteAdd]
    rw [bondLink_add, hu _ hmem]
  · rfl

/-- **The crossing weight of a Fock state in the potentials `A` is the crossing weight in the
background times the charge character of the state** ([LP1] the charge factor of the crossing
fields): for the link field `u = τ' e^{2πi A / r}`,
`∏_{q ∈ I} c(u)_q = (∏_{q ∈ I} c(τ')_q) exp (2πi ⟨𝔮(I), A⟩ / r)`, `𝔮(I)` the charge of `I` on the
links cut by the level (`fockCharge`), read at the translation `v` of the level: the diagonal
entry `I` of the crossing weights `fockWeight`. A mode whose pair is joined by a bond of type
`n + 1` lies across a cut link (`bondLink_mem_cutCells`) and carries its phase; every other
coefficient does not depend on the link field (`slabCross_apply_eq_ite_mul`). At a level with no
such pairs (a site plane, a diagonal level) every charge is `0`. -/
theorem prod_slabCross_mul_exp
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] (hm : m ⬝ᵥ m ∣ 2)
    (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) {o' : ℤ} (τ' : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (r : ℝ) (A : CubicalCell X (Fin (n + 1)) 1 → ℝ) (v : X)
    (I : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    ∏ q ∈ I, slabCross h m p γ w ρ M (τ' * fun b ↦ Circle.exp (2 * Real.pi / r * A b)) v q =
      (∏ q ∈ I, slabCross h m p γ w ρ M τ' v q) *
        (Circle.exp (2 * Real.pi / r *
          ∑ b, (fockCharge h m p hfin I b : ℝ) * A (cellTranslate v b.1)) : ℂ) := by
  have hmode (q : chainMode h m Sp o' ×ₗ Fin 2) :
      slabCross h m p γ w ρ M (τ' * fun b ↦ Circle.exp (2 * Real.pi / r * A b)) v q =
        slabCross h m p γ w ρ M τ' v q * (Circle.exp (2 * Real.pi / r *
          ∑ b, (crossCharge h m p hfin q b : ℝ) * A (cellTranslate v b.1)) : ℂ) := by
    rw [slabCross_apply_eq_ite_mul p γ w ρ M hm hh _ v q,
      slabCross_apply_eq_ite_mul p γ w ρ M hm hh τ' v q]
    split_ifs with hj
    · have hmem := bondLink_mem_cutCells p hm hh hfin (o' := o') (crossSite h m q).1
        (by rw [hj]; exact chamberKey_crossSite q)
      have hsum : ∑ b, (crossCharge h m p hfin q b : ℝ) * A (cellTranslate v b.1) =
          ((((crossSite h m q).1.2.left ((crossSite h m q).1.2.right 0) : ℤˣ) : ℤ) : ℝ) *
            A (cellTranslate v (bondLink p (crossSite h m q).1)) := by
        rw [Fintype.sum_eq_single ⟨_, hmem⟩ fun b hb ↦ ?_]
        · simp [crossCharge, hj]
        · have : bondLink p (crossSite h m q).1 ≠ b.1 := fun hc ↦ hb (Subtype.ext hc.symm)
          simp [crossCharge, this]
      have hE : crossPhase h m p (fun b ↦ Circle.exp (2 * Real.pi / r * A b)) v q =
          (Circle.exp (2 * Real.pi / r *
            ∑ b, (crossCharge h m p hfin q b : ℝ) * A (cellTranslate v b.1)) : ℂ) := by
        rw [crossPhase_eq, bondPhase_last_eq_zpow]
        dsimp only [siteAdd]
        rw [bondLink_add, ← Circle.exp_intCast_mul, hsum]
        congr 2
        ring
      have hτE : crossPhase h m p (τ' * fun b ↦ Circle.exp (2 * Real.pi / r * A b)) v q =
          crossPhase h m p τ' v q *
            crossPhase h m p (fun b ↦ Circle.exp (2 * Real.pi / r * A b)) v q := by
        rw [crossPhase_eq, crossPhase_eq, crossPhase_eq, bondPhase_mul, Circle.coe_mul]
      rw [hτE, hE]
      ring
    · have h0 : ∀ b, crossCharge h m p hfin q b = 0 := fun b ↦ by simp [crossCharge, hj]
      simp [h0]
  have hexp (f : chainMode h m Sp o' ×ₗ Fin 2 → ℝ) :
      ∏ q ∈ I, (Circle.exp (f q) : ℂ) = (Circle.exp (∑ q ∈ I, f q) : ℂ) := by
    rw [Circle.exp_sum]
    exact (map_prod Circle.coeHom (fun q ↦ Circle.exp (f q)) I).symm
  rw [Finset.prod_congr rfl fun q _ ↦ hmode q, Finset.prod_mul_distrib, hexp]
  congr 3
  simp only [fockCharge, Finset.sum_apply, Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end Charge

end AffineSignedPerm
