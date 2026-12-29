/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnCompare

/-!
# The row sums of the block-sum averages in the adjoint coordinates, at a column of a layer

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban,
CMP 109 (1987), with the contour family (a READING of `Q_j(U)` of CMP 99 (1985), 389, over
CMP 98 (1985), 17, (42)); their matrices are taken in the carrier's own coordinates
`levelBasis b` of a basis `b` of the Lie algebra (`LinearMap.toMatrix`, as in
`toMatrix_towerBlockSumAverage_one_mulVec`). The bound is the `ℓ¹` ROW SUM, weaker than the
domination `|F_{2,j}(A) A'| ≤ O(1) α₁ Q''_j |A'|` of CMP 99 (3.81) (extract B.md:333–341), at the
trivial decomposition `U = 1` (CMP 99 (3.80) at `U = 1`, the telescoping product without printed
counterpart); its constant carries the factor `χ ∑_a ‖b_a‖` of the basis (the conversion from the
supremum form to coordinates) and `Θ = blockSumCompareConst` of the colour algebra ("of `d` and
`L` only" is PART).

The comparison object is the flat average transported by the frame `u` of the column,
`Ad(ū)⁻¹ ∘ Q_j(1) ∘ Ad(u)`. At `U = 1` the matrix of `Q^B_i(1)` in these coordinates is
`L^{-d (K-i)}` times the carrier's line-sum matrix `levelLineSumMatrix` of the uniform geometry
(`toMatrix_towerBlockSumAverage_one_mulVec`), so the comparison object is the line kernel at the
trivial field transported by `u` (by `LinearMap.toMatrix_comp`; not restated here). No kernel of the
line sums with the transports of `U` (the main term `Q_{V₀}` of CMP 98 (125), extract D.md:125,
composed along the tower) is defined in this file: in the frame `u` its role is played by `Q_j(1)`
transported by `u`.

* `sum_abs_apply_single_le`: a real linear functional on `X → V` bounded by `θ η` on the fields
  bounded by `η` has `∑_x ∑_a |Φ (δ_x v_a)| ≤ θ ∑_a ‖v_a‖` for every family `v` (the test field
  `±v_a` at every point; linear algebra, no printed counterpart);
* `levelBasis_apply`: the vectors of `levelBasis b` are the elementary fields `δ_l b_a`;
* `sum_abs_toMatrix_levelBasis_le`: a linear map of fields whose row `c'` is bounded in the
  supremum form has the row sums of its matrix bounded by `χ θ ∑_a ‖b_a‖` in every coordinate;
* `Multiscale.exists_sum_abs_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_column`:
  THE ROW-SUM COMPARISON at every row of a column of a layer, in ONE frame `u` for the column.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

/-! ### Rows of a functional bounded in the supremum form -/

section RowSum

variable {X V κ : Type*} [Fintype X] [DecidableEq X] [Fintype κ] [SeminormedAddCommGroup V]
  [Module ℝ V]

/-- Said first: linear algebra (no printed counterpart).

**A functional bounded in the supremum form has bounded row sums**: if `Φ : (X → V) →ₗ[ℝ] ℝ`
satisfies `|Φ Y| ≤ θ η` for every `η ≥ 0` and every field `Y` with `‖Y x‖ ≤ η` at every `x`, then
`∑_x ∑_a |Φ (Pi.single x (v a))| ≤ θ ∑_a ‖v a‖` for every family `v : κ → V`. -/
theorem sum_abs_apply_single_le (v : κ → V) (Φ : (X → V) →ₗ[ℝ] ℝ) {θ : ℝ}
    (hΦ : ∀ (Y : X → V) (η : ℝ), 0 ≤ η → (∀ x, ‖Y x‖ ≤ η) → |Φ Y| ≤ θ * η) :
    ∑ x, ∑ a, |Φ (Pi.single x (v a))| ≤ θ * ∑ a, ‖v a‖ := by
  set w : X → κ → V := fun x a ↦ if 0 ≤ Φ (Pi.single x (v a)) then v a else -v a with hw
  have hwΦ : ∀ x a, Φ (Pi.single x (w x a)) = |Φ (Pi.single x (v a))| := by
    intro x a
    simp only [hw]
    split_ifs with h
    · exact (abs_of_nonneg h).symm
    · rw [Pi.single_neg, map_neg, abs_of_neg (not_le.1 h)]
  have hwn : ∀ x a, ‖w x a‖ = ‖v a‖ := by
    intro x a
    simp only [hw]
    split_ifs <;> simp
  set Y : X → V := ∑ x, ∑ a, Pi.single x (w x a) with hYdef
  have hYx : ∀ x', Y x' = ∑ a, w x' a := by
    intro x'
    simp only [hYdef, Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_comm]
    simp
  have hΦY : Φ Y = ∑ x, ∑ a, |Φ (Pi.single x (v a))| := by
    rw [hYdef, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hwΦ x a
  have hη : 0 ≤ ∑ a, ‖v a‖ := Finset.sum_nonneg fun a _ ↦ norm_nonneg _
  have hYn : ∀ x, ‖Y x‖ ≤ ∑ a, ‖v a‖ := by
    intro x
    rw [hYx]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ hwn x a))
  have h := hΦ Y _ hη hYn
  rw [hΦY] at h
  exact (le_abs_self _).trans h

end RowSum

/-! ### The rows of the matrices of the tower in the adjoint coordinates -/

section Coordinates

variable {ι A κ : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Fintype κ]
  [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- The vectors of the basis `levelBasis b` of the fields of a level are the elementary fields:
`levelBasis b i (l, a) = Pi.single l (b a)`. -/
theorem levelBasis_apply {L N : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))
    {i : ℕ} (l : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : κ) :
    levelBasis b i (l, a) = Pi.single l (b a) := by
  simp [levelBasis]

/-- Said first: linear algebra in the carrier's coordinates (no printed counterpart); the constant
`χ` is that of a norm equivalence of the basis `b` (`exists_norm_sq_le_sum_repr_sq`).

**Row sums from the supremum form, in the adjoint coordinates**: let `T` be a real linear map from
the fields of level `K` to the fields of level `i` whose row `c'` satisfies
`‖T Y (c')‖ ≤ θ η` whenever `‖Y l‖ ≤ η` at every link. If `∑_a b_a(z)² ≤ χ² ‖z‖²` for every
`z`, `χ ≥ 0`, then in every coordinate `a` the row `(c', a)` of the matrix of `T` in the bases
`levelBasis b` has `∑_p |T_{(c', a), p}| ≤ χ θ ∑_a ‖b_a‖`. -/
theorem sum_abs_toMatrix_levelBasis_le {L N K i : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (T : (LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) →ₗ[ℝ]
      LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    {χ θ : ℝ} (hχ : 0 ≤ χ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hT : ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (η : ℝ), 0 ≤ η →
      (∀ l, ‖Y l‖ ≤ η) → ‖((T Y c' : selfAdjoint A) : A)‖ ≤ θ * η) (a : κ) :
    ∑ p, |LinearMap.toMatrix (levelBasis b K) (levelBasis b i) T (c', a) p| ≤
      χ * θ * ∑ a', ‖b a'‖ := by
  have hrow : ∑ p, |LinearMap.toMatrix (levelBasis b K) (levelBasis b i) T (c', a) p| =
      ∑ l, ∑ a', |((b.coord a) ∘ₗ (LinearMap.proj c') ∘ₗ T) (Pi.single l (b a'))| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [LinearMap.toMatrix_apply, levelBasis_apply, levelBasis_repr_apply]
    rfl
  rw [hrow]
  refine sum_abs_apply_single_le (⇑b) _ fun Y η hη hY ↦ ?_
  have hsq : (b.repr (T Y c') a) ^ 2 ≤ (χ * ‖((T Y c' : selfAdjoint A) : A)‖) ^ 2 := by
    calc (b.repr (T Y c') a) ^ 2 ≤ ∑ a', b.repr (T Y c') a' ^ 2 :=
          Finset.single_le_sum (f := fun a' ↦ b.repr (T Y c') a' ^ 2)
            (fun a' _ ↦ sq_nonneg _) (Finset.mem_univ a)
      _ ≤ χ ^ 2 * ‖((T Y c' : selfAdjoint A) : A)‖ ^ 2 := hb _
      _ = (χ * ‖((T Y c' : selfAdjoint A) : A)‖) ^ 2 := by ring
  have h1 := sq_le_sq.1 hsq
  rw [abs_of_nonneg (mul_nonneg hχ (norm_nonneg _))] at h1
  calc |((b.coord a) ∘ₗ (LinearMap.proj c') ∘ₗ T) Y| = |b.repr (T Y c') a| := rfl
    _ ≤ χ * ‖((T Y c' : selfAdjoint A) : A)‖ := h1
    _ ≤ χ * (θ * η) := mul_le_mul_of_nonneg_left (hT Y η hη hY) hχ
    _ = χ * θ * η := by ring

/-! ### The row-sum comparison at a column of a layer -/

variable {L : ℕ} [NeZero L]

namespace Multiscale

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)), their matrices in the
coordinates `levelBasis b`; NO PRINTED COUNTERPART for the comparison in a frame; the `ℓ¹` ROW SUM
(weaker than the domination of CMP 99 (3.81)) of the comparison with the flat average at the trivial
decomposition `U = 1` (CMP 99 (3.80) at `U = 1`, the telescoping product without printed
counterpart); ONE scale `L^{K-j(z₀)}` for the whole column; the hypothesis is the fine plaquette
bound on the ball of the corner `z₀` of ONE row `c`, in the place of CMP 99 (3.35) (by hand, not
compiled: (3.35) implies it for `M` large, with `ε₀ = O(1) L² M α₀` at sites whose ball reaches the
layer below); `χ` depends on the basis `b` only and `Θ` on the colour algebra ("of `d` and `L` only"
is PART). AS STATED: `χ` is bound after `b` and before `r`; `r` after `L` and before `N`, `K`, the
geometry, the field, `ε₀`, `σ`, `s` and the rows; the gauge `u` after `c` and BEFORE the rows `c'`
of the column and the coordinates `a`. The flat comparison object `Ad(ū)⁻¹ ∘ Q_j(1) ∘ Ad(u)` is the
line kernel at the trivial field (`toMatrix_towerBlockSumAverage_one_mulVec`) transported by `u`; no
kernel of the line sums with the transports of `U` (CMP 98 (125) composed along the tower) is
defined in this file.

**The row-sum comparison with the transported line kernel, at a column of a layer**: for every
basis `b` of the Lie algebra there is `χ > 0`, and there is `r > 0`, such that under the hypotheses
of `exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_layer_column` there is ONE gauge `u`
such that for every row `c'` of level `i` whose corner is within `σ L^{K-i}` of `z₀` and every
coordinate `a`, the row `(c', a)` of the matrix of
`Q_j(U) - Ad(ū)⁻¹ ∘ Q_j(1) ∘ Ad(u)` (`j = K - i`) has
`∑_p |·| ≤ χ Θ L^{K-j(z₀)} L^{-i} e^Θ ∑_a ‖b_a‖`,
`Θ = blockSumCompareConst ε₀ ((2 d (s + 1) + 8 π (d + 1)²) ε₀)`, uniformly in `N` and `K`. -/
theorem exists_sum_abs_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_column
    (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {σ s : ℕ}, σ + 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤
        σ * (L : ℝ) ^ (K - i) → ∀ a : κ,
      ∑ p, |LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverageNormalized contourFamily U i -
            (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
              towerBlockSumAverageNormalized contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
              (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) (c', a) p| ≤
        χ * (blockSumCompareConst ι A L ε₀
            ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
          ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
          Real.exp (blockSumCompareConst ι A L ε₀
            ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) *
          ∑ a', ‖b a'‖ := by
  obtain ⟨χ, hχ, hb⟩ := exists_norm_sq_le_sum_repr_sq b
  obtain ⟨r, hr, H⟩ := exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_layer_column
    (ι := ι) (A := A) hL
  refine ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr σ s hs8 hs i hi c hji hU ↦ ?_⟩
  obtain ⟨u, -, hu⟩ := H N K hN hkK Ω U hε₀ hC hρ hεr hs8 hs hi c hji hU
  refine ⟨u, fun c' hc' a ↦ ?_⟩
  apply sum_abs_toMatrix_levelBasis_le b _ hχ.le (fun z ↦ (hb z).2) c' _ a
  intro Y η hη hY
  refine Eq.trans_le ?_ (hu c' hc' Y η hη fun l _ ↦ hY l)
  congr 1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Pi.sub_apply, AddSubgroupClass.coe_sub]
  rw [coe_frameConjInv_apply, ← unitaryConj_apply]

end Multiscale

end Coordinates

end LatticeGauge
