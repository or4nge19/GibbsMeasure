/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnRowSum
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowEntryBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowEntryCoeff

/-!
# The rows of the block-sum averages in one frame: row sums, entries and the frame together

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban,
CMP 109 (1987) (a READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (1985), 17, (42)), their
matrices taken in the coordinates `levelBasis b`; NO PRINTED COUNTERPART for the comparison in a
frame (CMP 99 (3.80)–(3.81) at the trivial decomposition `U = 1`, with the domination (3.81)
replaced by the `ℓ¹` row sum, and the entry bound (147) of CMP 98). This is an internal step of
the comparison of the print's line sums `Q_j(U)` with the covariant line sums of the lane's model
in the weighted `ℓ²` norm of CMP 99 (3.16): the row of a bond is compared in ONE frame `u` of the
row, the same frame in which the fine links near the corner of the row are close to `1`.

The coarse frame of the print's row is `levelGaugeN u i`, the restriction of `u` to the iterated
block CENTRES (`levelGauge`, `torusBlockCenter`), while the covariant model is rooted at the block
CORNER (`blockTransport`): the two rows differ by one unitary per row, which no plaquette bound
controls (at a pure gauge every plaquette is `1` and the unitary is `Ad(u(centre) u(corner)⁻¹)`).
Only the row norms, hence the averaging energies, are compared without that unitary.

* `Finset.sum_mul_sq_le_of_sum_abs_le`: rows with `∑_p |f_{cp}| ≤ r_c` satisfy
  `∑_c w_c (∑_p f_{cp} X_p)² ≤ ∑_p (∑_c w_c r_c |f_{cp}|) X_p²` (Cauchy–Schwarz in each row;
  the form in which the row sums of the comparison and the column sums of its entries enter);
* `LatticeGauge.abs_toMatrix_levelBasis_apply_le`: an entry of the matrix of a map of fields in
  the coordinates `levelBasis b` is at most `χ` times the norm of the image of an elementary field;
* `LatticeGauge.frameConjInv_single`: the frames act link by link;
* `Multiscale.exists_sum_abs_and_abs_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer`:
  at a row `c` of a layer, ONE gauge `u` in which the fine links near the corner of `c` are within
  `O(ε₀) ℓ(z₀)⁻¹` of `1`, such that the matrix `M` of `Q_j(U) - Ad(ū)⁻¹ ∘ Q_j(1) ∘ Ad(u)` has row
  sums `∑_p |M_{(c, a), p}| ≤ χ Θ L^{K-j(z₀)} L^{-i} e^Θ ∑_a ‖b_a‖` and entries
  `L^{d (K-i)} |M_{(c, a), (l, a')}| ≤ 2 χ (1 + 3 E L^{K-i} / ℓ(z₀)) ‖b_{a'}‖`.
* the coefficient form, at every `L ≥ 2`:
  `exists_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_coeff`,
  the entries `≤ 2 χ (1 + ρ E L^{K-i} / ℓ(z₀)) ‖b_{a'}‖` under
  `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` (the count `2 - L⁻¹` of CMP 98 (154)); the statement at
  `L ≥ 3` above is its instance `ρ = 3`.
-/

@[expose] public section

open Finset
open scoped Real

namespace Finset

/-- Said first: linear algebra (no printed counterpart).

**Cauchy–Schwarz in every row, summed with weights**: if the row `c` of `f` has
`∑_p |f c p| ≤ r c` and `w c ≥ 0` for `c ∈ s`, then
`∑_{c ∈ s} w c (∑_p f c p X p)² ≤ ∑_p (∑_{c ∈ s} w c r c |f c p|) (X p)²`. -/
theorem sum_mul_sq_le_of_sum_abs_le {m n : Type*} [Fintype n] (s : Finset m) (f : m → n → ℝ)
    {w r : m → ℝ} (hw : ∀ c ∈ s, 0 ≤ w c) (hr : ∀ c ∈ s, ∑ p, |f c p| ≤ r c) (X : n → ℝ) :
    ∑ c ∈ s, w c * (∑ p, f c p * X p) ^ 2 ≤
      ∑ p, (∑ c ∈ s, w c * r c * |f c p|) * X p ^ 2 := by
  have hrow : ∀ c ∈ s, (∑ p, f c p * X p) ^ 2 ≤ r c * ∑ p, |f c p| * X p ^ 2 := by
    intro c hc
    have h1 : (∑ p, f c p * X p) ^ 2 ≤ (∑ p, |f c p|) * ∑ p, |f c p| * X p ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun p _ ↦ abs_nonneg (f c p))
        (fun p _ ↦ mul_nonneg (abs_nonneg (f c p)) (sq_nonneg (X p)))
        (fun p _ ↦ le_of_eq (by rw [mul_pow, ← sq_abs (f c p)]; ring))
    exact h1.trans (mul_le_mul_of_nonneg_right (hr c hc)
      (sum_nonneg fun p _ ↦ mul_nonneg (abs_nonneg (f c p)) (sq_nonneg (X p))))
  calc ∑ c ∈ s, w c * (∑ p, f c p * X p) ^ 2
      ≤ ∑ c ∈ s, w c * (r c * ∑ p, |f c p| * X p ^ 2) :=
        sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (hrow c hc) (hw c hc)
    _ = ∑ p, (∑ c ∈ s, w c * r c * |f c p|) * X p ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun c _ ↦ ?_
        ring

end Finset

namespace LatticeGauge

section Coordinates

variable {ι A κ : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Fintype κ]
  [DecidableEq κ]

/-- Said first: linear algebra in the carrier's coordinates (no printed counterpart).

**An entry of a matrix in the adjoint coordinates**: if `∑_a b_a(z)² ≤ χ² ‖z‖²` for every `z`
and `χ ≥ 0`, the entry `((c', a), (l, a'))` of the matrix of `T` in the bases `levelBasis b` is
at most `χ ‖T (δ_l b_{a'}) (c')‖`. -/
theorem abs_toMatrix_levelBasis_apply_le {L N K i : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (T : (LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) →ₗ[ℝ]
      LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    {χ : ℝ} (hχ : 0 ≤ χ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : κ)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a' : κ) :
    |LinearMap.toMatrix (levelBasis b K) (levelBasis b i) T (c', a) (l, a')| ≤
      χ * ‖((T (Pi.single l (b a')) c' : selfAdjoint A) : A)‖ := by
  rw [LinearMap.toMatrix_apply, levelBasis_apply, levelBasis_repr_apply]
  change |b.repr (T (Pi.single l (b a')) c') a| ≤ _
  have hsq : (b.repr (T (Pi.single l (b a')) c') a) ^ 2 ≤
      (χ * ‖((T (Pi.single l (b a')) c' : selfAdjoint A) : A)‖) ^ 2 := by
    calc (b.repr (T (Pi.single l (b a')) c') a) ^ 2
        ≤ ∑ a'', b.repr (T (Pi.single l (b a')) c') a'' ^ 2 :=
          Finset.single_le_sum (f := fun a'' ↦ b.repr (T (Pi.single l (b a')) c') a'' ^ 2)
            (fun a'' _ ↦ sq_nonneg _) (Finset.mem_univ a)
      _ ≤ χ ^ 2 * ‖((T (Pi.single l (b a')) c' : selfAdjoint A) : A)‖ ^ 2 := hb _
      _ = (χ * ‖((T (Pi.single l (b a')) c' : selfAdjoint A) : A)‖) ^ 2 := by ring
  have h1 := sq_le_sq.1 hsq
  rwa [abs_of_nonneg (mul_nonneg hχ (norm_nonneg _))] at h1

/-- **The frames act link by link**: the inverse frame `Ad(u⁻¹)` of an elementary field is the
elementary field of its value, `Ad(u⁻¹)(δ_l y) = δ_l (Ad(u⁻¹)(δ_l y) (l))`. -/
theorem frameConjInv_single {M : ℕ} (u : (ι → ZMod M) → unitary A)
    (l : LatticeLink (ι → ZMod M) ι) (y : selfAdjoint A) :
    frameConjInv u (Pi.single l y) = Pi.single l (frameConjInv u (Pi.single l y) l) := by
  funext l'
  by_cases h : l' = l
  · subst h
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    ext1
    simp [coe_frameConjInv_apply, Pi.single_eq_of_ne h]

variable {L : ℕ} [NeZero L]

namespace Multiscale

/-- **Row sums, entries and one frame at a row of a layer, every `L ≥ 2`, with a coefficient
`ρ`**: as `exists_sum_abs_and_abs_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer`,
with `2 ≤ L` in the place of `3 ≤ L`, the entry bound
`L^{d (K-i)} |M_{(c, a), (l, a')}| ≤ 2 χ (1 + ρ E L^{K-i} / ℓ(z₀)) ‖b_{a'}‖` in the place of the
coefficient `3 E`, and the hypotheses `0 ≤ ρ` and `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the
place of `d E ≤ 1`: the entry bound (147) of CMP 98 at every `L ≥ 2`
(`exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff`). `χ` depends on `b`,
`r` on the colour algebra and `L`; both are bound before `N`, `K` and `ρ`. -/
theorem exists_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_coeff
    (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          s * layerScale L k Ω (towerCorner L N K i c.site) - 2 * (Fintype.card ι + 1) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤
          (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
            layerScale L k Ω (towerCorner L N K i c.site)) ∧
      ∀ a : κ,
        ∑ p, |LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
            (towerBlockSumAverageNormalized contourFamily U i -
              (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
                towerBlockSumAverageNormalized contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
                (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) (c, a) p| ≤
          χ * (blockSumCompareConst ι A L ε₀
              ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
            Real.exp (blockSumCompareConst ι A L ε₀
              ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                ε₀))) * ∑ a', ‖b a'‖ ∧
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a' : κ),
          (L : ℝ) ^ (Fintype.card ι * (K - i)) *
              |LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
                (towerBlockSumAverageNormalized contourFamily U i -
                  (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
                    towerBlockSumAverageNormalized contourFamily
                      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
                    (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) (c, a) (l, a')| ≤
            2 * χ * (1 + ρ * E * ((L : ℝ) ^ (K - i) /
              layerScale L k Ω (towerCorner L N K i c.site))) * ‖b a'‖ := by
  obtain ⟨χ, hχ, hb⟩ := exists_norm_sq_le_sum_repr_sq b
  obtain ⟨r₁, hr₁, H₁⟩ := exists_norm_towerBlockSumAverageNormalized_sub_frame_le_of_layer_column
    (ι := ι) (A := A) (by omega : 2 ≤ L)
  obtain ⟨r₂, hr₂, H₂⟩ :=
    exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff (ι := ι) (A := A) hL
  refine ⟨χ, hχ, min r₁ r₂, lt_min hr₁ hr₂,
    fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE ρ hρ0 hcoef i hi c hji hU ↦ ?_⟩
  have hεr₁ : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r₁ := hεr.trans_le (min_le_left _ _)
  have hεr₂ : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r₂ := hεr.trans_le (min_le_right _ _)
  obtain ⟨u, hlink, hu⟩ := H₁ N K hN hkK Ω U hε₀ hC hρ hεr₁ (σ := 0) (s := s) (by omega) hsN hi c
    hji hU
  have hs₂ : 2 * Fintype.card ι + 3 ≤ s := by omega
  obtain ⟨-, hsingle⟩ := H₂ N K hN hkK Ω U hε₀ hC hρ hεr₂ hs₂ hsN hE hρ0 hcoef hi c hji hU
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  obtain ⟨-, hsingle₁⟩ := H₂ N K hN hkK Ω
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε₀ := 0) le_rfl
    (by rw [mul_zero]; norm_num) (by rw [mul_zero]; exact stepCompareRadius_pos (ι := ι) (A := A) L)
    (by rw [mul_zero]; exact hr₂) hs₂ hsN (E := E) (by rw [mul_zero, zero_mul]; exact hE0) hρ0
    hcoef hi c hji (fun p _ ↦ by rw [zero_div]; exact norm_plaquetteHolonomy_one_sub_one_le _ p)
  refine ⟨u, hlink, fun a ↦ ⟨?_, fun l a' ↦ ?_⟩⟩
  · apply sum_abs_toMatrix_levelBasis_le b _ hχ.le (fun z ↦ (hb z).2) c _ a
    intro Y η hη hY
    refine Eq.trans_le ?_ (hu c (by simp [torusDist_self]) Y η hη fun l _ ↦ hY l)
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Pi.sub_apply, AddSubgroupClass.coe_sub]
    rw [coe_frameConjInv_apply, ← unitaryConj_apply]
  · set T := towerBlockSumAverageNormalized contourFamily U i -
      (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
        towerBlockSumAverageNormalized contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
        (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap with hT
    set y' := frameConjInv (fun x ↦ (u x)⁻¹) (Pi.single l (b a')) l with hy'
    have hG : frameConjInv (fun x ↦ (u x)⁻¹) (Pi.single l (b a')) = Pi.single l y' :=
      frameConjInv_single _ l (b a')
    have hy'n : ‖y'‖ = ‖b a'‖ := by
      rw [AddSubgroup.coe_norm, AddSubgroup.coe_norm, hy', coe_frameConjInv_apply,
        Pi.single_eq_same, ← unitaryConj_apply, norm_unitaryConj_apply]
    have hnorm : ‖((T (Pi.single l (b a')) c : selfAdjoint A) : A)‖ ≤
        ‖(towerBlockSumAverageNormalized contourFamily U i (Pi.single l (b a')) c : A)‖ +
          ‖(towerBlockSumAverageNormalized contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
              (Pi.single l y') c : A)‖ := by
      simp only [hT, LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Pi.sub_apply, AddSubgroupClass.coe_sub, hG]
      rw [coe_frameConjInv_apply, ← unitaryConj_apply]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_unitaryConj_apply]
    have hE1 := hsingle l (b a')
    have hE2 := hsingle₁ l y'
    rw [hy'n] at hE2
    have hent := abs_toMatrix_levelBasis_apply_le b T hχ.le (fun z ↦ (hb z).2) c a l a'
    have hP : (0 : ℝ) ≤ (L : ℝ) ^ (Fintype.card ι * (K - i)) := by positivity
    have f1 := mul_le_mul_of_nonneg_left hent hP
    have f2 := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hP hχ.le)
    have f3 := mul_le_mul_of_nonneg_left hE1 hχ.le
    have f4 := mul_le_mul_of_nonneg_left hE2 hχ.le
    linarith [f1, f2, f3, f4]

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)), their matrices in the
coordinates `levelBasis b`; NO PRINTED COUNTERPART for the comparison in a frame; the `ℓ¹` ROW
SUM (weaker than the domination of CMP 99 (3.81)) and the entry bound (147) of CMP 98 at ONE row
`c` of a layer; `L ≥ 3` (for (147)); the hypothesis is the fine plaquette bound on the ball of the
corner `z₀` of the row, in the place of CMP 99 (3.35); `χ` depends on `b`, `r` on the colour
algebra and `L`; the volume hypotheses stay. The frame `u` makes the fine links near `z₀` close to
`1` AND carries the comparison: the coarse frame `ū(c)` is `u` at the iterated block centre.

**Row sums, entries and one frame at a row of a layer**: for every basis `b` of the Lie algebra
there are `χ > 0` and `r > 0` such that on every tower with `L ≥ 3` and
`2 ((2 d + 3) L + 1) ≤ L N`, for every geometry `Ω` of depth `k ≤ K`, every field `U`, every
`ε₀ ≥ 0` with `432 κ² ε₀ ≤ 1/3`, `2 ε₀ < stepCompareRadius` and `8 (d + 1)² ε₀ < r`, every `s`
with `8 d + 6 ≤ s` and `2 (s + 1) ≤ N`, every `E` above the constant of (147) with `d E ≤ 1`, and
every row `c` of level `i ≤ K` whose fine corner `z₀` has `K - j(z₀) ≤ i` and whose ball of radius
`(d + 1) (3 s + 5 L + 2) ℓ(z₀)` has fine plaquettes within `ε₀ ℓ(z₀)⁻²` of `1`: there is ONE gauge
`u` in which the fine links within `s ℓ(z₀) - 2 (d + 1)` of `z₀` are within
`(2 d (s + 1) + 8 π (d + 1)²) ε₀ / ℓ(z₀)` of `1`, such that in every coordinate `a` the row
`(c, a)` of the matrix `M` of `Q_j(U) - Ad(ū)⁻¹ ∘ Q_j(1) ∘ Ad(u)` (`j = K - i`) has
`∑_p |M_{(c, a), p}| ≤ χ Θ L^{K-j(z₀)} L^{-i} e^Θ ∑_a ‖b_a‖`,
`Θ = blockSumCompareConst ε₀ ((2 d (s + 1) + 8 π (d + 1)²) ε₀)`, and
`L^{d (K-i)} |M_{(c, a), (l, a')}| ≤ 2 χ (1 + 3 E L^{K-i} / ℓ(z₀)) ‖b_{a'}‖` for every fine link
`l` and coordinate `a'`, uniformly in `N` and `K`. -/
theorem exists_sum_abs_and_abs_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer
    (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          s * layerScale L k Ω (towerCorner L N K i c.site) - 2 * (Fintype.card ι + 1) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤
          (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
            layerScale L k Ω (towerCorner L N K i c.site)) ∧
      ∀ a : κ,
        ∑ p, |LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
            (towerBlockSumAverageNormalized contourFamily U i -
              (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
                towerBlockSumAverageNormalized contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
                (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) (c, a) p| ≤
          χ * (blockSumCompareConst ι A L ε₀
              ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
            Real.exp (blockSumCompareConst ι A L ε₀
              ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                ε₀))) * ∑ a', ‖b a'‖ ∧
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a' : κ),
          (L : ℝ) ^ (Fintype.card ι * (K - i)) *
              |LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
                (towerBlockSumAverageNormalized contourFamily U i -
                  (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
                    towerBlockSumAverageNormalized contourFamily
                      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
                    (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) (c, a) (l, a')| ≤
            2 * χ * (1 + 3 * E * ((L : ℝ) ^ (K - i) /
              layerScale L k Ω (towerCorner L N K i c.site))) * ‖b a'‖ := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_coeff
      (ι := ι) (A := A) (by omega : 2 ≤ L) b
  exact ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE i hi c hji hU ↦
    H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE (by norm_num)
      (two_sub_inv_mul_three_add_one_add_le_of_three_le (by exact_mod_cast hL) hdE) hi c hji hU⟩

end Multiscale

end Coordinates

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.exists_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_coeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_coeff
