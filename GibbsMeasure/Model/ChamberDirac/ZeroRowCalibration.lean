/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ZeroRowPrinted

/-!
# From FBM1's `N_γ` to the carrier's fine row norm (calibration of `a'`, first step)

FBM1 runs the Hölder chain (QED3.tex 31a47c5 Props 3.2–4.3) in the localized row norm `N_γ`
(l.7139–7143: weights `e^{γ d(z, z')}` of the blocks, `ℓ^∞(ℓ²)` block norms) at the printed
`a' = max(C_5, C_00) ∑_n e^{-γ|n|_∞}` (l.7150–7154, `IsZeroRowConstant.of_printed`). The carrier's
chain runs in the fine exponentially weighted row norm (`Matrix.weightedRowNorm` with
`Matrix.expWeight` of the fine distance) at its own constant. This file owns the first step of
identifying the two constants: the fine norm is bounded by `N_γ`, and FBM1's zero-row constant
gives the carrier's zero-field inputs at `C = 2 e^{3ϑ} a'`, `3ϑ ≤ γ`.

## Main results

* `Matrix.weightedRowNorm_expWeight_le_exp_mul_blockMajorant`: if
  `α d(a, b) ≤ γ d_Y(p a, q b) + c` for all entries, the fine row norm weighted by `e^{α d}` is at
  most `e^c` times the row norm of the block majorants weighted by `e^{γ d_Y}` (the converse of
  `Matrix.blockMajorant_le_of_weightedRowNorm_expWeight_le`).
* `Matrix.weightedRowNorm_expWeight_le_exp_mul_blockNorm_piEuclidean`: the same with FBM1's
  `ℓ^∞(ℓ²)` block norms, at the cost `√|s'|`
  (`Matrix.weightedRowNorm_blockMajorant_le_blockNorm_piEuclidean`).
* `EuclideanSpace.torusSupDist_add_one_le_mul_torusSupDist_torusCoarse`: the converse of
  `EuclideanSpace.mul_torusSupDist_torusCoarse_le`, `d_∞(x, x') + 1 ≤ a (d_∞(z, z') + 1)` for the
  blocks `z, z'` of side `a` translated by `u`; hence
  `(ϑ/a) d_1(x, x') ≤ 3ϑ d_∞(z, z') + 3ϑ` on `(ℤ/aR)³`.
* `Matrix.weightedRowNorm_expWeight_torusDist_le_two_mul_exp_mul_blockNorm`,
  `Matrix.weightedRowNorm_expWeight_torusDist_le_of_blockNorm_inv_smul_le`: the carrier's fine
  row norm at rate `ϑ/a` is at most `2 e^{3ϑ} N_γ` for `3ϑ ≤ γ`, and `2 e^{3ϑ} a' a` when
  `N_γ(a⁻¹ A) ≤ a'`.
* `AffineSignedPerm.IsZeroRowConstant.weightedRowNorm_blockedChamberDirac_inv_le`: at every
  depth `k ≥ 1`, a zero-row constant `(γd, a')` bounds the carrier's zero-field inverse and its
  Hölder quotients by `2 e^{3ϑ} a' L^k` in the carrier's norm and operator form.
* `AffineSignedPerm.weightedRowNorm_blockedChamberDirac_sub_le_of_rate`,
  `AffineSignedPerm.weightedRowNorm_blockedChamberDirac_inv_le_of_zeroRowBound`,
  `AffineSignedPerm.smallRowBounds_blockedChamberDirac_of_zeroRowBounds`,
  `AffineSignedPerm.weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_zeroRowBounds`:
  the carrier's Proposition 3.2 reduction with the zero-field bounds as input at an explicit
  constant `C` and the explicit perturbation constant `C_V(ϑ)` (no existential constants); the
  last at every pair-phase size `θ`.
* `AffineSignedPerm.blockMean_congr_of_iff`, `EuclideanSpace.torusCoarse_eq_iff`: block means
  depend only on the partition, and the blocks of `torusCoarse` are the cornered blocks
  `⌊x_ν / a⌋`.
* `AffineSignedPerm.parametrix_blockedChamberDirac_of_zeroRowBound` (S3(a)): the parametrix of
  `exists_parametrix_blockedChamberDirac` at an explicit rate `ϑ` and constant `C`, with the
  zero-field bound of the auxiliary chart torus as input and the explicit `C_V(ϑ)`, `C_C(ϑ)`.
* `AffineSignedPerm.holderParametrix_blockedChamberDirac_of_zeroRowBounds` (S3(b)): the Hölder
  parametrix of `exists_holderParametrix_blockedChamberDirac` at an explicit rate `ϑ`, at
  `e^{3ϑ} C` and the explicit `C_C(ϑ)`, with the zero-field inverse and Hölder bounds of the
  auxiliary chart torus as input.
* (S3(c)) the walk, weakened-family and blocked-field Hölder bounds in the same input form:
  `weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk_of_zeroRowBounds`,
  `weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le_of_zeroRowBounds`,
  `sum_norm_holderQuotient_mul_blockedField_le_of_zeroRowBounds` (namespace `AffineSignedPerm`).
* `AffineSignedPerm.IsZeroRowConstant.weightedRowNorm_cornered_blockedChamberDirac_inv_le`,
  `AffineSignedPerm.IsZeroRowConstant.weightedRowNorm_chart_blockedChamberDirac_inv_le` (S3(d)):
  a zero-row constant at the cornered translate gives the chart inputs at `ℓ₁ = L^k`,
  `C = 2 e^{3ϑ} a'` on the auxiliary torus `chartSide (L L^k) J = L^k L (2 (2 J + 1))`.
* `IsZeroRowConstant.weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk`
  (namespace `AffineSignedPerm`): S3(c) and S3(d) composed at the source data (FBM1
  Proposition 3.3, the Hölder bound, at `16 (2 + 2 θ + 3 π) e^{3ϑ} · 2 e^{3ϑ} a' ℓ₁` in the
  carrier's norm; no chart input left).
* `AffineSignedPerm.exists_mul_eq_one_and_referenceDomain`: the source instance satisfies the
  mesh and reference-domain hypotheses of
  `AbelianGauge.exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped NNReal

namespace EuclideanSpace

/-- **One coordinate of the converse of `mul_torusSupDist_torusCoarse_le`**: on `ℤ/aR`, the
periodic distance of `y, y'` plus one is at most `a` times the periodic distance of their blocks
`⌊y/a⌋, ⌊y'/a⌋` in `ℤ/R` plus one (the representative `a k + r - r'`, `k` the shortest block
displacement, `0 ≤ r, r' < a`). -/
theorem natAbs_valMinAbs_sub_add_one_le_mul {a R : ℕ} [NeZero a] [NeZero R]
    (y y' : ZMod (a * R)) :
    (y - y').valMinAbs.natAbs + 1 ≤
      a * ((((y.val / a : ℕ) : ZMod R) - ((y'.val / a : ℕ) : ZMod R)).valMinAbs.natAbs + 1) := by
  set k := (((y.val / a : ℕ) : ZMod R) - ((y'.val / a : ℕ) : ZMod R)).valMinAbs with hk
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hkc : ((k : ℤ) : ZMod R) = ((y.val / a : ℕ) : ZMod R) - ((y'.val / a : ℕ) : ZMod R) :=
    ZMod.coe_valMinAbs _
  have hdvd : (R : ℤ) ∣ ((y.val / a : ℕ) : ℤ) - ((y'.val / a : ℕ) : ℤ) - k := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ R).1 ?_
    simp only [Int.cast_sub, Int.cast_natCast]
    rw [hkc, sub_self]
  obtain ⟨j, hj⟩ := hdvd
  set e : ℤ := a * k + ((y.val % a : ℕ) : ℤ) - ((y'.val % a : ℕ) : ℤ) with he
  have hrep : (e : ZMod (a * R)) = y - y' := by
    have h1 : (y.val : ℤ) = a * ((y.val / a : ℕ) : ℤ) + ((y.val % a : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod y.val a).symm
    have h2 : (y'.val : ℤ) = a * ((y'.val / a : ℕ) : ℤ) + ((y'.val % a : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod y'.val a).symm
    have h3 : (y.val : ℤ) - y'.val = e + ((a * R : ℕ) : ℤ) * j := by
      rw [h1, h2, he, Nat.cast_mul]
      linear_combination (a : ℤ) * hj
    have h4 : (((y.val : ℤ) - y'.val : ℤ) : ZMod (a * R)) = y - y' := by
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
    rw [← h4, h3]
    push_cast
    rw [show ((a : ZMod (a * R)) * R) = ((a * R : ℕ) : ZMod (a * R)) by push_cast; ring,
      ZMod.natCast_self, zero_mul, add_zero]
  have hle := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hrep
  have hr : y.val % a < a := Nat.mod_lt _ ha
  have hr' : y'.val % a < a := Nat.mod_lt _ ha
  have hnat : e.natAbs ≤ a * k.natAbs + (a - 1) := by
    rw [he]
    have h5 := Int.natAbs_add_le (a * k) (((y.val % a : ℕ) : ℤ) - ((y'.val % a : ℕ) : ℤ))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h5
    rw [add_sub_assoc]
    refine h5.trans (Nat.add_le_add_left ?_ _)
    omega
  have := Nat.mul_le_mul_left a (Nat.le_refl (k.natAbs + 1))
  rw [mul_add, mul_one]
  omega

/-- **The fine sup distance from the block sup distance** (the converse of
`mul_torusSupDist_torusCoarse_le`, for the blocks translated by `u`): on `(ℤ/aR)^ι`,
`d_∞(x, x') + 1 ≤ a (d_∞(⌊(x + u)/a⌋, ⌊(x' + u)/a⌋) + 1)`. -/
theorem torusSupDist_add_one_le_mul_torusSupDist_torusCoarse {ι : Type*} [Fintype ι]
    {a R : ℕ} [NeZero a] [NeZero R] (x x' u : ι → ZMod (a * R)) :
    ZMod.torusSupDist x x' + 1 ≤
      a * (ZMod.torusSupDist (torusCoarse a R (x + u)) (torusCoarse a R (x' + u)) + 1) := by
  rw [← ZMod.torusSupDist_add_right x x' u]
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have key : ZMod.torusSupDist (x + u) (x' + u) ≤
      a * ZMod.torusSupDist (torusCoarse a R (x + u)) (torusCoarse a R (x' + u)) + (a - 1) := by
    refine ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_
    have h1 := natAbs_valMinAbs_sub_add_one_le_mul ((x + u) μ) ((x' + u) μ)
    have h2 := ZMod.natAbs_valMinAbs_le_torusSupDist (torusCoarse a R (x + u))
      (torusCoarse a R (x' + u)) μ
    have h3 := Nat.mul_le_mul_left a h2
    change _ ≤ a * ((torusCoarse a R (x + u) μ - torusCoarse a R (x' + u) μ).valMinAbs.natAbs
      + 1) at h1
    rw [mul_add, mul_one] at h1
    omega
  rw [mul_add, mul_one]
  omega

/-- **The fine `ℓ¹` weight from the block sup distance**: on `(ℤ/aR)^ι`, for `ϑ ≥ 0`,
`(ϑ/a) d_1(x, x') ≤ |ι| ϑ d_∞(z, z') + |ι| ϑ` with `z, z'` the blocks of side `a` of `x, x'`
translated by `u` (`torusSupDist_add_one_le_mul_torusSupDist_torusCoarse`,
`AbelianGauge.OddCover.torusDist_le_card_mul_torusSupDist`). -/
theorem div_mul_torusDist_le_torusSupDist_torusCoarse {ι : Type*} [Fintype ι]
    {a R : ℕ} [NeZero a] [NeZero R] (x x' u : ι → ZMod (a * R)) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    ϑ / a * LatticeGauge.torusDist x x' ≤
      Fintype.card ι * ϑ *
        ZMod.torusSupDist (torusCoarse a R (x + u)) (torusCoarse a R (x' + u)) +
      Fintype.card ι * ϑ := by
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 := (Nat.cast_le (α := ℝ)).2 (torusSupDist_add_one_le_mul_torusSupDist_torusCoarse x x' u)
  push_cast at h1
  have h2 := AbelianGauge.OddCover.torusDist_le_card_mul_torusSupDist x x'
  set D : ℝ := (ZMod.torusSupDist (torusCoarse a R (x + u)) (torusCoarse a R (x' + u)) : ℝ)
  have hι : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h3 : LatticeGauge.torusDist x x' ≤ Fintype.card ι * (a * (D + 1)) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith only [h1]) hι)
  calc ϑ / a * LatticeGauge.torusDist x x' ≤ ϑ / a * (Fintype.card ι * (a * (D + 1))) :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg hϑ ha.le)
    _ = Fintype.card ι * ϑ * D + Fintype.card ι * ϑ := by field_simp

/-- **The blocks of `torusCoarse` are the cornered `ℕ`-valued blocks**: on `(ℤ/aR)^ι` two sites
have the same block `torusCoarse a R` iff their coordinates have the same quotients `⌊x_ν / a⌋`
(`⌊x_ν / a⌋ < R`). With `AffineSignedPerm.blockMean_congr_of_iff` this identifies the block means
of the auxiliary torus of `chartBlockedChamberDirac` with those of `torusCoarse`. -/
theorem torusCoarse_eq_iff {ι : Type*} {a R : ℕ} [NeZero a] [NeZero R] (x x' : ι → ZMod (a * R)) :
    torusCoarse a R x = torusCoarse a R x' ↔ (fun ν ↦ (x ν).val / a) = fun ν ↦ (x' ν).val / a := by
  simp only [funext_iff, torusCoarse]
  refine forall_congr' fun ν ↦ ?_
  have h1 : (x ν).val / a < R := Nat.div_lt_of_lt_mul (ZMod.val_lt (x ν))
  have h2 : (x' ν).val / a < R := Nat.div_lt_of_lt_mul (ZMod.val_lt (x' ν))
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

end EuclideanSpace

namespace Matrix

variable {m n Y R : Type*} [Fintype m] [Fintype n] [Fintype Y] [DecidableEq Y]
  [SeminormedAddCommGroup R]

/-- **The fine exponentially weighted row norm from the block row norm**: if the entry distance
is controlled by the block distance, `α d(a, b) ≤ γ d_Y(p a, q b) + c`, then
`sup_a ∑_b e^{α d(a, b)} ‖A a b‖ ≤ e^c sup_y ∑_{y'} e^{γ d_Y(y, y')} |A|(y, y')`
(`Matrix.blockMajorant`): sort the columns of a row by their block and bound each block's row sum
by the block majorant. -/
theorem weightedRowNorm_expWeight_le_exp_mul_blockMajorant {p : m → Y} {q : n → Y}
    (A : Matrix m n R) {α γ c : ℝ} {d : m → n → ℝ} {dY : Y → Y → ℝ}
    (hd : ∀ a b, α * d a b ≤ γ * dY (p a) (q b) + c) :
    (weightedRowNorm (expWeight α d) A : ℝ) ≤
      Real.exp c * weightedRowNorm (expWeight γ dY) (of (blockMajorant p q A)) := by
  have hK : 0 ≤ Real.exp c * (weightedRowNorm (expWeight γ dY) (of (blockMajorant p q A)) : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _)
  rw [← Real.coe_toNNReal _ hK, NNReal.coe_le_coe, weightedRowNorm_le_iff]
  intro a
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK]
  push_cast [coe_expWeight]
  have hrow : ∑ y', Real.exp (γ * dY (p a) y') * blockMajorant p q A (p a) y' ≤
      (weightedRowNorm (expWeight γ dY) (of (blockMajorant p q A)) : ℝ) := by
    have h := NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := expWeight γ dY)
      (A := of (blockMajorant p q A)) (p a))
    push_cast [coe_expWeight] at h
    refine le_of_eq_of_le (sum_congr rfl fun y' _ ↦ ?_) h
    rw [of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
  calc ∑ b, Real.exp (α * d a b) * ‖A a b‖
      = ∑ y', ∑ b ∈ univ.filter (fun b ↦ q b = y'), Real.exp (α * d a b) * ‖A a b‖ :=
        (sum_fiberwise univ q _).symm
    _ ≤ ∑ y', Real.exp c * (Real.exp (γ * dY (p a) y') * blockMajorant p q A (p a) y') := by
        refine sum_le_sum fun y' _ ↦ ?_
        calc ∑ b ∈ univ.filter (fun b ↦ q b = y'), Real.exp (α * d a b) * ‖A a b‖
            ≤ ∑ b ∈ univ.filter (fun b ↦ q b = y'),
                Real.exp c * Real.exp (γ * dY (p a) y') * ‖A a b‖ := by
              refine sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have h := hd a b
              rw [(mem_filter.1 hb).2] at h
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith only [h])
          _ = Real.exp c * Real.exp (γ * dY (p a) y') *
                ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ := by rw [mul_sum]
          _ ≤ Real.exp c * (Real.exp (γ * dY (p a) y') * blockMajorant p q A (p a) y') := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (sum_norm_le_blockMajorant p q A rfl y') (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp c * ∑ y', Real.exp (γ * dY (p a) y') * blockMajorant p q A (p a) y' := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le

/-- **The fine exponentially weighted row norm from FBM1's `N_γ`** (QED3.tex 31a47c5 l.7139–7143,
`N_γ` with the `ℓ^∞(ℓ²)` block norms of l.7783): under
`α d(a, b) ≤ γ d_Y(p a, q b) + c`, the fine row norm weighted by `e^{α d}` is at most
`e^c √|s'| N_γ(A)`. -/
theorem weightedRowNorm_expWeight_le_exp_mul_blockNorm_piEuclidean {𝕜 s s' : Type*} [RCLike 𝕜]
    [Fintype s] [Fintype s'] [DecidableEq n] [DecidableEq s'] {p : m × s → Y} {q : n × s' → Y}
    (A : Matrix (m × s) (n × s') 𝕜) {α γ c : ℝ} {d : m × s → n × s' → ℝ} {dY : Y → Y → ℝ}
    (hd : ∀ a b, α * d a b ≤ γ * dY (p a) (q b) + c) :
    (weightedRowNorm (expWeight α d) A : ℝ) ≤ Real.exp c * (√(Fintype.card s') *
      (letI := piEuclideanOpNormedAddCommGroup (𝕜 := 𝕜) (m := m) (n := n) (s := s) (s' := s');
        (weightedRowNorm (expWeight γ dY) (of (blockNorm p q A)) : ℝ))) :=
  (weightedRowNorm_expWeight_le_exp_mul_blockMajorant A hd).trans
    (mul_le_mul_of_nonneg_left (weightedRowNorm_blockMajorant_le_blockNorm_piEuclidean _ p q A)
      (Real.exp_pos _).le)

/-- **The carrier's fine row norm from FBM1's `N_γ` on translated blocks of side `a`**
(QED3.tex 31a47c5 l.7139–7143, l.7783; four spin components): for `ϑ ≥ 0` and `3 ϑ ≤ γ`, the
row norm weighted by `e^{(ϑ/a) d_1}` (`d_1` the `ℓ¹` distance of the sites `π x`, `π' x'` of
`(ℤ/aR)³`) is at most `2 e^{3ϑ} N_γ(A)`, `N_γ` over the blocks `torusCoarse a R (· + u)` with
the `ℓ^∞(ℓ²)` block norms (`EuclideanSpace.div_mul_torusDist_le_torusSupDist_torusCoarse`,
`weightedRowNorm_expWeight_le_exp_mul_blockNorm_piEuclidean`, `√4 = 2`). -/
theorem weightedRowNorm_expWeight_torusDist_le_two_mul_exp_mul_blockNorm {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq W] {a R' : ℕ} [NeZero a] [NeZero R']
    (π : V → Fin 3 → ZMod (a * R')) (π' : W → Fin 3 → ZMod (a * R'))
    (u : Fin 3 → ZMod (a * R')) {ϑ γ : ℝ} (hϑ : 0 ≤ ϑ) (hγ : 3 * ϑ ≤ γ)
    (A : Matrix (V × (Fin 2 ⊕ Fin 2)) (W × (Fin 2 ⊕ Fin 2)) ℂ) :
    (weightedRowNorm (expWeight (ϑ / a) fun x x' ↦ LatticeGauge.torusDist (π x.1) (π' x'.1))
        A : ℝ) ≤
      2 * Real.exp (3 * ϑ) *
        (letI := piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := V) (n := W)
            (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
          (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R' ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockNorm (fun x ↦ EuclideanSpace.torusCoarse a R' (π x.1 + u))
              (fun x ↦ EuclideanSpace.torusCoarse a R' (π' x.1 + u)) A)) : ℝ)) := by
  have hd : ∀ (x : V × (Fin 2 ⊕ Fin 2)) (x' : W × (Fin 2 ⊕ Fin 2)),
      ϑ / a * LatticeGauge.torusDist (π x.1) (π' x'.1) ≤
        γ * (ZMod.torusSupDist (EuclideanSpace.torusCoarse a R' (π x.1 + u))
          (EuclideanSpace.torusCoarse a R' (π' x'.1 + u)) : ℝ) + 3 * ϑ := fun x x' ↦ by
    have h := EuclideanSpace.div_mul_torusDist_le_torusSupDist_torusCoarse (π x.1) (π' x'.1) u
      hϑ
    rw [Fintype.card_fin] at h
    have hD : (0 : ℝ) ≤ (ZMod.torusSupDist (EuclideanSpace.torusCoarse a R' (π x.1 + u))
        (EuclideanSpace.torusCoarse a R' (π' x'.1 + u)) : ℝ) := Nat.cast_nonneg _
    push_cast at h
    nlinarith [mul_le_mul_of_nonneg_right hγ hD]
  have h4 : √(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, show ((2 + 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine (weightedRowNorm_expWeight_le_exp_mul_blockNorm_piEuclidean (𝕜 := ℂ)
    (p := fun x ↦ EuclideanSpace.torusCoarse a R' (π x.1 + u))
    (q := fun x ↦ EuclideanSpace.torusCoarse a R' (π' x.1 + u))
    A (dY := fun z z' : Fin 3 → ZMod R' ↦ (ZMod.torusSupDist z z' : ℝ)) hd).trans_eq ?_
  rw [h4]
  ring

/-- **The carrier's fine row norm from a bound on `N_γ(a⁻¹ A)`** (the physical normalisation of
eq:zero-row-bounds, QED3.tex 31a47c5 l.7155–7157, mesh `a⁻¹`): if `N_γ(a⁻¹ A) ≤ a'` on the
translated blocks of side `a`, then the row norm of `A` weighted by `e^{(ϑ/a) d_1}` is at most
`2 e^{3ϑ} a' a` for `ϑ ≥ 0`, `3 ϑ ≤ γ`
(`weightedRowNorm_expWeight_torusDist_le_two_mul_exp_mul_blockNorm`). -/
theorem weightedRowNorm_expWeight_torusDist_le_of_blockNorm_inv_smul_le {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq W] {a R' : ℕ} [NeZero a] [NeZero R']
    (π : V → Fin 3 → ZMod (a * R')) (π' : W → Fin 3 → ZMod (a * R'))
    (u : Fin 3 → ZMod (a * R')) {ϑ γ a' : ℝ} (hϑ : 0 ≤ ϑ) (hγ : 3 * ϑ ≤ γ)
    (A : Matrix (V × (Fin 2 ⊕ Fin 2)) (W × (Fin 2 ⊕ Fin 2)) ℂ)
    (hA : (letI := piEuclideanOpNormedAddCommGroup (𝕜 := ℂ) (m := V) (n := W)
            (s := Fin 2 ⊕ Fin 2) (s' := Fin 2 ⊕ Fin 2);
          (weightedRowNorm (expWeight γ fun z z' : Fin 3 → ZMod R' ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockNorm (fun x ↦ EuclideanSpace.torusCoarse a R' (π x.1 + u))
              (fun x ↦ EuclideanSpace.torusCoarse a R' (π' x.1 + u))
              (((a : ℝ))⁻¹ • A))) : ℝ)) ≤ a') :
    (weightedRowNorm (expWeight (ϑ / a) fun x x' ↦ LatticeGauge.torusDist (π x.1) (π' x'.1))
        A : ℝ) ≤ 2 * Real.exp (3 * ϑ) * a' * a := by
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have h := weightedRowNorm_expWeight_torusDist_le_two_mul_exp_mul_blockNorm π π' u hϑ hγ
    (((a : ℝ))⁻¹ • A)
  rw [weightedRowNorm_smul, NNReal.coe_mul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
    at h
  have h2 := h.trans (mul_le_mul_of_nonneg_left hA (by positivity))
  have h3 := mul_le_mul_of_nonneg_left h2 ha.le
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h3
  linarith only [h3]

end Matrix

namespace AffineSignedPerm

open Matrix ZMod Complex LatticeGauge LatticeGauge.Abelian EuclideanSpace
open scoped Kronecker

/-- **FBM1's zero-row constant gives the carrier's zero-field row bounds** (reduction of the
calibration of `a'`, Divergences DEF-W111-SCALE (13); the source statement is
eq:zero-row-bounds, QED3.tex 31a47c5 l.7146–7161, encoded by `IsZeroRowConstant`; this theorem
re-expresses it in the carrier's norm): if `(γd, a')` is a zero-row constant
(`IsZeroRowConstant`) at the translate `t`, then at every depth `k ≥ 1`, torus
`(ℤ/L^k L N')³`, mass `0 ≤ m ≤ L^{-k}`, character `α` and FBM1 penalty coefficients (`y ∈ ℝ`
and `y = ∞`), the zero-field blocked operator `F_y(0)` in the carrier's form
`blockedChamberDirac` (the means `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` as `blockMean` of the unit blocks and of
the composite `L`-blocks, `blockedChamberDiracC_coe`) is invertible, and for `ϑ ≥ 0`,
`3 ϑ ≤ γd` its inverse and the Hölder quotients `δ_{α,0} F_y(0)⁻¹` on every family of pairs at
sup distance at most `L^k` have row norms weighted by `e^{(ϑ/L^k) d_1}` at most
`2 e^{3ϑ} a' L^k`: the zero-row inputs of `smallRowBounds_blockedChamberDirac_of_zeroRowBounds`
(the input form of `exists_zeroRowBounds_and_smallRowBounds_blockedChamberDirac`) at
`C = 2 e^{3ϑ} a'`, here at the seam character `α` and its pair transports
(`Matrix.weightedRowNorm_expWeight_torusDist_le_of_blockNorm_inv_smul_le`). -/
theorem IsZeroRowConstant.weightedRowNorm_blockedChamberDirac_inv_le {ρ : ℝ} {L : ℕ}
    [NeZero L] {αh γd a' : ℝ} {t : ℕ → ℕ} (h : IsZeroRowConstant ρ L αh γd a' t) {ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hϑγ : 3 * ϑ ≤ γd) (N' k₀ : ℕ) [NeZero N'] (hk₀ : 1 ≤ k₀) (m : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / (L ^ k₀ : ℕ)) (α : Set.powersetCard (Fin 3) 1 → ℝ) :
    let β₁ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → Fin 3 → ZMod (L * N') := fun x ↦
      torusCoarse (L ^ k₀) (L * N') (x + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDirac (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (fun b ↦ Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
          ⟨b.site + fun _ ↦ (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))),
            b.dirs⟩))
        (1 ⊗ₖ fromBlocks 0 1 1 0) (blockMean (fun v ↦ β₁ v.1) 1)
        (blockMean (fun v ↦ torusCoarse L N'
          (β₁ v.1 + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦ IsUnit (F c) ∧
      (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusDist x.1.1 x'.1.1)) (F c)⁻¹ : ℝ) ≤
        2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ) ∧
      ∀ (Q : Type) [Fintype Q]
        (fst snd : Q → (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
            (fun (r : Q × (Fin 2 ⊕ Fin 2))
              (x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2)) ↦ torusDist (fst r.1).1 x'.1.1))
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
            (fun q ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
              ((((((fst q).1 μ +
                (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val : ℤ) +
                ((snd q).1 μ - (fst q).1 μ).valMinAbs) /
                  ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)) * (F c)⁻¹) : ℝ) ≤
          2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ)
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ) := by
  intro β₁ F P
  have hN : ∀ z, #{v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) |
      torusCoarse (L ^ k₀) (L * N')
        (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) = z} =
      (L ^ k₀) ^ Fintype.card (Fin 3) * Fintype.card (SignedPerm (Fin 3)) := fun z ↦ by
    rw [← card_filter_torusCoarse_eq (ι := Fin 3) (L := L ^ k₀) (N' := L * N') z]
    refine (card_filter_fst_eq_mul (C := SignedPerm (Fin 3))
      fun x : Fin 3 → ZMod (L ^ k₀ * (L * N')) ↦ torusCoarse (L ^ k₀) (L * N')
        (x + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) = z).trans ?_
    congr 1
    refine Finset.card_equiv
      (Equiv.addRight fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) fun x ↦ ?_
    simp
  have hF : ∀ c, blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
      (fun b ↦ (Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
        ⟨b.site + fun _ ↦ (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))),
          b.dirs⟩) : ℂ))
      (1 ⊗ₖ fromBlocks 0 1 1 0)
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))) 1 *
        blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))) 1)
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))) 1 *
        blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
          torusCoarse L N' (z + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
        blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))) 1) c = F c :=
      fun c ↦ by
    simp only [F, β₁, blockLiftUnits_mul_blockAverageUnits,
      blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _ hN]
    simp only [blockMeanUnits_one_eq_blockMean]
    exact blockedChamberDiracC_coe _ _ ρ _ _ _ _ _ _ c
  obtain ⟨-, H⟩ := h
  obtain ⟨H1, H2⟩ := H N' k₀ hk₀ m hm0 hm1 α
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨hU, hrow, hhol⟩ := H1 y
    beta_reduce at hU hrow hhol
    rw [hF] at hU hrow hhol
    have h1 := Matrix.weightedRowNorm_expWeight_torusDist_le_of_blockNorm_inv_smul_le
      (V := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
      (W := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) (a := L ^ k₀)
      (R' := L * N') (fun v ↦ v.1) (fun v ↦ v.1)
      (fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) hϑ hϑγ _ hrow
    refine ⟨hU, h1, fun Q _ fst snd hshort ↦ ?_⟩
    exact Matrix.weightedRowNorm_expWeight_torusDist_le_of_blockNorm_inv_smul_le
      (V := Q) (W := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) (a := L ^ k₀)
      (R' := L * N') (fun q ↦ (fst q).1) (fun v ↦ v.1)
      (fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) hϑ hϑγ _ (hhol Q fst snd hshort)
  · obtain ⟨hU, hrow, hhol⟩ := H2
    beta_reduce at hU hrow hhol
    rw [hF] at hU hrow hhol
    have h1 := Matrix.weightedRowNorm_expWeight_torusDist_le_of_blockNorm_inv_smul_le
      (V := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3))
      (W := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) (a := L ^ k₀)
      (R' := L * N') (fun v ↦ v.1) (fun v ↦ v.1)
      (fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) hϑ hϑγ _ hrow
    refine ⟨hU, h1, fun Q _ fst snd hshort ↦ ?_⟩
    exact Matrix.weightedRowNorm_expWeight_torusDist_le_of_blockNorm_inv_smul_le
      (V := Q) (W := (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) (a := L ^ k₀)
      (R' := L * N') (fun q ↦ (fst q).1) (fun v ↦ v.1)
      (fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) hϑ hϑγ _ (hhol Q fst snd hshort)

/-! ### The small-field bounds from given zero-field bounds -/

section InputForm

universe uQ

open Function CubicalCell
open scoped NNReal

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The perturbation of the blocked operator at an explicit rate and constant** (FBM1, proof of
Proposition 3.2, `N(F_y(B) - F_y(0)) ≤ C_V δ`, QED3.tex 31a47c5 l.7164–7173; NOT the source
statement: the carrier's `ℓ¹`-weighted row norm and its `C_V`, Divergences DEF-W111-SCALE (13)):
the third bound of `exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small` at every rate
`ϑ ≥ 0`, without its smallness hypothesis, with
`C_V(ϑ) = e^ϑ |s| (|w_{n+1}|/2)(|ρ| + 1) + 4 b ((1 + |s|)/2) · 4 e^{ϑ(n+1)L}`: the hop changes by
at most `e^{ϑ/ℓ₁} δ |s| (|w_{n+1}|/2)(|ρ| + 1)` (`weightedRowNorm_chamberDirac_sub_le`), each
block mean by `2 e^{ϑ(n+1)L} ℓ₁ δ` (`coe_weightedRowNorm_blockMean_sub_le`: the weight is at
most `e^{ϑ(n+1)L}` on an `L`-block) and the penalty coefficients are at most `b/ℓ₁`. -/
theorem weightedRowNorm_blockedChamberDirac_sub_le_of_rate
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (L : ℕ) [NeZero L] {b : ℝ} (hb : 0 ≤ b) {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {N : ℕ} [NeZero N]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (ℓ₁ : ℕ) [NeZero ℓ₁]
    {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x')
    (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    {c : Bool × Bool → ℂ} (hdisk : ∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) (M : ℝ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) {δ : ℝ}
    (hδ : 0 ≤ δ) (hu : ∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) (hφ₁ : ∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ)
    (hφL : ∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ) :
    (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c -
          blockedChamberDirac γ w ρ p M (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c) : ℝ) ≤
      (Real.exp ϑ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (ϑ * (n + 1) * L))) * δ := by
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := 1 ⊗ₖ Γ with hSdef
  set P₁ := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁ with hP₁def
  set P₁' := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁' with hP₁'def
  set PL := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 with hPLdef
  set PL' := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL with hPL'def
  have hdecomp : blockedChamberDirac γ w ρ p M u S P₁' PL' c -
      blockedChamberDirac γ w ρ p M (fun _ ↦ 1) S P₁ PL c =
      (chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M (fun _ ↦ 1)) +
      ∑ a, c a • (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a) := by
    simp only [blockedChamberDirac, smul_sub, sum_sub_distrib]
    abel
  set K := Real.exp (ϑ * (n + 1) * L) with hKdef
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K := by
    intro a a' h
    obtain ⟨k₀, -, hk⟩ := hβ a.1.1
    have h1 : a.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp
    have h2 : a'.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp [h]
    have hd := torusDist_le_of_mem_photonCube hp h1 h2
    rw [hωdef, coe_expWeight, hKdef, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 a'.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * (n + 1) * L := by
          push_cast
          field_simp
  have hδ' : 0 ≤ (ℓ₁ : ℝ) * δ := by positivity
  have hδP₁ : (weightedRowNorm ω (P₁' - P₁) : ℝ) ≤ K * (2 * (ℓ₁ * δ)) :=
    coe_weightedRowNorm_blockMean_sub_le _ φ₁ φ₁' hδ' hφ₁ ω hK0 fun a a' h ↦
      hK a a' (hnest _ _ h)
  have hδPL : (weightedRowNorm ω (PL' - PL) : ℝ) ≤ K * (2 * (ℓ₁ * δ)) :=
    coe_weightedRowNorm_blockMean_sub_le _ 1 φL hδ' (fun v ↦ by simpa using hφL v) ω hK0
      fun a a' h ↦ hK a a' h
  have hpiece : ∀ a : Bool × Bool,
      (weightedRowNorm ω (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a) : ℝ) ≤
        (1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ)) := by
    intro a
    have e : penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a =
        ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          ((if a.2 then PL' else P₁' - PL') - (if a.2 then PL else P₁ - PL)) := by
      simp only [penaltyPiece, Matrix.mul_sub]
    rw [e]
    have hY : (weightedRowNorm ω ((if a.2 then PL' else P₁' - PL') -
        (if a.2 then PL else P₁ - PL)) : ℝ) ≤ 4 * K * (ℓ₁ * δ) := by
      split_ifs
      · exact hδPL.trans (by nlinarith [hK0, hδ'])
      · have e2 : P₁' - PL' - (P₁ - PL) = (P₁' - P₁) - (PL' - PL) := by abel
        rw [e2]
        calc (weightedRowNorm ω ((P₁' - P₁) - (PL' - PL)) : ℝ) ≤
              weightedRowNorm ω (P₁' - P₁) + weightedRowNorm ω (PL' - PL) := by
              exact_mod_cast weightedRowNorm_sub_le
          _ ≤ K * (2 * (ℓ₁ * δ)) + K * (2 * (ℓ₁ * δ)) := add_le_add hδP₁ hδPL
          _ = 4 * K * (ℓ₁ * δ) := by ring
    have hσ : ‖(if a.1 then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> simp
    calc (weightedRowNorm ω (((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          ((if a.2 then PL' else P₁' - PL') - (if a.2 then PL else P₁ - PL))) : ℝ)
        ≤ weightedRowNorm ω ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          weightedRowNorm ω ((if a.2 then PL' else P₁' - PL') -
            (if a.2 then PL else P₁ - PL)) := by
          exact_mod_cast weightedRowNorm_mul_le hωm _ _
      _ ≤ (1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ)) :=
          mul_le_mul (coe_weightedRowNorm_spinProjection_le hΓ hΓΓ _ hσ) hY
            (NNReal.coe_nonneg _) (by positivity)
  have hc : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
    have h := hdisk a
    have hb' : 0 ≤ b / ℓ₁ := by positivity
    have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
      h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
    by_cases h0 : ‖c a‖ = 0
    · rw [h0]
      exact hb'
    · exact le_of_mul_le_mul_right (by rwa [sq] at h')
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  rw [hdecomp]
  have hhop := weightedRowNorm_chamberDirac_sub_le hp hγ hγγ w ρ M hϑℓ (s := s) hu
  have hsum := coe_weightedRowNorm_sum_smul_le ω c
    (fun a ↦ penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a)
  calc (weightedRowNorm ω ((chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M (fun _ ↦ 1)) +
        ∑ a, c a • (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a)) : ℝ)
      ≤ weightedRowNorm ω (chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M (fun _ ↦ 1)) +
        weightedRowNorm ω (∑ a, c a • (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a)) := by
        exact_mod_cast weightedRowNorm_add_le
    _ ≤ Real.exp (ϑ / ℓ₁) * δ * (Fintype.card s * cw) +
        ∑ a : Bool × Bool, b / ℓ₁ * ((1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ))) := by
        refine add_le_add hhop (hsum.trans (sum_le_sum fun a _ ↦ ?_))
        exact mul_le_mul (hc a) (hpiece a) (NNReal.coe_nonneg _) (by positivity)
    _ ≤ Real.exp ϑ * δ * (Fintype.card s * cw) +
        ∑ a : Bool × Bool, b / ℓ₁ * ((1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ))) := by
        gcongr
        exact div_le_self hϑ hℓ₁1
    _ = (Real.exp ϑ * (Fintype.card s * cw) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * K)) * δ := by
        have hℓ₁0 : (ℓ₁ : ℝ) ≠ 0 := by positivity
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool]
        simp only [nsmul_eq_mul]
        push_cast
        field_simp

/-- **Reduction of FBM1 Proposition 3.2, the first bound, from a given zero-field bound**
(QED3.tex 31a47c5 `prop:small-connection-inverse` l.7164–7173 with eq:zero-row-bounds
l.7155–7157 as INPUT; NOT the source statement: the data and the norm of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small` and the carrier's `C_V(ϑ)` in place
of the printed `C_V = 2e(42 + 6b)`, Divergences DEF-W111-SCALE (13)). The input form of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`: for every rate `ϑ ≥ 0` and constant
`C ≥ 0` with `N(F_y(0)⁻¹) ≤ C ℓ₁`, link fields within `δ` and phases within `ℓ₁ δ` of the zero
field with `C_V(ϑ) δ C ℓ₁ ≤ 1/2` give `F_y(B)` invertible, `N(F_y(B)⁻¹) ≤ 2 C ℓ₁` (the Neumann
series) and `N(F_y(B) - F_y(0)) ≤ C_V(ϑ) δ`, `C_V(ϑ)` of
`weightedRowNorm_blockedChamberDirac_sub_le_of_rate`; `F_y(0)` is invertible by the `ℓ²` theory
(`exists_isUnit_and_l2_opNorm_inv_le`). -/
theorem weightedRowNorm_blockedChamberDirac_inv_le_of_zeroRowBound
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {C : ℝ}
    (hC : 0 ≤ C) {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (ℓ₁ : ℕ) [NeZero ℓ₁]
    (β : (Fin (n + 1) → ZMod N) → B)
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x')
    (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hL₁ : blockMean (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1)
    (Γ : Matrix s s ℂ) (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (c : Bool × Bool → ℂ) (hdisk : ∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re)
    (hfine : ∀ σ, 0 ≤ (c (σ, false)).re) (hcoarse : ∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re)
    (m : ℝ) (hm0 : 0 ≤ m)
    (hF₀ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) {δ : ℝ}
    (hδ : 0 ≤ δ) (hu : ∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) (hφ₁ : ∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ)
    (hφL : ∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ)
    (hsmall : (Real.exp ϑ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
      4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (ϑ * (n + 1) * L))) * δ * (C * ℓ₁) ≤
        1 / 2) :
    IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹ : ℝ) ≤
        2 * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c -
          blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c) : ℝ) ≤
        (Real.exp ϑ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
          4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (ϑ * (n + 1) * L))) * δ := by
  obtain ⟨cb', -, hL2⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0
  have hV₀ := weightedRowNorm_blockedChamberDirac_sub_le_of_rate γ w ρ hγ hγγ L hb hϑ hp ℓ₁ hβ
    hnest φ₁ hΓ hΓΓ hdisk (m + ρ / 2 * ∑ i, w i) u φ₁' φL hδ hu hφ₁ hφL
  set CV := Real.exp ϑ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
    4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (ϑ * (n + 1) * L)) with hCVdef
  have hCV : 0 ≤ CV := by positivity
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set F₀ := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hF₀def
  set F' := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hF'def
  obtain ⟨-, hU₀, -⟩ := hL2 N p hp β (L * ℓ₁) hβ Γ hΓ hΓΓ (blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁)
    (isHermitian_blockMean _ _) (blockMean_mul_self _ _) hL₁ (kronecker_one_mul_blockMean _ _ Γ)
    c (b / ℓ₁) (κ / ℓ₁) (by positivity) (by positivity) hdisk hfine hcoarse m hm0
  set V := F' - F₀ with hVdef
  have hV : (weightedRowNorm ω V : ℝ) ≤ CV * δ := hV₀
  have hrow₀ : (weightedRowNorm ω (Ring.inverse F₀) : ℝ) ≤ C * ℓ₁ := by
    rw [← nonsing_inv_eq_ringInverse]
    exact hF₀
  have hF'eq : F' = F₀ + V := by rw [hVdef]; abel
  have hC' : 0 ≤ C * ℓ₁ := by positivity
  have hη : 0 ≤ CV * δ := by positivity
  obtain ⟨hU', hN'⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hω0 hωm hU₀
    (C := (C * ℓ₁).toNNReal) (η := (CV * δ).toNNReal)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC']; exact hrow₀)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hη]; exact hV)
    (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hC',
        Real.coe_toNNReal _ hη]
      push_cast
      linarith)
  rw [← hF'eq] at hU' hN'
  refine ⟨hU', ?_, hV⟩
  rw [nonsing_inv_eq_ringInverse]
  calc (weightedRowNorm ω (Ring.inverse F') : ℝ) ≤ ((2 * (C * ℓ₁).toNNReal : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 hN'
    _ = 2 * (C * ℓ₁) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hC']
        norm_num

/-- **Reduction of FBM1 Proposition 3.2 at `k ≥ 1` from given zero-field bounds** (QED3.tex
31a47c5 `prop:small-connection-inverse` l.7164–7173 with eq:zero-row-bounds l.7155–7157 as INPUT;
NOT the source statement: the data and the norm of
`exists_zeroRowBounds_and_smallRowBounds_blockedChamberDirac` and the carrier's `C_V(ϑ)` in place
of the printed `C_V = 2e(42 + 6b)`, Divergences DEF-W111-SCALE (13)). The input form of
`exists_zeroRowBounds_and_smallRowBounds_blockedChamberDirac`: nothing is existential. For every
rate `ϑ ≥ 0` with `e^{3ϑ} ≤ 32` and every constant `C ≥ 0`, if the zero-field operator `F_y(0)`
has `N(F_y(0)⁻¹) ≤ C ℓ₁` and `N(δ_{α,0} F_y(0)⁻¹) ≤ C ℓ₁` on every family of short pairs (at the
source instance: `IsZeroRowConstant.weightedRowNorm_blockedChamberDirac_inv_le`, `C = 2 e^{3ϑ} a'`),
then for link fields within `δ` and phases within `ℓ₁ δ` of the zero field with
`C_V(ϑ) δ C ℓ₁ ≤ 1/2`, `C_V(ϑ) = e^ϑ |s| (|w₃|/2)(|ρ| + 1) + 4 b ((1 + |s|)/2) · 4 e^{3ϑL}`
(`weightedRowNorm_blockedChamberDirac_sub_le_of_rate`), the operator `F_y(B)` is invertible,
`N(F_y(B)⁻¹) ≤ 2 C ℓ₁` (the Neumann series) and `N(δ_{α,U} F_y(B)⁻¹) ≤ 18 C ℓ₁` for pair phases
with `d_X^{-α} |U - 1| ≤ 1/4` (`2 + 2 · (1/4) · 32 = 18`,
`Matrix.weightedRowNorm_holderQuotient_mul_inv_add_le`). -/
theorem smallRowBounds_blockedChamberDirac_of_zeroRowBounds (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (h32 : Real.exp (3 * ϑ) ≤ 32) {C : ℝ} (hC : 0 ≤ C)
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B)
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    (β₁ : (Fin 3 → ZMod N) → B₁) (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x')
    (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1)
    (Γ : Matrix s s ℂ) (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (c : Bool × Bool → ℂ) (hdisk : ∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re)
    (hfine : ∀ σ, 0 ≤ (c (σ, false)).re) (hcoarse : ∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re)
    (m : ℝ) (hm0 : 0 ≤ m)
    (hF₀ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
        (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁)
    (hH₀ : ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
              (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹) : ℝ) ≤
        C * ℓ₁)
    (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
    (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) (hφ₁ : ∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ)
    (hφL : ∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ)
    (hsmall : (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ * (C * ℓ₁) ≤
        1 / 2) :
    IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c).det ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹ : ℝ) ≤
        2 * (C * ℓ₁) ∧
      ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ U : Q → ℂ,
      (∀ q, ‖U q - 1‖ ≤ 1 / 4 * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        18 * (C * ℓ₁) := by
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have e1 : w (Fin.last (2 + 1)) = w 3 := rfl
  have e2 : Real.exp (ϑ * (((2 : ℕ) : ℝ) + 1) * L) = Real.exp (3 * ϑ * L) := by
    congr 1
    push_cast
    ring
  obtain ⟨hU', hinv, hV⟩ := weightedRowNorm_blockedChamberDirac_inv_le_of_zeroRowBound (n := 2)
    γ w ρ hγ hγγ hw hρ hw0 L hb hκ hϑ hC N p hp ℓ₁ β hβ β₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hF₀ u φ₁' φL hδ hu hφ₁ hφL (by rw [e1, e2]; exact hsmall)
  rw [e1, e2] at hV
  obtain ⟨cb', -, hL2⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0
  set CV := Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
    4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L)) with hCVdef
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set F₀ := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hF₀def
  set F' := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hF'def
  obtain ⟨-, hU₀, -⟩ := hL2 N p hp β (L * ℓ₁) hβ Γ hΓ hΓΓ (blockMean (s := s)
    (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) φ₁)
    (isHermitian_blockMean _ _) (blockMean_mul_self _ _) hL₁ (kronecker_one_mul_blockMean _ _ Γ)
    c (b / ℓ₁) (κ / ℓ₁) (by positivity) (by positivity) hdisk hfine hcoarse m hm0
  have hF₀u : IsUnit F₀.det := (isUnit_iff_isUnit_det _).1 hU₀
  set V := F' - F₀ with hVdef
  have hF'eq : F' = F₀ + V := by rw [hVdef]; abel
  have hC' : 0 ≤ C * ℓ₁ := by positivity
  refine ⟨(isUnit_iff_isUnit_det _).1 hU', hinv, fun Q _ fst snd hshort U hU ↦ ?_⟩
  -- the Hölder bound
  have hH := hH₀ Q fst snd hshort
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hω'def
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hK : ∀ q b, ω' q b ≤ (Real.exp (3 * ϑ)).toNNReal * ω (snd q.1, q.2) b := fun q b ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
      coe_expWeight, coe_expWeight, ← Real.exp_add, Real.exp_le_exp]
    have h1 := torusDist_triangle (fst q.1).1 (snd q.1).1 b.1.1
    have h3 : torusDist (fst q.1).1 (snd q.1).1 ≤ 3 * ℓ₁ := by
      rw [torusDist]
      calc ∑ ν, (((fst q.1).1 ν - (snd q.1).1 ν).valMinAbs.natAbs : ℝ)
          ≤ ∑ _ν : Fin 3, (ℓ₁ : ℝ) := Finset.sum_le_sum fun ν _ ↦ by
            exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν).trans (hshort q.1)
        _ = 3 * ℓ₁ := by simp
    have h2 : ϑ / ℓ₁ * torusDist (fst q.1).1 (snd q.1).1 ≤ 3 * ϑ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ₁0]
      nlinarith [mul_le_mul_of_nonneg_left h3 hϑ]
    nlinarith [mul_le_mul_of_nonneg_left h1 hϑℓ]
  have hVF : weightedRowNorm ω V * weightedRowNorm ω F₀⁻¹ ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    push_cast
    calc (weightedRowNorm ω V : ℝ) * weightedRowNorm ω F₀⁻¹ ≤ CV * δ * (C * ℓ₁) :=
          mul_le_mul hV hF₀ (NNReal.coe_nonneg _) (by positivity)
      _ ≤ 1 / 2 := hsmall
  have hdpos : ∀ q, 0 < (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (ℓ₁ : ℝ)) ^ α :=
    fun q ↦ Real.rpow_pos_of_pos (max_torusSupDist_one_div_pos ℓ₁ _ _) α
  have hU4 : ∀ q, ‖U q - 1‖ ≤ ((4⁻¹ : ℝ≥0) : ℝ) *
      (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α := fun q ↦ by
    rw [NNReal.coe_inv, NNReal.coe_ofNat, ← one_div]
    exact hU q
  obtain ⟨-, hN⟩ := weightedRowNorm_holderQuotient_mul_inv_add_le hω0 hωm hω'm hdpos hU4 hK
    hF₀u hVF
  rw [hF'eq]
  refine (NNReal.coe_le_coe.2 hN).trans ?_
  push_cast
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hE := (Real.exp_pos (3 * ϑ)).le
  have hA : 2 * 4⁻¹ * Real.exp (3 * ϑ) * (weightedRowNorm ω F₀⁻¹ : ℝ) ≤
      2 * 4⁻¹ * Real.exp (3 * ϑ) * (C * ℓ₁) :=
    mul_le_mul_of_nonneg_left hF₀ (by positivity)
  have hB : 2 * 4⁻¹ * Real.exp (3 * ϑ) * (C * ℓ₁) ≤ 2 * 4⁻¹ * 32 * (C * ℓ₁) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32 (by norm_num)) hC'
  linarith only [hA, hB, hH]


/-- **Reduction of FBM1 Proposition 3.2, the Hölder bound, at `k ≥ 1` from given zero-field
bounds, at every phase size** (QED3.tex 31a47c5 `prop:small-connection-inverse` l.7164–7173 with
eq:zero-row-bounds l.7155–7157 as INPUT; NOT the source statement: the data, the norm and the
`C_V(ϑ)` of `smallRowBounds_blockedChamberDirac_of_zeroRowBounds`, and arbitrary pair phases
`|U - 1| ≤ θ d_X^α` in place of FBM1's covariant phases `U_B`; Divergences DEF-W111-SCALE (13),
DEF-HOLDER-L1-SEPARATION). The input form of
`exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small`: nothing is
existential. For every rate `ϑ ≥ 0` and constant `C ≥ 0` with `N(F_y(0)⁻¹) ≤ C ℓ₁`,
`N(δ_{α,0} F_y(0)⁻¹) ≤ C ℓ₁` on the short pairs and `C_V(ϑ) δ C ℓ₁ ≤ 1/2`, the operator `F_y(B)`
is invertible, `N(F_y(B)⁻¹) ≤ 2 C ℓ₁`, and `N(δ_{α,U} F_y(B)⁻¹) ≤ (2 + 2 θ e^{3ϑ}) C ℓ₁` for every
family of short pairs and pair phases with `|U - 1| ≤ θ d_X^α`
(`Matrix.weightedRowNorm_holderQuotient_mul_inv_add_le`). At `θ = 1/4`, `e^{3ϑ} ≤ 32` this is the
`18` of `smallRowBounds_blockedChamberDirac_of_zeroRowBounds`. -/
theorem weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {C : ℝ}
    (hC : 0 ≤ C)
    {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B)
    (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁))
    (β₁ : (Fin 3 → ZMod N) → B₁) (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x')
    (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1)
    (Γ : Matrix s s ℂ) (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1)
    (c : Bool × Bool → ℂ) (hdisk : ∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re)
    (hfine : ∀ σ, 0 ≤ (c (σ, false)).re) (hcoarse : ∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re)
    (m : ℝ) (hm0 : 0 ≤ m)
    (hF₀ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
        (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁)
    (hH₀ : ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
              (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹) : ℝ) ≤
        C * ℓ₁)
    (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
    (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) (hφ₁ : ∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ)
    (hφL : ∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ)
    (hsmall : (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ * (C * ℓ₁) ≤
        1 / 2) :
    IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c).det ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹ : ℝ) ≤
        2 * (C * ℓ₁) ∧
      ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ q, ‖U q - 1‖ ≤ θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        (2 + 2 * θ * Real.exp (3 * ϑ)) * (C * ℓ₁) := by
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have e1 : w (Fin.last (2 + 1)) = w 3 := rfl
  have e2 : Real.exp (ϑ * (((2 : ℕ) : ℝ) + 1) * L) = Real.exp (3 * ϑ * L) := by
    congr 1
    push_cast
    ring
  obtain ⟨hU', hinv, hV⟩ := weightedRowNorm_blockedChamberDirac_inv_le_of_zeroRowBound (n := 2)
    γ w ρ hγ hγγ hw hρ hw0 L hb hκ hϑ hC N p hp ℓ₁ β hβ β₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hF₀ u φ₁' φL hδ hu hφ₁ hφL (by rw [e1, e2]; exact hsmall)
  rw [e1, e2] at hV
  obtain ⟨cb', -, hL2⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0
  set CV := Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
    4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L)) with hCVdef
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set F₀ := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hF₀def
  set F' := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hF'def
  obtain ⟨-, hU₀, -⟩ := hL2 N p hp β (L * ℓ₁) hβ Γ hΓ hΓΓ (blockMean (s := s)
    (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) φ₁)
    (isHermitian_blockMean _ _) (blockMean_mul_self _ _) hL₁ (kronecker_one_mul_blockMean _ _ Γ)
    c (b / ℓ₁) (κ / ℓ₁) (by positivity) (by positivity) hdisk hfine hcoarse m hm0
  have hF₀u : IsUnit F₀.det := (isUnit_iff_isUnit_det _).1 hU₀
  set V := F' - F₀ with hVdef
  have hF'eq : F' = F₀ + V := by rw [hVdef]; abel
  refine ⟨(isUnit_iff_isUnit_det _).1 hU', hinv, fun Q _ fst snd hshort U θ hU ↦ ?_⟩
  -- the Hölder bound
  have hH := hH₀ Q fst snd hshort
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hω'def
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hK : ∀ q b, ω' q b ≤ (Real.exp (3 * ϑ)).toNNReal * ω (snd q.1, q.2) b := fun q b ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
      coe_expWeight, coe_expWeight, ← Real.exp_add, Real.exp_le_exp]
    have h1 := torusDist_triangle (fst q.1).1 (snd q.1).1 b.1.1
    have h3 : torusDist (fst q.1).1 (snd q.1).1 ≤ 3 * ℓ₁ := by
      rw [torusDist]
      calc ∑ ν, (((fst q.1).1 ν - (snd q.1).1 ν).valMinAbs.natAbs : ℝ)
          ≤ ∑ _ν : Fin 3, (ℓ₁ : ℝ) := Finset.sum_le_sum fun ν _ ↦ by
            exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν).trans (hshort q.1)
        _ = 3 * ℓ₁ := by simp
    have h2 : ϑ / ℓ₁ * torusDist (fst q.1).1 (snd q.1).1 ≤ 3 * ϑ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ₁0]
      nlinarith [mul_le_mul_of_nonneg_left h3 hϑ]
    nlinarith [mul_le_mul_of_nonneg_left h1 hϑℓ]
  have hVF : weightedRowNorm ω V * weightedRowNorm ω F₀⁻¹ ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    push_cast
    calc (weightedRowNorm ω V : ℝ) * weightedRowNorm ω F₀⁻¹ ≤ CV * δ * (C * ℓ₁) :=
          mul_le_mul hV hF₀ (NNReal.coe_nonneg _) (by positivity)
      _ ≤ 1 / 2 := hsmall
  have hdpos : ∀ q, 0 < (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (ℓ₁ : ℝ)) ^ α :=
    fun q ↦ Real.rpow_pos_of_pos (max_torusSupDist_one_div_pos ℓ₁ _ _) α
  obtain ⟨-, hN⟩ := weightedRowNorm_holderQuotient_mul_inv_add_le hω0 hωm hω'm hdpos hU hK
    hF₀u hVF
  rw [hF'eq]
  refine (NNReal.coe_le_coe.2 hN).trans ?_
  push_cast
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hA : 2 * θ * Real.exp (3 * ϑ) * (weightedRowNorm ω F₀⁻¹ : ℝ) ≤
      2 * θ * Real.exp (3 * ϑ) * (C * ℓ₁) :=
    mul_le_mul_of_nonneg_left hF₀ (by positivity)
  linarith only [hA, hH]

end InputForm

/-! ### The relabelling of the blocks and the reference domain -/

section Witness

/-- **A block mean depends only on the partition**: if two block maps `β`, `β'` have the same
fibres, their block means with the same phases agree (the relabelling of FBM1's blocks, e.g. the
cornered `ℕ`-valued labels `⌊x/ℓ₁⌋` of the auxiliary torus against `torusCoarse ℓ₁ R`). -/
theorem blockMean_congr_of_iff {V B B' s : Type*} [Fintype V] [DecidableEq B] [DecidableEq B']
    [DecidableEq s] {β : V → B} {β' : V → B'} (h : ∀ v v', β v = β v' ↔ β' v = β' v')
    (φ : V → Circle) : blockMean (s := s) β φ = blockMean β' φ := by
  ext a b
  rw [blockMean_apply, blockMean_apply]
  have hc : #{v | β v = β a.1} = #{v | β' v = β' a.1} :=
    congrArg Finset.card (Finset.filter_congr fun v _ ↦ h v a.1)
  rw [hc]
  exact if_congr (and_congr_left' (h a.1 b.1)) rfl rfl

/-- **Witness of the reference-domain hypotheses of the chain-level corollary**
(`AbelianGauge.exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds`): at the
source's mesh `a = η_k = 1/ℓ₁` (QED3.tex 31a47c5 l.6878, `a = η_k = L^{-k}`, `ℓ₁ = L^k`) and for
any radii `θ₀ ℓ₁ = e^{-3/4+ε}`, `θ₁ ℓ₁ = e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4` (the RG domain
`R̃_k + 𝔛_k` with its analytic margin, l.8748–8756, l.11355–11357), the zero connection with the
zero gauge satisfies both reference-domain hypotheses. -/
theorem exists_mul_eq_one_and_referenceDomain {X K Λ : Type*} [AddCommGroup X]
    (ℓ₁ : ℕ) [NeZero ℓ₁] (e ε : ℝ) (he : 0 < e) {θ₀ θ₁ : ℝ}
    (h₀ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (h₁ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (lk : X × Λ → K) (sh : Λ → X) (P : Λ → X → Prop) :
    (∃ a : ℝ, a * ℓ₁ = 1) ∧ ∃ (A₀ : K → ℝ) (ν : Λ → X → ℝ) (A : K → ℂ),
      (∀ j x μ, P j x → |A₀ (lk (x, μ)) - (ν j (x + sh μ) - ν j x)| ≤ θ₀) ∧
      ∀ l, ‖A l - A₀ l‖ ≤ θ₁ := by
  have hℓ : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hθ₀ : 0 ≤ θ₀ := by
    have h := Real.rpow_pos_of_pos he (-3 / 4 + ε)
    rw [← h₀] at h
    exact ((mul_pos_iff_of_pos_right hℓ).1 h).le
  have hθ₁ : 0 ≤ θ₁ := by
    have h : 0 < e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 := by positivity
    rw [← h₁] at h
    exact ((mul_pos_iff_of_pos_right hℓ).1 h).le
  refine ⟨⟨(ℓ₁ : ℝ)⁻¹, inv_mul_cancel₀ hℓ.ne'⟩, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0,
    fun _ _ _ _ ↦ by simpa using hθ₀, fun _ ↦ by simpa using hθ₁⟩

end Witness

end AffineSignedPerm

namespace AffineSignedPerm

open Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker NNReal

section ParametrixInput

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The parametrix of the blocked inverse from a given chart zero-field bound** (S3(a): the input
form of `exists_parametrix_blockedChamberDirac`; reduction of FBM1 §3.3 with eq:zero-row-bounds,
QED3.tex 31a47c5 l.7155–7157, as INPUT; NOT the source statement: the carrier's `C_V(ϑ)` and
`C_C(ϑ)` in place of the printed constants, Divergences DEF-W111-SCALE (13)). For every rate
`ϑ > 0` and constant `C ≥ 0`: if the zero-field operator of the auxiliary torus of side
`chartSide (L ℓ₁) J`, `J = ⌊3 (s_c / (L ℓ₁)) / 2⌋` (the translation map `torusCast`, the cornered
blocks `⌊x_ν / ℓ₁⌋`, `⌊x_ν / (L ℓ₁)⌋`, unit phases; it does not depend on the chart `k`) has
`N(F_aux,0⁻¹) ≤ C ℓ₁`, and the links and phases are within `δ` and `ℓ₁ δ` of the pure gauges with
`C_V(ϑ) δ C ℓ₁ ≤ 1/2` at the explicit
`C_V(ϑ) = e^ϑ |s| c_w + 4 b ((1 + |s|)/2) 4 e^{ϑ (n+1) L}`, `c_w = |w_{n+1}|/2 (|ρ| + 1)`
(`weightedRowNorm_blockedChamberDirac_sub_le_of_rate`), then every conclusion of
`exists_parametrix_blockedChamberDirac` holds at this `ϑ`, this `C` and the explicit commutator
constant `C_C(ϑ) = π (e^ϑ |s| c_w + 4 b (n + 1) L ((1 + |s|)/2) 2 e^{ϑ (n+1) L})`. The chart bound
is the only use of the small-field input
(`weightedRowNorm_blockedChamberDirac_inv_le_of_zeroRowBound` at the auxiliary torus); the
hypotheses `1 ≤ n` and `m ≤ 1/ℓ₁` of the existential form are not needed and are dropped. -/
theorem parametrix_blockedChamberDirac_of_zeroRowBound
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {ϑ : ℝ} (hϑ : 0 < ϑ) {C : ℝ}
    (hC : 0 ≤ C) :
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin (n + 1)) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin (n + 1)) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁ →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (Real.exp ϑ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (ϑ * (n + 1) * L))) * δ *
        (C * ℓ₁) ≤ 1 / 2 →
      (∀ k : Fin (n + 1) → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c)) : ℝ) ≤ 2 * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c) : ℝ) ≤
            2 * (C * ℓ₁)) ∧
      (∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
          (Real.pi * (Real.exp ϑ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
            4 * (b * (((n : ℝ) + 1) * L * ((1 + (Fintype.card s : ℝ)) / 2 *
              (2 * Real.exp (ϑ * (n + 1) * L))))))) / sc) ∧
      (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) *
          ∑ k : Fin (n + 1) → ZMod K, cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
              cutoffMatrix sc k =
        1 - ∑ k : Fin (n + 1) → ZMod K, ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
              cutoffMatrix sc k ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K, (cutoffMatrix sc k *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
            cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤ 2 ^ (n + 1) * (2 * (C * ℓ₁)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K, (⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
            blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
            cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 1) *
          ((Real.pi * (Real.exp ϑ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
            4 * (b * (((n : ℝ) + 1) * L * ((1 + (Fintype.card s : ℝ)) / 2 *
              (2 * Real.exp (ϑ * (n + 1) * L))))))) / sc *
          (2 * (C * ℓ₁))) := by
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K' := (1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (ϑ * (n + 1) * L)) with hK'def
  have hcw : 0 ≤ cw := by positivity
  have hK' : 0 ≤ K' := by positivity
  intro B B₁ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 sc K _
    hNK hdvd hodd hN3 hsc hF₀ u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  set J := 3 * (sc / (L * ℓ₁)) / 2 with hJw
  set CC := Real.pi * (Real.exp ϑ * (Fintype.card s * cw) + 4 * (b * (((n : ℝ) + 1) * L * K')))
    with hCCdef
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by omega
  have hscR : (0 : ℝ) < sc := by exact_mod_cast hsc0
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hβ := fun x ↦ hβt.exists_photonCube hLℓ0 hp x
  have hβ₁ := fun x ↦ hβ₁t.exists_photonCube (NeZero.pos ℓ₁) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun x x' h ↦ hβt.nest hβ₁t h
  have hJ₁ : L * ℓ₁ * J ≤ sc + L * ℓ₁ * (sc / 2 / (L * ℓ₁)) :=
    (chartBounds_three_mul_div_two hdvd hodd).1
  have hJ₂ : L * ℓ₁ * (sc / 2 / (L * ℓ₁)) + L * ℓ₁ * (J + 1) ≤ 2 * sc :=
    (chartBounds_three_mul_div_two hdvd hodd).2
  have hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin0 : 3 * sc + 4 * 0 + 3 ≤ 4 * (L * ℓ₁ * J) :=
    window_three_mul_div_two hdvd hodd (R := 0) (by omega)
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hpe : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  have hR4 : 4 * ((L * ℓ₁ : ℕ) : ℝ) ≤ sc := by exact_mod_cast hsc.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F := blockedChamberDirac γ w ρ p Mm u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set h := fun k : Fin (n + 1) → ZMod K ↦ cutoffMatrix (s := s) (N := N) sc k with hhdef
  set Sk := fun k : Fin (n + 1) → ZMod K ↦
    blockedLocalInverse γ w ρ L ℓ₁ Mm sc k u Γ φ₁' φL c with hSdef
  -- the local inverses on the auxiliary torus
  set ω' := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) with hω'def
  have hTa := isTorusBlocks_val_div (ι := Fin (n + 1)) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J dvd_rfl)
  have hT₁a := isTorusBlocks_val_div (ι := Fin (n + 1)) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J (dvd_mul_left ℓ₁ L))
  have hdiv : ∀ a : ℕ, a / (L * ℓ₁) = a / ℓ₁ / L := fun a ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  have hL₁a : blockMean (s := s) (fun v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
      SignedPerm (Fin (n + 1)) ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 *
        blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) 1 =
      blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 := by
    have e : (fun v : (Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1)) ↦
        fun ν ↦ (v.1 ν).val / (L * ℓ₁)) = (fun j : Fin (n + 1) → ℕ ↦ fun ν ↦ j ν / L) ∘
          (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) := by
      funext v ν
      exact hdiv _
    rw [e]
    exact blockMean_one_comp_mul_blockMean_one _ _
  have hlocA : ∀ k, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁ Mm J sc k u Γ φ₁' φL c) ∧
      (weightedRowNorm ω' (chartBlockedChamberDirac γ w ρ L ℓ₁ Mm J sc k u Γ φ₁' φL c)⁻¹ :
        ℝ) ≤ 2 * (C * ℓ₁) := fun k ↦
    isUnit_and_weightedRowNorm_inv_chartBlockedChamberDirac_le γ w ρ hβt hβ₁t Mm Γ c ω'
      (by positivity) (fun v ψ₁ ψL hv hψ₁ hψL ↦
        (weightedRowNorm_blockedChamberDirac_inv_le_of_zeroRowBound γ w ρ hγ hγγ hw hρ hw0 L hb hκ
          hϑ.le hC (chartSide (L * ℓ₁) J) (ZMod.torusCast _) (ZMod.torusCast_single _) ℓ₁
          (fun y ν ↦ (y ν).val / (L * ℓ₁))
          (fun x ↦ hTa.exists_photonCube hLℓ0 (ZMod.torusCast_single _) x)
          (fun y ν ↦ (y ν).val / ℓ₁) (fun _ _ h' ↦ hTa.nest hT₁a h') 1 hL₁a Γ hΓ hΓΓ c hdisk
          hfine hcoarse m hm0 hF₀ v ψ₁ ψL hδ hv (fun x ↦ by simpa using hψ₁ x) hψL
          hsmall).imp_right And.left)
      (δφ := ℓ₁ * δ) hδ hNK hdvd hJ₁ hJ₂ hE u φ₁' φ₁ φL hL₁ (g k)
      (fun x μ hx ↦ by rw [← hpe]; exact hu k x μ hx) (hφ₁ k) (hφL k)
  have hG : ∀ k, (weightedRowNorm ω (Sk k) : ℝ) ≤ 2 * (C * ℓ₁) := fun k ↦ by
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_chartInverse_le (ω' := ω')
      (cornerChart (L * ℓ₁) J sc k) _ ?_)).trans ?_
    · intro x y a a' hx hy
      obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
      obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hy
      rw [hωdef, hω'def, ← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (torusDist_chartSite_le (ZMod.torusCast_single N) hxW hyW)
        hϑℓ
    · rw [← nonsing_inv_eq_ringInverse]
      exact (hlocA k).2
  -- the commutators
  have hcK : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
    have hb' : 0 ≤ b / ℓ₁ := by positivity
    have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
      (hdisk a).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
    by_cases h0 : ‖c a‖ = 0
    · rw [h0]
      exact hb'
    · exact le_of_mul_le_mul_right (by rwa [sq] at h')
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ Real.exp (ϑ * (n + 1) * L) := by
    intro a a' hβa
    have hd := torusDist_le_of_block_eq hp hβ hβa
    rw [hωdef, coe_expWeight, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 a'.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * (n + 1) * L := by
          push_cast
          field_simp
  have hcomm : ∀ k, (weightedRowNorm ω ⁅h k, F⁆ : ℝ) ≤ CC / sc := fun k ↦ by
    have hf₁ : ∀ x y : Fin (n + 1) → ZMod N, torusDist x y ≤ 1 →
        |cosCubePartition sc k x - cosCubePartition sc k y| ≤ Real.pi / sc := fun x y hxy ↦
      (abs_cosCubePartition_sub_le sc k x y).trans (by
        rw [← torusDist_eq_sum_circleDist]
        calc Real.pi / sc * torusDist x y ≤ Real.pi / sc * 1 :=
              mul_le_mul_of_nonneg_left hxy (by positivity)
          _ = _ := mul_one _)
    have hfR : ∀ x y : Fin (n + 1) → ZMod N, β x = β y →
        |cosCubePartition sc k x - cosCubePartition sc k y| ≤
          Real.pi / sc * (((n : ℝ) + 1) * L * ℓ₁) := fun x y hxy ↦
      (abs_cosCubePartition_sub_le sc k x y).trans (by
        rw [← torusDist_eq_sum_circleDist]
        refine mul_le_mul_of_nonneg_left ((torusDist_le_of_block_eq hp hβ hxy).trans
          (le_of_eq ?_)) (by positivity)
        push_cast
        ring)
    refine (coe_weightedRowNorm_lie_blockedChamberDirac_le hp hγ hγγ w ρ Mm hϑℓ hnest hΓ hΓΓ u
      φ₁' φL c (cosCubePartition sc k) (by positivity) (by positivity) (Real.exp_pos _).le hf₁
      hfR hωK).trans ?_
    exact lie_bound_arith (E := Real.exp (ϑ / ℓ₁)) (X := Fintype.card s * cw)
      (lam₁ := Real.pi / sc) (R := ((n : ℝ) + 1) * L) (K := K') hℓ₁1 hscR (by positivity) hK'
      (by positivity) hcK rfl (Real.exp_le_exp.2 (div_le_self hϑ.le hℓ₁1))
  -- the partition of unity
  have hpart : ∑ k, h k * h k = 1 := by
    ext a b
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [hhdef, cutoffMatrix, diagonal_mul_diagonal, diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      rw [← Complex.ofReal_one, ← sum_cosCubePartition_sq_eq_one hNK hsc0 hK b.1.1]
      push_cast
      simp [sq]
    · simp [hab]
  -- the local identities (FBM1 (local-right-identity))
  have hlocid : ∀ k, h k * F * Sk k * h k = h k * h k := fun k ↦
    cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal (cornerChart (L * ℓ₁) J sc k) (hlocA k).1
      fun a ha ↦ exists_cornerChart_row_eq γ w ρ hp hβt hβ₁t Mm hNK (by omega) (R := 0) hwin0 u Γ
        φ₁' φL c ha
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        ZMod.torusSupDist a.1.1 y ≤ L * ℓ₁ → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hy μ
  have hNₚ : ∀ x, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
      (h k * Sk k * h k) x y = 0 := fun x ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount x
    refine ⟨S, hS, fun k hk y ↦ ?_⟩
    have h0 := hS0 k hk x.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
    simp [hhdef, cutoffMatrix, mul_diagonal, diagonal_mul, h0]
  have hsupp : ∀ x e, F x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁ := fun x e hxe ↦
    torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ Mm u hLℓ hβ hnest Γ φ₁' φL c hxe
  have hNₜ : ∀ x, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
      (⁅h k, F⁆ * Sk k * h k) x y = 0 := fun x ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount x
    refine ⟨S, hS, fun k hk y ↦ ?_⟩
    have hz : ∀ e, ⁅h k, F⁆ x e = 0 := fun e ↦ by
      simp only [hhdef, cutoffMatrix]
      rw [lie_diagonal_apply]
      by_cases hxe : F x e = 0
      · simp [hxe]
      · rw [hS0 k hk x.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _),
          hS0 k hk e.1.1 (hsupp x e hxe)]
        simp
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_eq_zero fun e _ ↦ by rw [hz e, zero_mul]
  -- the norms
  have hh1 : ∀ k, weightedRowNorm ω (h k) ≤ 1 := fun k ↦
    weightedRowNorm_diagonal_le_one (fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cosCubePartition_nonneg _ _ _)]
      exact cosCubePartition_le_one _ _ _) hωd
  have hsand : ∀ (k : Fin (n + 1) → ZMod K) (X : Matrix
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ),
      weightedRowNorm ω (X * Sk k * h k) ≤
        weightedRowNorm ω X * weightedRowNorm ω (Sk k) := fun k X ↦
    (weightedRowNorm_mul_le hωm _ _).trans ((mul_le_mul_of_nonneg_left (hh1 k) zero_le).trans
      (by rw [mul_one]; exact weightedRowNorm_mul_le hωm _ _))
  have hc : ∀ k, weightedRowNorm ω (h k * Sk k * h k) ≤
      (2 * (C * ℓ₁)).toNNReal := fun k ↦ by
    refine (hsand k (h k)).trans ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity), NNReal.coe_mul]
    exact (mul_le_of_le_one_left (NNReal.coe_nonneg _) (hh1 k)).trans (hG k)
  have hε : ∀ k, weightedRowNorm ω (⁅h k, F⁆ * Sk k * h k) ≤
      (CC / sc * (2 * (C * ℓ₁))).toNNReal := fun k ↦ by
    refine (hsand k ⁅h k, F⁆).trans ?_
    rw [Real.le_toNNReal_iff_coe_le (by positivity), NNReal.coe_mul]
    exact mul_le_mul (hcomm k) (hG k) (NNReal.coe_nonneg _) (by positivity)
  refine ⟨fun k ↦ ⟨(hlocA k).1, by rw [← nonsing_inv_eq_ringInverse]; exact (hlocA k).2,
    hG k⟩, hcomm, mul_sum_eq_one_sub hpart hlocid, ?_, ?_⟩
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_sum_map_norm_le_of_card_le hNₚ hc)).trans
      (le_of_eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_sum_map_norm_le_of_card_le hNₜ hε)).trans
      (le_of_eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl

end ParametrixInput

section HolderParametrixInput

universe uQ

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The Hölder parametrix of the blocked inverse from given chart zero-field bounds** (S3(b): the
input form of `exists_holderParametrix_blockedChamberDirac`; reduction of FBM1 Proposition 3.3, the
local part of the Hölder bound, three dimensions, with eq:zero-row-bounds, QED3.tex 31a47c5
l.7155–7157, as INPUT at the auxiliary chart torus; NOT the source statement: the carrier's
`ℓ¹`-weighted pair-row norm and its `C_V(ϑ)`, `C_C(ϑ)` in place of `N_γ` and the printed
constants, Divergences DEF-W111-SCALE (13)). For every rate `ϑ > 0` and constant `C ≥ 0`: if the
zero-field operator `F_aux,0` of the auxiliary torus of side `chartSide (L ℓ₁) J`,
`J = ⌊3 (s_c / (L ℓ₁)) / 2⌋` (the translation map `torusCast`, the cornered blocks `⌊x_ν / ℓ₁⌋`,
`⌊x_ν / (L ℓ₁)⌋`, unit phases; it does not depend on the chart `k`) has `N(F_aux,0⁻¹) ≤ C ℓ₁` and
`N(δ_{α,1} F_aux,0⁻¹) ≤ C ℓ₁` along every family of short pairs, and
`C_V(ϑ) δ C ℓ₁ ≤ 1/2` at `C_V(ϑ) = e^ϑ |s| c_w + 4 b ((1 + |s|)/2) 4 e^{3ϑL}`,
`c_w = |w₃|/2 (|ρ| + 1)`, then every conclusion of `exists_holderParametrix_blockedChamberDirac`
holds at this `ϑ`, at `e^{3ϑ} C` in place of `C`, and at the explicit commutator constant
`C_C(ϑ) = π (e^ϑ |s| c_w + 4 b · 3 L ((1 + |s|)/2) 2 e^{3ϑL})`. The parametrix is
`parametrix_blockedChamberDirac_of_zeroRowBound`; the chart Hölder bound is
`weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_zeroRowBounds` at the
auxiliary torus, `(2 + 2 θ e^{3ϑ}) C ℓ₁ ≤ (2 + 2 θ) e^{3ϑ} C ℓ₁`. The hypotheses `0 ≤ α` and
`m ≤ 1/ℓ₁` of the existential form are not needed and are dropped. -/
theorem holderParametrix_blockedChamberDirac_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα1 : α ≤ 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {C : ℝ} (hC : 0 ≤ C) :
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹) : ℝ) ≤ C * ℓ₁) →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ * (C * ℓ₁) ≤
          1 / 2 →
      ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin 3 → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let wt := expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)
      let wt' := expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)
      let HQ := Matrix.holderQuotient (s := s) fst snd
        (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U
      F * ∑ k, cutoffMatrix sc k * G k * cutoffMatrix sc k =
          1 - ∑ k, ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k ∧
        (weightedRowNorm wt (∑ k, (cutoffMatrix sc k * G k * cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
          2 ^ (2 + 1) * (2 * (Real.exp (3 * ϑ) * C * ℓ₁)) ∧
        (weightedRowNorm wt (∑ k, (⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k *
          cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤ 2 ^ (2 + 1) *
            (Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
              4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 *
                (2 * Real.exp (3 * ϑ * L)))))) / sc * (2 * (Real.exp (3 * ϑ) * C * ℓ₁))) ∧
        (weightedRowNorm wt' (∑ k : Fin 3 → ZMod K, (HQ * (cutoffMatrix sc k * G k *
          cutoffMatrix sc k)).map (‖·‖)) : ℝ) ≤
            8 * ((2 + 2 * θ + 3 * Real.pi) * (Real.exp (3 * ϑ) * C * ℓ₁)) ∧
        (∀ k, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) ∧
          (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)) (Ring.inverse
              (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2)
                sc k u Γ φ₁' φL c)) : ℝ) ≤ 2 * (Real.exp (3 * ϑ) * C * ℓ₁) ∧
          (weightedRowNorm wt (G k) : ℝ) ≤ 2 * (Real.exp (3 * ϑ) * C * ℓ₁)) ∧
        (∀ k : Fin 3 → ZMod K,
          (weightedRowNorm wt ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ : ℝ) ≤
            Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
              4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 *
                (2 * Real.exp (3 * ϑ * L)))))) / sc) ∧
        ∀ (k : Fin 3 → ZMod K)
          (Y : Matrix (((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s)
            (((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin 3)) × s) ℂ),
          (weightedRowNorm wt' (HQ * (cutoffMatrix sc k *
            ((cornerChart (s := s) (N := N) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k).symm.toMatrix *
              (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
                (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) * Y) *
              (cornerChart (s := s) (N := N) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k).toMatrix))) :
              ℝ) ≤
            (2 + 2 * θ + 3 * Real.pi) * (Real.exp (3 * ϑ) * C * ℓ₁) * weightedRowNorm
              (expWeight (ϑ / ℓ₁)
              (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
                SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)) Y := by
  have e1 : w (Fin.last (2 + 1)) = w 3 := rfl
  have e2 : Real.exp (ϑ * (((2 : ℕ) : ℝ) + 1) * L) = Real.exp (3 * ϑ * L) := by
    congr 1
    push_cast
    ring
  have e3 : (((2 : ℕ) : ℝ) + 1) = 3 := by norm_num
  have hEH : 1 ≤ Real.exp (3 * ϑ) := Real.one_le_exp (by positivity)
  have hCC' : C ≤ Real.exp (3 * ϑ) * C := le_mul_of_one_le_left hC hEH
  intro B B₁ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 sc K _
    hNK hdvd hodd hN3 hsc hF₀ hH₀ u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q _ fst snd hshort U θ hU F₀
    G₀ wt₀ wt₀' HQ₀
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  obtain ⟨hloc, hcomm, hAS, hP, hT⟩ := parametrix_blockedChamberDirac_of_zeroRowBound (n := 2)
    γ w ρ hγ hγγ hw hρ hw0 L hb hκ hϑ hC N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 sc K hNK hdvd hodd hN3 hsc hF₀ u φ₁' φL g δ hδ hu hφ₁ hφL
    (by rw [e1, e2]; exact hsmall)
  rw [e1, e2, e3] at hcomm hT
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hsc4 : 4 * (ℓ₁ : ℝ) ≤ sc := by
    have := Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L)
    exact_mod_cast (by omega : 4 * ℓ₁ ≤ sc)
  have hscℓ : 2 * (ℓ₁ : ℝ) ≤ sc := by linarith
  have hdist0 : ∀ x y : Fin 3 → ZMod N, 0 ≤ torusDist x y := fun x y ↦
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  -- the weights
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hω'def
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  -- the notation of the walk expansion
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set G := fun k : Fin 3 → ZMod K ↦ blockedLocalInverse γ w ρ
    L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
    with hGdef
  set Dq := fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (ℓ₁ : ℝ)) ^ α
    with hDqdef
  -- the walk bounds in the common weight
  have hrowzero : ∀ (k : Fin 3 → ZMod K) (a b : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s),
      cosCubePartition sc k a.1.1 = 0 → (cutoffMatrix (s := s) (N := N) sc k * G k *
        cutoffMatrix (s := s) (N := N) sc k) a b = 0 :=
    fun k a b ha ↦ by
      rw [Matrix.mul_assoc, cutoffMatrix, diagonal_mul, ha, Complex.ofReal_zero, zero_mul]
  -- the first factors
  set θh : ℝ≥0 := ((((2 : ℕ) : ℝ) + 1) * Real.pi * ℓ₁ / sc).toNNReal with hθhdef
  have hθh : (θh : ℝ) = (((2 : ℕ) : ℝ) + 1) * Real.pi * ℓ₁ / sc :=
    Real.coe_toNNReal _ (by positivity)
  set DH : ℝ := (2 + 2 * θ * Real.exp (3 * ϑ)) * (C * ℓ₁) with hDHdef
  -- the auxiliary tori
  have hpe : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have has : L * ℓ₁ ≤ sc := by omega
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  obtain ⟨hJ₁, hJ₂⟩ := chartBounds_three_mul_div_two hdvd hodd
  have hEq := two_mul_mul_three_mul_div_two_add_one hdvd hodd
  have hwin0 := window_three_mul_div_two hdvd hodd (R := 0) (by omega)
  -- FBM1's window, as a variable (no unfolding below)
  generalize hJw : 3 * (sc / (L * ℓ₁)) / 2 = J at hloc hJ₁ hJ₂ hEq hwin0 hF₀ hH₀ ⊢
  have hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N := hEq.trans_le hN3
  have hJs : sc ≤ L * ℓ₁ * J := by
    have e := hEq
    rw [show L * ℓ₁ * (J + 1) = L * ℓ₁ * J + L * ℓ₁ by ring] at e
    generalize L * ℓ₁ * J = X at e ⊢
    omega
  have hGJ : ∀ k, G k = chartInverse (cornerChart (L * ℓ₁) J sc k)
      (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) :=
    fun k ↦ by subst hJw; rfl
  have hN : chartWidth (L * ℓ₁) J ≤ N := by have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hTa := isTorusBlocks_val_div (ι := Fin 3) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J dvd_rfl)
  have hT₁a := isTorusBlocks_val_div (ι := Fin 3) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J (dvd_mul_left ℓ₁ L))
  have hdiv : ∀ a : ℕ, a / (L * ℓ₁) = a / ℓ₁ / L := fun a ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  have hL₁a : blockMean (s := s) (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁) J)) ×
      SignedPerm (Fin 3) ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 *
        blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) 1 =
      blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 := by
    have e : (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3) ↦
        fun ν ↦ (v.1 ν).val / (L * ℓ₁)) = (fun j : Fin 3 → ℕ ↦ fun ν ↦ j ν / L) ∘
          (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) := by
      funext v ν
      exact hdiv _
    rw [e]
    exact blockMean_one_comp_mul_blockMean_one _ _
  set ωA := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) ×
    SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωAdef
  have hBinv : ∀ k : Fin 3 → ZMod K, (weightedRowNorm ωA (Ring.inverse
      (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c)) : ℝ) ≤
        2 * (C * ℓ₁) := fun k ↦ (hloc k).2.1
  have hfirstY : ∀ (k : Fin 3 → ZMod K)
      (Y : Matrix (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s) ℂ),
      (weightedRowNorm ω' (Matrix.holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix sc k * ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix *
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁'
            φL c) * Y) * (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix))) : ℝ) ≤
        (DH + θh * (2 * (C * ℓ₁))) * weightedRowNorm ωA Y := by
    intro k Y
    rw [hθh]
    refine weightedRowNorm_holderQuotient_mul_cutoffMatrix_chart_le hNK
      (by have := Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L); omega) hE hJs
      (by have := Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L); omega) (by omega)
      hϑ.le hα1 k fst snd hshort U θ (g k) (hU k) _ (hBinv k)
      (fun Q' _ fst' snd' U' hshort' hU' ↦ ?_) Y
    -- the Hölder quotient of the local inverse, along the chart
    rcases isEmpty_or_nonempty s with hs | hs
    · refine le_trans (le_of_eq ?_) (show (0 : ℝ) ≤ DH by rw [hDHdef]; positivity)
      exact NNReal.coe_eq_zero.2
        (le_antisymm (weightedRowNorm_le_iff.2 fun i ↦ isEmptyElim i.2) zero_le)
    obtain ⟨hu', ⟨c₁, hφ₁'⟩, ⟨cL, hφL'⟩⟩ := chartData_near_gauge hβt hβ₁t hδ hNK hdvd hJ₁ hJ₂ hE u
      φ₁' φ₁ φL hL₁ (g k) (fun x μ hx ↦ by rw [← hpe]; exact hu k x μ hx) (hφ₁ k) (hφL k)
    rw [← nonsing_inv_eq_ringInverse, chartBlockedChamberDirac_eq_localBlockedChamberDirac γ w ρ
      _ u Γ φ₁' φL c (fun y ↦ g k (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k
        (chartFold (L * ℓ₁) J y)))]
    refine weightedRowNorm_holderQuotient_mul_inv_localBlockedChamberDirac_le
      (ZMod.torusCast _) γ w ρ (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁))
      (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) (m + ρ / 2 * ∑ i, w i) Γ 1 c fst' snd' _ _
      (θ := θ) (fun v ψ₁ ψL hv hψ₁ hψL U'' hU'' ↦ ?_) hδ ((norm_nonneg _).trans (hφL' (0, 1)))
      (fun _ ↦ True)
      (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u)
      (fun v ↦ φ₁' (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
        v.2))
      (fun v ↦ φL (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
        v.2))
      _ (fun x μ _ ↦ hu' _) ⟨c₁, fun v _ ↦ hφ₁' v⟩ ⟨cL, fun v _ ↦ hφL' v⟩ U' hU'
    exact (weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_zeroRowBounds γ w ρ
      hγ hγγ hw hρ hw0 L hb hκ hϑ.le hC (chartSide (L * ℓ₁) J) (ZMod.torusCast _)
      (ZMod.torusCast_single _) ℓ₁ (fun y ν ↦ (y ν).val / (L * ℓ₁))
      (fun x ↦ hTa.exists_photonCube hLℓ0 (ZMod.torusCast_single _) x)
      (fun y ν ↦ (y ν).val / ℓ₁) (fun _ _ h' ↦ hTa.nest hT₁a h') 1 hL₁a Γ hΓ hΓΓ c hdisk hfine
      hcoarse m hm0 hF₀ hH₀ v ψ₁ ψL hδ hv hψ₁ hψL hsmall).2.2 Q' fst' snd' hshort' U'' θ hU''
  have hε0 : 0 ≤ DH + θh * (2 * (C * ℓ₁)) := by rw [hDHdef]; positivity
  have hfirst : ∀ k, (weightedRowNorm ω' (Matrix.holderQuotient (s := s) fst snd Dq U *
      (cutoffMatrix sc k * G k * cutoffMatrix sc k)) : ℝ) ≤ DH + θh * (2 * (C * ℓ₁)) :=
    fun k ↦ by
      set π₀ := cornerChart (s := s) (N := N) (L * ℓ₁) J sc k with hπ₀
      have e : cutoffMatrix sc k * G k * cutoffMatrix sc k = cutoffMatrix sc k *
          (π₀.symm.toMatrix * (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁
            (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) *
              (π₀.toMatrix * cutoffMatrix sc k * π₀.symm.toMatrix)) * π₀.toMatrix) := by
        simp only [hGJ, chartInverse, cutoffMatrix, Matrix.mul_assoc,
          PEquiv.toMatrix_mul_diagonal_mul_toMatrix_symm_mul_toMatrix, hπ₀]
      rw [e]
      have h1 : (weightedRowNorm ωA (π₀.toMatrix * cutoffMatrix (s := s) (N := N) sc k *
          π₀.symm.toMatrix) : ℝ) ≤ 1 := by
        have hωAd : ∀ i, ωA i i ≤ 1 := fun i ↦ by
          rw [← NNReal.coe_le_coe, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero,
            NNReal.coe_one]
        rw [cutoffMatrix, PEquiv.toMatrix_mul_diagonal_mul_toMatrix_symm]
        refine NNReal.coe_le_one.2 (weightedRowNorm_diagonal_le_one (fun x ↦ ?_) hωAd)
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        rcases hx : π₀ x with - | a
        · simp [PEquiv.toMatrix_apply, hx]
        · rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [PEquiv.toMatrix_apply, hx, Ne.symm hb])
            (by simp)]
          simp only [PEquiv.toMatrix_apply, hx, Option.mem_def, ↓reduceIte, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (cosCubePartition_nonneg _ _ _)]
          exact cosCubePartition_le_one _ _ _
      exact (hfirstY k _).trans ((mul_le_mul_of_nonneg_left h1 hε0).trans_eq (mul_one _))
  -- at most `2³` first factors meet a row
  have hcard : ∀ i : Q × s, ∃ S : Finset (Fin 3 → ZMod K), S.card ≤ 2 ^ (2 + 1) ∧ ∀ k ∉ S,
      ∀ j, (Matrix.holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix (s := s) (N := N) sc k * G k * cutoffMatrix (s := s) (N := N) sc k)) i j =
          0 := fun i ↦ by
    obtain ⟨S, hS, hzero⟩ := exists_card_le_cosCubePartition_eq_zero hNK (by exact_mod_cast hsc0)
      hK (fst i.1).1 hsc4
    refine ⟨S, by simpa using hS, fun k hk j ↦ ?_⟩
    have h1 := hzero k hk (fst i.1).1 fun μ ↦ by simp [circleDist, ZMod.valMinAbs_zero]
    have h2 := hzero k hk (snd i.1).1 fun μ ↦ by
      exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist (fst i.1).1 (snd i.1).1 μ).trans
        (hshort i.1)
    rw [holderQuotient_mul_apply, hrowzero k (snd i.1, i.2) j h2,
      hrowzero k (fst i.1, i.2) j h1]
    simp
  have hεk : ∀ k, weightedRowNorm ω' (Matrix.holderQuotient (s := s) fst snd Dq U *
      (cutoffMatrix sc k * G k * cutoffMatrix sc k)) ≤ (DH + θh * (2 * (C * ℓ₁))).toNNReal :=
    fun k ↦ (Real.le_toNNReal_iff_coe_le hε0).2 (hfirst k)
  have hD := weightedRowNorm_sum_map_norm_le_of_card_le hcard hεk
  have hθh1 : (θh : ℝ) * (2 * (C * ℓ₁)) ≤ 3 * Real.pi * (Real.exp (3 * ϑ) * C * ℓ₁) := by
    rw [hθh, Nat.cast_ofNat]
    calc (2 + 1) * Real.pi * ℓ₁ / sc * (2 * (C * ℓ₁)) =
          3 * Real.pi * (2 * ℓ₁ / sc) * (C * ℓ₁) := by ring
      _ ≤ 3 * Real.pi * 1 * (Real.exp (3 * ϑ) * C * ℓ₁) := by
          have h21 : 2 * (ℓ₁ : ℝ) / sc ≤ 1 := by rw [div_le_one hsc0]; exact hscℓ
          exact mul_le_mul (mul_le_mul_of_nonneg_left h21 (by positivity))
            (mul_le_mul_of_nonneg_right hCC' hℓ₁0.le) (by positivity) (by positivity)
      _ = 3 * Real.pi * (Real.exp (3 * ϑ) * C * ℓ₁) := by ring
  have hC2 : 2 * (C * ℓ₁) ≤ 2 * (Real.exp (3 * ϑ) * C * ℓ₁) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCC' hℓ₁0.le) zero_le_two
  have hDH : DH ≤ (2 + 2 * θ) * (Real.exp (3 * ϑ) * C * ℓ₁) := by
    rw [hDHdef]
    calc (2 + 2 * θ * Real.exp (3 * ϑ)) * (C * ℓ₁) =
          2 * (C * ℓ₁) + 2 * θ * (Real.exp (3 * ϑ) * C * ℓ₁) := by ring
      _ ≤ 2 * (Real.exp (3 * ϑ) * C * ℓ₁) + 2 * θ * (Real.exp (3 * ϑ) * C * ℓ₁) :=
          add_le_add hC2 le_rfl
      _ = (2 + 2 * θ) * (Real.exp (3 * ϑ) * C * ℓ₁) := by ring
  have hC8 : (2 : ℝ) ^ (2 + 1) * (2 * (C * ℓ₁)) ≤
      2 ^ (2 + 1) * (2 * (Real.exp (3 * ϑ) * C * ℓ₁)) :=
    mul_le_mul_of_nonneg_left hC2 (by positivity)
  refine ⟨hAS, hP.trans hC8, hT.trans ?_, ?_,
    fun k ↦ ⟨(hloc k).1, (hloc k).2.1.trans hC2, (hloc k).2.2.trans hC2⟩,
    hcomm, fun k Y ↦ (hfirstY k Y).trans
      (mul_le_mul_of_nonneg_right ((add_le_add hDH hθh1).trans_eq (by ring))
        (NNReal.coe_nonneg _))⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC2 (by positivity))
      (by positivity)
  refine (NNReal.coe_le_coe.2 hD).trans ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hε0]
  push_cast
  calc _ ≤ (8 : ℝ) * ((2 + 2 * θ) * (Real.exp (3 * ϑ) * C * ℓ₁) +
          3 * Real.pi * (Real.exp (3 * ϑ) * C * ℓ₁)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDH hθh1) (by norm_num)
    _ = 8 * ((2 + 2 * θ + 3 * Real.pi) * (Real.exp (3 * ϑ) * C * ℓ₁)) := by ring

/-- **Reduction of FBM1 Proposition 3.3, the Hölder bound, from given chart zero-field bounds**
(S3(c): the input form of
`exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk`;
`N_γ(δ_{α,A} S_y(A)) ≤ 304 a'`, QED3.tex 31a47c5 `prop:walk-propagator-bounds`, with
eq:zero-row-bounds l.7155–7157 as INPUT at the auxiliary chart torus; NOT the source statement:
the carrier's `ℓ¹`-weighted pair-row norm, `C_V(ϑ)`, `C_C(ϑ)` and `16 (2 + 2 θ + 3 π)` in place of
`N_γ`, the printed constants and `304`, Divergences DEF-W111-SCALE (13)). Under the hypotheses of
`holderParametrix_blockedChamberDirac_of_zeroRowBounds` and the walk smallness
`2⁵ C_C(ϑ) e^{3ϑ} C ℓ₁ ≤ s`, the Hölder quotient of the blocked inverse has row norm at most
`16 (2 + 2 θ + 3 π) e^{3ϑ} C ℓ₁`: only the first factor of a walk meets the quotient
(`Matrix.hasSum_mul_walkProd_and_weightedRowNorm_le`). Nothing is existential. -/
theorem weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα1 : α ≤ 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {C : ℝ} (hC : 0 ≤ C) :
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹) : ℝ) ≤ C * ℓ₁) →
      (2 : ℝ) ^ (2 + 3) * (Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 *
          (2 * Real.exp (3 * ϑ * L))))))) * (Real.exp (3 * ϑ) * C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ * (C * ℓ₁) ≤
          1 / 2 →
      ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        16 * (2 + 2 * θ + 3 * Real.pi) * (Real.exp (3 * ϑ) * C * ℓ₁) := by
  intro B B₁ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 sc K _
    hNK hdvd hodd hN3 hsc hF₀ hH₀ hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q _ fst snd hshort U θ hU
  obtain ⟨hAS, hP, hT, hD, -⟩ := holderParametrix_blockedChamberDirac_of_zeroRowBounds γ w ρ hγ
    hγγ hw hρ hw0 L hb hκ hα1 hϑ hC N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse
    m hm0 sc K hNK hdvd hodd hN3 hsc hF₀ hH₀ u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort U
    θ hU
  have hCC : 0 ≤ Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) := by
    positivity
  have hC' : 0 ≤ Real.exp (3 * ϑ) * C := by positivity
  set CC := Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) with hCCdef
  set C' := Real.exp (3 * ϑ) * C with hC'def
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (a : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst a.1).1 x'.1.1) with hω'def
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  set qq : ℝ := 2 ^ (2 + 1) * (CC / sc * (2 * (C' * ℓ₁))) with hqqdef
  have hqq0 : 0 ≤ qq := by positivity
  have hqq : qq ≤ 1 / 2 := by
    rw [hqqdef, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hsc0]
    calc (2 : ℝ) ^ (2 + 1) * (CC * (2 * (C' * ℓ₁))) = 1 / 2 * (2 ^ (2 + 3) * CC * (C' * ℓ₁)) := by
          ring
      _ ≤ 1 / 2 * (sc : ℝ) := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hqq1 : qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  have hD0 : 0 ≤ 8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C' * ℓ₁)) := by positivity
  obtain ⟨-, hN⟩ := hasSum_mul_walkProd_and_weightedRowNorm_le hω0 hωm hAS
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hP) ((Real.le_toNNReal_iff_coe_le hqq0).2 hT)
    hqq1 hω'0 hω'm _ ((Real.le_toNNReal_iff_coe_le hD0).2 hD)
  rw [← nonsing_inv_eq_ringInverse] at hN
  refine (NNReal.coe_le_coe.2 hN).trans ?_
  rw [NNReal.coe_div, NNReal.coe_sub hqq1.le, Real.coe_toNNReal _ hqq0, Real.coe_toNNReal _ hD0,
    NNReal.coe_one, div_le_iff₀ (by linarith only [hqq])]
  calc 8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C' * ℓ₁)) =
        16 * (2 + 2 * θ + 3 * Real.pi) * (C' * ℓ₁) * (1 / 2) := by ring
    _ ≤ 16 * (2 + 2 * θ + 3 * Real.pi) * (C' * ℓ₁) * (1 - qq) :=
        mul_le_mul_of_nonneg_left (by linarith only [hqq]) (by positivity)

/-- **Reduction of FBM1 Proposition 4.1, the Hölder bound of the weakened family, from given chart
zero-field bounds** (S3(c): the input form of
`exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le`;
`N_γ(δ_{α,A} S_y(s, A)) ≤ 304 a' M^{27 α₀}`, QED3.tex 31a47c5
`prop:weakened-polymer-propagators`, with eq:zero-row-bounds l.7155–7157 as INPUT at the auxiliary
chart torus; NOT the source statement: the carrier's `ℓ¹`-weighted pair-row norm, `C_V(ϑ)`,
`C_C(ϑ)` and `16 r^{K_c} (2 + 2 θ + 3 π)` in place of `N_γ`, the printed constants and
`304 M^{27 α₀}`, Divergences DEF-W111-SCALE (13)). Under the hypotheses of
`holderParametrix_blockedChamberDirac_of_zeroRowBounds`, polymer supports of at most `K_c` cubes
per corner, `r ≥ 1` with `2⁵ C_C(ϑ) e^{3ϑ} C ℓ₁ r^{K_c} ≤ s` and `|s_□| ≤ r`,
`N(δ_U S(s)) ≤ 16 r^{K_c} (2 + 2 θ + 3 π) e^{3ϑ} C ℓ₁` (`Matrix.mul_weakenedSum`,
`Matrix.mul_polymerKernel`, `Matrix.weightedRowNorm_weakenedSum_polymerKernel_le`). Nothing is
existential. -/
theorem weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα1 : α ≤ 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {C : ℝ} (hC : 0 ≤ C) :
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹) : ℝ) ≤ C * ℓ₁) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (2 + 3) * (Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 *
          (2 * Real.exp (3 * ϑ * L))))))) * (Real.exp (3 * ϑ) * C * ℓ₁) *
        r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ * (C * ℓ₁) ≤
          1 / 2 →
      ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin 3 → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let wt' := expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)
      let HQ := Matrix.holderQuotient (s := s) fst snd
        (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U
      (weightedRowNorm wt' (HQ * weakenedSum (polymerKernel
          (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
          1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k)) t) : ℝ) ≤
        16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (Real.exp (3 * ϑ) * C * ℓ₁) := by
  intro B B₁ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 sc K _
    hNK hdvd hodd hN3 hsc hF₀ hH₀ κ' _ _ X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q _
    fst snd hshort U θ hU t ht F G wt' HQ
  obtain ⟨hAS, hP, hT, hD, -⟩ := holderParametrix_blockedChamberDirac_of_zeroRowBounds γ w ρ hγ
    hγγ hw hρ hw0 L hb hκ hα1 hϑ hC N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse
    m hm0 sc K hNK hdvd hodd hN3 hsc hF₀ hH₀ u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort U
    θ hU
  have hCC : 0 ≤ Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) := by
    positivity
  have hC' : 0 ≤ Real.exp (3 * ϑ) * C := by positivity
  set CC := Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) with hCCdef
  set C' := Real.exp (3 * ϑ) * C with hC'def
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'0 : ∀ i j, wt' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, wt' q c ≤ wt' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set qq : ℝ := 2 ^ (2 + 1) * (CC / sc * (2 * (C' * ℓ₁))) with hqqdef
  have hqq0 : 0 ≤ qq := by positivity
  have hρq : r ^ Kc * qq ≤ 1 / 2 := by
    rw [hqqdef, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_assoc', div_le_iff₀ hsc0]
    calc r ^ Kc * ((2 : ℝ) ^ (2 + 1) * (CC * (2 * (C' * ℓ₁)))) =
          1 / 2 * (2 ^ (2 + 3) * CC * (C' * ℓ₁) * r ^ Kc) := by ring
      _ ≤ 1 / 2 * (sc : ℝ) := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hqq : qq ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hqq0 hrK) hρq
  have hqq1 : qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  have hP1 := (show (weightedRowNorm ω (∑ k, ((1 : Matrix _ _ ℂ) * (cutoffMatrix sc k * G k *
      cutoffMatrix sc k)).map (‖·‖)) : ℝ) ≤ 2 ^ (2 + 1) * (2 * (C' * ℓ₁)) by
    simpa only [Matrix.one_mul] using hP)
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP1
  have hT' := (Real.le_toNNReal_iff_coe_le hqq0).2 hT
  have hD0 : 0 ≤ 8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C' * ℓ₁)) := by positivity
  have hD' := (Real.le_toNNReal_iff_coe_le hD0).2 hD
  have hsupp : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hr' : 1 ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    exact hr
  have hpq : r.toNNReal ^ Kc * qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  rw [mul_weakenedSum]
  have hN := weightedRowNorm_weakenedSum_polymerKernel_le hω'0 hω'm hsupp HQ _ _ hD' hT' hr'
    hpq (s := t) fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by linarith)]
      exact ht a
  refine le_trans (le_of_eq (congrArg (fun A ↦ (weightedRowNorm wt' (weakenedSum A t) : ℝ))
    (funext fun Z ↦ (mul_polymerKernel hω0 hωm _ 1 _ _ hP' hT' hqq1 HQ Z).trans
      (congrArg (fun D ↦ polymerKernel _ D _ _ Z) (Matrix.mul_one HQ)))))
    ((NNReal.coe_le_coe.2 hN).trans ?_)
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpq.le, NNReal.coe_pow, NNReal.coe_mul,
    NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hD0,
    Real.coe_toNNReal _ hqq0, NNReal.coe_one, div_le_iff₀ (by linarith only [hρq])]
  calc r ^ Kc * (8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C' * ℓ₁))) =
        16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C' * ℓ₁) * (1 / 2) := by ring
    _ ≤ 16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C' * ℓ₁) * (1 - r ^ Kc * qq) :=
        mul_le_mul_of_nonneg_left (by linarith only [hρq]) (by positivity)

/-- **Reduction of FBM1 Proposition 4.3, the Hölder bound of the blocked field, from given chart
zero-field bounds** (S3(c): the input form of `exists_sum_norm_holderQuotient_mul_blockedField_le`;
QED3.tex 31a47c5 `prop:coarse-local-family-bounds`, printed `δH` display l.7799–7800, with
eq:zero-row-bounds l.7155–7157 as INPUT at the auxiliary chart torus; NOT the source statement:
the carrier's `ℓ¹`-weighted pair-row norm, `C_V(ϑ)`, `C_C(ϑ)` in place of `N_γ` and the printed
constants, Divergences DEF-W111-SCALE (13)). Under the hypotheses of
`weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le_of_zeroRowBounds`, the
Hölder quotient on the short pairs has
`‖δ_U (S(s) 𝒬♯)‖_{∞ → ∞} ≤ 16 r^{K_c} (2 + 2 θ + 3 π) e^{3ϑ} C ℓ₁`: `δ_U (S(s) 𝒬♯) = (δ_U S(s)) 𝒬♯`,
and the reverse average sums the rows of `δ_U S(s)`. Nothing is existential. -/
theorem sum_norm_holderQuotient_mul_blockedField_le_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα1 : α ≤ 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {C : ℝ} (hC : 0 ≤ C) :
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1) c)⁻¹) : ℝ) ≤ C * ℓ₁) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (2 + 3) * (Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 *
          (2 * Real.exp (3 * ϑ * L))))))) * (Real.exp (3 * ϑ) * C * ℓ₁) *
        r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ * (C * ℓ₁) ≤
          1 / 2 →
      ∀ (Q : Type uQ) [Finite Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ i : Q × s,
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin 3 → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      ∑ e, ‖(Matrix.holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
        (weakenedSum (polymerKernel
          (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
          1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k)) t *
        blockLift (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) φ₁') :
        Matrix (Q × s) (B₁ × s) ℂ) i e‖ ≤
          16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (Real.exp (3 * ϑ) * C * ℓ₁) := by
  intro B B₁ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 sc K _
    hNK hdvd hodd hN3 hsc hF₀ hH₀ κ' _ _ X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q _
    fst snd hshort U θ hU t ht i
  have : Fintype Q := Fintype.ofFinite Q
  dsimp only
  have hN := weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le_of_zeroRowBounds
    γ w ρ hγ hγγ hw hρ hw0 L hb hκ hα1 hϑ hC N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 sc K hNK hdvd hodd hN3 hsc hF₀ hH₀ κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁
    hφL hsmall Q fst snd hshort U θ hU t ht
  dsimp only at hN
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hw1 : ∀ a x', 1 ≤ expWeight (ϑ / ℓ₁)
      (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
        SignedPerm (Fin 3)) × s).1.1) a x' := fun a x' ↦
    one_le_expWeight (div_nonneg hϑ.le hℓ₁0.le) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hrow : ∀ A : Matrix (Q × s) (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ℂ,
      ∑ j, ‖A i j‖ ≤ (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)) A : ℝ) := fun A ↦ by
    have h := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := A) hw1 i)
    push_cast at h
    exact h
  rw [← Matrix.mul_assoc]
  exact le_trans (le_trans (ChamberDirac.sum_norm_mul_blockLift_apply_le (s := s)
    (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) φ₁' _ i) (hrow _)) hN

end HolderParametrixInput

section ChartIdentification

open ZMod LatticeGauge EuclideanSpace

/-- **FBM1's zero-row constant at the cornered blocks, in the carrier's chart form** (S3(d), first
step; reduction of the calibration of `a'`, Divergences DEF-W111-SCALE (13); the source statement
is eq:zero-row-bounds, QED3.tex 31a47c5 l.7146–7161, encoded by `IsZeroRowConstant`): if `(γd, a')`
is a zero-row constant at the cornered translate `t = 0`, then on every torus `(ℤ/M)³` with
`M = L^k L N'`, `k ≥ 1`, at mass `0 ≤ m ≤ L^{-k}`, for `ϑ ≥ 0`, `3 ϑ ≤ γd` and FBM1's penalty
coefficients (`y ∈ ℝ` and `y = ∞`), the zero-field blocked operator with unit links, the cornered
`ℕ`-valued blocks `⌊x_ν / L^k⌋`, `⌊x_ν / L^{k+1}⌋` and unit phases has inverse and Hölder quotients
`δ_{αh,1}` (on every family of pairs at sup distance at most `L^k`) of row norm at most
`2 e^{3ϑ} a' L^k`: `IsZeroRowConstant.weightedRowNorm_blockedChamberDirac_inv_le` at `t = 0` and
the periodic character `α = 0` (the seam link field and the pair transports are one), with the
blocks relabelled (`blockMean_congr_of_iff`, `EuclideanSpace.torusCoarse_eq_iff`). FBM1's blocks
are centred (`t j = ⌊L^j/2⌋`, l.6884–6887); the cornered translate is what the carrier's chart
uses, and `IsZeroRowConstant` at `t = 0` is the hypothesis. -/
theorem IsZeroRowConstant.weightedRowNorm_cornered_blockedChamberDirac_inv_le {ρ : ℝ} {L : ℕ}
    [NeZero L] {αh γd a' : ℝ} (h : IsZeroRowConstant ρ L αh γd a' fun _ ↦ 0) {ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hϑγ : 3 * ϑ ≤ γd) (M N' k₀ : ℕ) [NeZero M] [NeZero N']
    (hM : M = L ^ k₀ * (L * N')) (hk₀ : 1 ≤ k₀) (m : ℝ) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1 / (L ^ k₀ : ℕ)) :
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod M) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod M) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDirac (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast M)
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fun _ ↦ 1)
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockMean (fun v : (Fin 3 → ZMod M) × SignedPerm (Fin 3) ↦
          fun ν ↦ (v.1 ν).val / L ^ k₀) 1)
        (blockMean (fun v : (Fin 3 → ZMod M) × SignedPerm (Fin 3) ↦
          fun ν ↦ (v.1 ν).val / (L * L ^ k₀)) 1) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦
      (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : ((Fin 3 → ZMod M) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusDist x.1.1 x'.1.1)) (F c)⁻¹ : ℝ) ≤
        2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ) ∧
      ∀ (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod M) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
            (fun (r : Q × (Fin 2 ⊕ Fin 2))
              (x' : ((Fin 3 → ZMod M) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ↦
                torusDist (fst r.1).1 x'.1.1))
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
            (1 : Q → ℂ) * (F c)⁻¹) : ℝ) ≤
          2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ)
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ) := by
  subst hM
  have hS := h.weightedRowNorm_blockedChamberDirac_inv_le hϑ hϑγ N' k₀ hk₀ m hm0 hm1 0
  dsimp only at hS
  simp only [map_zero, Pi.zero_apply, Circle.exp_zero, zero_mul, Finset.sum_const_zero,
    Circle.coe_one, Nat.cast_zero, Int.cast_zero, mul_zero, add_zero, ← Pi.zero_def] at hS
  have hval : ∀ x : Fin 3 → ZMod (L ^ k₀ * (L * N')), ∀ ν,
      (torusCoarse (L ^ k₀) (L * N') x ν).val = (x ν).val / L ^ k₀ := fun x ν ↦
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (x ν)))
  have h1 : blockMean (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
        torusCoarse (L ^ k₀) (L * N') v.1) 1 =
      blockMean (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
        fun ν ↦ (v.1 ν).val / L ^ k₀) 1 :=
    blockMean_congr_of_iff (fun v v' ↦ torusCoarse_eq_iff v.1 v'.1) 1
  have h2 : blockMean (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
        torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') v.1)) 1 =
      blockMean (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
        fun ν ↦ (v.1 ν).val / (L * L ^ k₀)) 1 := by
    refine blockMean_congr_of_iff (fun v v' ↦ ?_) 1
    rw [torusCoarse_eq_iff]
    simp only [funext_iff, hval, Nat.div_div_eq_div_mul, mul_comm (L ^ k₀) L]
  rw [h1, h2] at hS
  exact ⟨fun y ↦ ⟨(hS.1 y).2.1, (hS.1 y).2.2⟩, hS.2.2.1, hS.2.2.2⟩

/-- **The chart zero-field bounds from FBM1's zero-row constant** (S3(d): the source instance of
the chart inputs of `holderParametrix_blockedChamberDirac_of_zeroRowBounds` and its consumers;
reduction of the calibration of `a'`, Divergences DEF-W111-SCALE (13)): if `(γd, a')` is a
zero-row constant at the cornered translate `t = 0`, then for every depth `k ≥ 1` and window `J`
the auxiliary chart torus of side `chartSide (L L^k) J = L^k L N'`, `N' = 2 (2 J + 1)`, carries
the chart inputs at `ℓ₁ = L^k` and `C = 2 e^{3ϑ} a'` (`3 ϑ ≤ γd`) for both of FBM1's coefficient
families, at the source's spinors (`s = Fin 2 ⊕ Fin 2`, the Dirac matrices
`fromBlocks (pauli μ) 0 0 (-pauli μ)`, the weights `(6, 6√2, 6√2, 6)`, `Γ = fromBlocks 0 1 1 0`)
and mass `0 ≤ m ≤ L^{-k}` (`IsZeroRowConstant.weightedRowNorm_cornered_blockedChamberDirac_inv_le`
at `M = chartSide (L L^k) J`). The Hölder bound is at `Q : Type`. -/
theorem IsZeroRowConstant.weightedRowNorm_chart_blockedChamberDirac_inv_le {ρ : ℝ} {L : ℕ}
    [NeZero L] {αh γd a' : ℝ} (h : IsZeroRowConstant ρ L αh γd a' fun _ ↦ 0) {ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hϑγ : 3 * ϑ ≤ γd) (k₀ J : ℕ) (hk₀ : 1 ≤ k₀) (m : ℝ) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1 / (L ^ k₀ : ℕ)) :
    let F : (Bool × Bool → ℂ) → Matrix
        (((Fin 3 → ZMod (chartSide (L * L ^ k₀) J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (chartSide (L * L ^ k₀) J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun c ↦ blockedChamberDirac (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast _)
        (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fun _ ↦ 1)
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * L ^ k₀) J)) × SignedPerm (Fin 3) ↦
          fun ν ↦ (v.1 ν).val / L ^ k₀) 1)
        (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * L ^ k₀) J)) × SignedPerm (Fin 3) ↦
          fun ν ↦ (v.1 ν).val / (L * L ^ k₀)) 1) c
    let P : (Bool × Bool → ℂ) → Prop := fun c ↦
      (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * L ^ k₀) J)) × SignedPerm (Fin 3)) ×
            (Fin 2 ⊕ Fin 2) ↦ torusDist x.1.1 x'.1.1)) (F c)⁻¹ : ℝ) ≤
        2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ) ∧
      ∀ (Q : Type) [Fintype Q]
        (fst snd : Q → (Fin 3 → ZMod (chartSide (L * L ^ k₀) J)) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
        (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
            (fun (r : Q × (Fin 2 ⊕ Fin 2))
              (x' : ((Fin 3 → ZMod (chartSide (L * L ^ k₀) J)) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2)) ↦ torusDist (fst r.1).1 x'.1.1))
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
            (1 : Q → ℂ) * (F c)⁻¹) : ℝ) ≤
          2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ)
    (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
      P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ) :=
  h.weightedRowNorm_cornered_blockedChamberDirac_inv_le hϑ hϑγ _ (2 * (2 * J + 1)) k₀
    (by simp only [chartSide, chartWidth]; ring) hk₀ m hm0 hm1

end ChartIdentification

section SourceInstance

/-- **Reduction of FBM1 Proposition 3.3, the Hölder bound, at the source data from FBM1's zero-row
constant** (S3(c) and S3(d) composed; QED3.tex 31a47c5 `prop:walk-propagator-bounds`,
`N_γ(δ_{α,A} S_y(A)) ≤ 304 a'`; NOT the source statement: the carrier's `ℓ¹`-weighted pair-row
norm and the constant `16 (2 + 2 θ + 3 π) e^{3ϑ} · 2 e^{3ϑ} a'` in place of `N_γ` and `304 a'`,
Divergences DEF-W111-SCALE (13)). At the source's spinors (`s = Fin 2 ⊕ Fin 2`, the Dirac matrices
`fromBlocks (pauli μ) 0 0 (-pauli μ)`, the weights `(6, 6√2, 6√2, 6)`, `Γ = fromBlocks 0 1 1 0`),
unit blocks `ℓ₁ = L^k`, `k ≥ 1`, mass `0 ≤ m ≤ L^{-k}` and either of FBM1's coefficient families
(`y ∈ ℝ` and `y = ∞`): if `(γd, a')` is a zero-row constant at the cornered translate and
`3 ϑ ≤ γd`, the Hölder quotient of the blocked inverse has row norm at most
`16 (2 + 2 θ + 3 π) e^{3ϑ} (2 e^{3ϑ} a') ℓ₁` under the smallness conditions at `C = 2 e^{3ϑ} a'`
(`weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk_of_zeroRowBounds` with the
chart inputs `IsZeroRowConstant.weightedRowNorm_chart_blockedChamberDirac_inv_le`). No input
bound is left: `IsZeroRowConstant` holds for every `a' ≥ a₀` (`exists_isZeroRowConstant`). -/
theorem IsZeroRowConstant.weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk
    {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} [NeZero L] {αh γd a' : ℝ}
    (h : IsZeroRowConstant ρ L αh γd a' fun _ ↦ 0) (hαh : αh ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑγ : 3 * ϑ ≤ γd) (ha' : 0 ≤ a') {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) (k₀ : ℕ)
    (hk₀ : 1 ≤ k₀) {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (ℓ₁ : ℕ) [NeZero ℓ₁] (hℓ₁ : ℓ₁ = L ^ k₀) (β : (Fin 3 → ZMod N) → B)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (β₁ : (Fin 3 → ZMod N) → B₁) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
    (hL₁ : blockMean (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1)
    (c : Bool × Bool → ℂ)
    (hc : (∃ y : ℝ, c = blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀)
      (L : ℝ)⁻¹ y) ∨ c = fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ))
    (hdisk : ∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) (hfine : ∀ σ, 0 ≤ (c (σ, false)).re)
    (hcoarse : ∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) (m : ℝ) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1 / (L ^ k₀ : ℕ)) (sc K : ℕ) [NeZero K] (hNK : sc * K = N)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N)
    (hsc : 4 * (L * ℓ₁) < sc)
    (hM : (2 : ℝ) ^ (2 + 3) * (Real.pi * (Real.exp ϑ * (Fintype.card (Fin 2 ⊕ Fin 2) *
      (|(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) 3| / 2 * (|ρ| + 1))) +
        4 * (b * (3 * L * ((1 + (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)) / 2 *
          (2 * Real.exp (3 * ϑ * L))))))) *
      (Real.exp (3 * ϑ) * (2 * Real.exp (3 * ϑ) * a') * ℓ₁) ≤ sc)
    (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
    (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
    (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ) (hδ : 0 ≤ δ)
    (hu : ∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ)
    (hφ₁ : ∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
        (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ)
    (hφL : ∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
        (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ)
    (hsmall : (Real.exp ϑ * (Fintype.card (Fin 2 ⊕ Fin 2) *
      (|(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card (Fin 2 ⊕ Fin 2)) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ *
          (2 * Real.exp (3 * ϑ) * a' * ℓ₁) ≤ 1 / 2)
    (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3))
    (hshort : ∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) (U : Q → ℂ) (θ : ℝ≥0)
    (hU : ∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
        (cubeNeighbours k) →
      ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
        θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ αh) :
    (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun r x' ↦ torusDist (fst (r : Q × (Fin 2 ⊕ Fin 2)).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)).1.1))
        (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ αh) U *
            (blockedChamberDirac (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ p
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) u
              (1 ⊗ₖ fromBlocks 0 1 1 0) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
      16 * (2 + 2 * θ + 3 * Real.pi) * (Real.exp (3 * ϑ) * (2 * Real.exp (3 * ϑ) * a') * ℓ₁) := by
  subst hℓ₁
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have hγγ := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  have hΓΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 1 1 0 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  have hch := h.weightedRowNorm_chart_blockedChamberDirac_inv_le hϑ.le hϑγ k₀
    (3 * (sc / (L * L ^ k₀)) / 2) hk₀ m hm0 hm1
  have hc' : (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
        (fun x x' : ((Fin 3 → ZMod (chartSide (L * L ^ k₀) (3 * (sc / (L * L ^ k₀)) / 2))) ×
          SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦ torusDist x.1.1 x'.1.1))
        (blockedChamberDirac (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast _)
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fun _ ↦ 1)
          (1 ⊗ₖ fromBlocks 0 1 1 0)
          (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * L ^ k₀)
            (3 * (sc / (L * L ^ k₀)) / 2))) × SignedPerm (Fin 3) ↦
              fun ν ↦ (v.1 ν).val / L ^ k₀) 1)
          (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * L ^ k₀)
            (3 * (sc / (L * L ^ k₀)) / 2))) × SignedPerm (Fin 3) ↦
              fun ν ↦ (v.1 ν).val / (L * L ^ k₀)) 1) c)⁻¹ : ℝ) ≤
        2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ) ∧
      ∀ (Q' : Type) [Fintype Q'] (fst' snd' : Q' → (Fin 3 → ZMod (chartSide (L * L ^ k₀)
          (3 * (sc / (L * L ^ k₀)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst' q).1 (snd' q).1 ≤ L ^ k₀) →
        (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
            (fun (r : Q' × (Fin 2 ⊕ Fin 2)) (x' : ((Fin 3 → ZMod (chartSide (L * L ^ k₀)
              (3 * (sc / (L * L ^ k₀)) / 2))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ↦
                torusDist (fst' r.1).1 x'.1.1))
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst' snd'
            (fun q ↦ (max (ZMod.torusSupDist (fst' q).1 (snd' q).1 : ℝ) 1 /
              (L ^ k₀ : ℕ)) ^ αh) (1 : Q' → ℂ) *
            (blockedChamberDirac (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast _)
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fun _ ↦ 1)
              (1 ⊗ₖ fromBlocks 0 1 1 0)
              (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * L ^ k₀)
                (3 * (sc / (L * L ^ k₀)) / 2))) × SignedPerm (Fin 3) ↦
                  fun ν ↦ (v.1 ν).val / L ^ k₀) 1)
              (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * L ^ k₀)
                (3 * (sc / (L * L ^ k₀)) / 2))) × SignedPerm (Fin 3) ↦
                  fun ν ↦ (v.1 ν).val / (L * L ^ k₀)) 1) c)⁻¹) : ℝ) ≤
          2 * Real.exp (3 * ϑ) * a' * (L ^ k₀ : ℕ) := by
    rcases hc with ⟨y, rfl⟩ | rfl
    · exact hch.1 y
    · exact hch.2
  exact weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk_of_zeroRowBounds
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ hγ hγγ
    sum_smul_bondDirection_standard hρ standardWeights_pos L hb hκ hαh hϑ (by positivity) N p hp
    (L ^ k₀) β hβt β₁ hβ₁t φ₁ hL₁ (fromBlocks 0 1 1 0) hΓ hΓΓ c hdisk hfine hcoarse m hm0 sc K
    hNK hdvd hodd hN3 hsc hc'.1 hc'.2 hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort U θ hU

end SourceInstance

end AffineSignedPerm
