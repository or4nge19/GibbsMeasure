/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerLineMassRows

/-!
# The coarse read-out of the pulled minimiser at the print's objects

The operator `Qbᴴ ((Qb G Qbᴴ)⁻¹ - Wb)` on the coarse fields, `G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb` the
pulled form at the print's objects (T. Bałaban, CMP 102 (1985), 277, the operator of (88) and of
(137), pp. 291 and 298, with `Qb` the carrier's block-sum averages and `m = L^j`).

* `exists_norm_towerBlockSumAverageNormalized_le_pair_of_plaquette`: the support bound of every
  row of the levels, with its constants chosen before the volume;
* `exists_norm_euclideanField_conjTranspose_mulVec_le_of_plaquette`: a
  fine bond `(x, ν)` is read by at most `4 d` rows, each with `ℓ(x) ≤ m_c`, and
  `‖(Qbᴴ Y)(x, ν)‖ ≤ C ∑_c m_c ‖Y_c‖`;
* `sqrt_sum_norm_sq_sub_mulVec_le_of_blockNorm_scale`: the coarse vector bound from the decay of
  the blocks of `m M m` (one geometry);
* `exists_norm_pullbackGauge_coarse_inv_sub_mulVec_le_of_plaquette`:
  `‖(((Qb G Qbᴴ)⁻¹ - Wb) v)_c‖ ≤ C m_c⁻⁴ β` when `‖v_c‖ ≤ m_c^d β`;
* `exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette`: the composite
  `ℓ(x)³ ‖(Qbᴴ ((Qb G Qbᴴ)⁻¹ - Wb) v)(x, ν)‖ ≤ K β`, with a curved joint witness.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Rows

variable {A : Type*} [CStarAlgebra A]

/-- **The support bound of every row of the levels, uniform in the volume**: the form of
`exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond` with `Λ`, `ε_*`, `ϱ_*` and `ν_*`
depending on `d`, `L` and the colour algebra only, for every background with plaquettes within
`ε_* ℓ(p)⁻²` of `1`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_pair_of_plaquette {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) :
    ∃ Λ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ Λ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A),
        ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
          Λ * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
            blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
              ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond (ι := ι) (A := A) hL
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 2 * Fintype.card ι + 3 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hR := stepCompareRadius_pos (ι := ι) (A := A) L
  have hS := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      c₁ = 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = stepBlockSumConst ι A L *
      (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = min (min ((1 / 3) / (c₁ + 1)) (stepCompareRadius ι A L / 4))
      (min (r / (16 * ((Fintype.card ι : ℝ) + 1) ^ 2))
        (1 / (((Fintype.card ι : ℝ) + 1) * (P * Q + 1)))) := ⟨_, rfl⟩
  have hx₀pos : 0 < x₀ := by
    rw [hx₀]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hx1 : x₀ ≤ (1 / 3) / (c₁ + 1) := by
    rw [hx₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hx2 : x₀ ≤ stepCompareRadius ι A L / 4 := by
    rw [hx₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hx3 : x₀ ≤ r / (16 * ((Fintype.card ι : ℝ) + 1) ^ 2) := by
    rw [hx₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hx4 : x₀ ≤ 1 / (((Fintype.card ι : ℝ) + 1) * (P * Q + 1)) := by
    rw [hx₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hLx : (L : ℝ) ^ 2 * (x₀ / (L : ℝ) ^ 2) = x₀ := by field_simp
  have hPxQ : 0 ≤ P * x₀ * Q := mul_nonneg (mul_nonneg hP0 hx₀pos.le) hQ0
  refine ⟨1 + 3 * (P * x₀ * Q), x₀ / (L : ℝ) ^ 2,
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L,
    2 * (s + 1) + 2 * ((2 * Fintype.card ι + 3) * L + 1), by linarith,
    div_pos hx₀pos (by positivity), fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep U hU c Y ↦ ?_⟩
  have hNL : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    ((Nat.le_add_left _ _).trans hN).trans (le_mul_of_one_le_left (Nat.zero_le N) hL1)
  have hsN : 2 * (s + 1) ≤ N := (Nat.le_add_right _ _).trans hN
  have h432 : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * (x₀ / (L : ℝ) ^ 2)) ≤ 1 / 3 := by
    rw [hLx, ← hc₁]
    have h := (le_div_iff₀ (by linarith : (0 : ℝ) < c₁ + 1)).1 hx1
    linarith
  have hrad : 2 * ((L : ℝ) ^ 2 * (x₀ / (L : ℝ) ^ 2)) < stepCompareRadius ι A L := by
    rw [hLx]; linarith
  have hr8 : 8 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * (x₀ / (L : ℝ) ^ 2)) < r := by
    rw [hLx]
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * ((Fintype.card ι : ℝ) + 1) ^ 2)).1 hx3
    nlinarith
  have hE : stepBlockSumConst ι A L *
      (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) *
        ((L : ℝ) ^ 2 * (x₀ / (L : ℝ) ^ 2)) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤
      P * x₀ * Q := by
    exact le_of_eq (by rw [hLx, hP, hQ])
  have hdE : (Fintype.card ι : ℝ) * (P * x₀ * Q) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity :
      (0 : ℝ) < ((Fintype.card ι : ℝ) + 1) * (P * Q + 1))).1 hx4
    have h1 : 0 ≤ (Fintype.card ι : ℝ) * x₀ := mul_nonneg hd0 hx₀pos.le
    nlinarith
  exact H N K hNL hkK Ω hgeom.nested hsep hs.ge hsN hϱ U (div_nonneg hx₀pos.le (by positivity))
    hU h432 hrad hr8 hE hdE c Y

/-- **An entry of the print's line sums from the support bound of its row**, in the norm of `ℂ`:
`‖Q((c, a), p)‖ ≤ χ Λ (∑_{a'} ‖b_{a'}‖) m_c`, `m_c = L^j` the scale of the level of `c`
(`abs_toMatrix_towerBlockSumAverage_le_of_pair`). -/
theorem norm_towerLevelLineSumMatrix_apply_le_of_pair {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {χ Λ : ℝ} (hχ : 0 ≤ χ)
    (hΛ : 0 ≤ Λ) (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (hpair : ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A),
      ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
          ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
        Λ * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩))
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
    (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) :
    ‖Q r p‖ ≤ χ * Λ * (∑ a, ‖b a‖) * (L : ℝ) ^ (r.1.1.1.1 : ℕ) := by
  have hjK : (r.1.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ r.1.1.1.1.2).trans hkK
  have h := (abs_toMatrix_towerBlockSumAverage_le_of_pair b U hjK hχ hΛ hb
    ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ (hpair r.1) r.2 ⟨p.1.1, p.1.2⟩ p.2).1
  have hpow : (0 : ℝ) ≤ (L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) := by positivity
  have hb1 : ‖b p.2‖ ≤ ∑ a, ‖b a‖ := single_le_sum (fun a _ ↦ norm_nonneg (b a)) (mem_univ p.2)
  rw [hQ, of_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow]
  calc _ ≤ χ * (L : ℝ) ^ (r.1.1.1.1 : ℕ) * Λ * ‖b p.2‖ := h
    _ ≤ χ * (L : ℝ) ^ (r.1.1.1.1 : ℕ) * Λ * ∑ a, ‖b a‖ :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- **The colour vector of `Qᴴ Y` at a fine bond, from the rows reading it** (one geometry): under
the support bound of every row, the rows reading `(x, ν)` form a set `R` of at most `4 d` bonds of
the levels, `ℓ(x) ≤ m_c` for `c ∈ R` (the blocks of `c` have layers `≤ j(c)`), and
`‖(Qᴴ Y)(x, ν)‖ ≤ |κ| χ Λ (∑_a ‖b_a‖) ∑_{c ∈ R} m_c ‖Y_c‖`. -/
theorem exists_norm_euclideanField_conjTranspose_mulVec_le_of_pair
    {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ}
    (hkK : k ≤ K) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {χ Λ : ℝ} (hχ : 0 ≤ χ)
    (hΛ : 0 ≤ Λ) (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (hpair : ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A),
      ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
          ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
        Λ * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩))
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    (Y : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ)
    (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    ∃ R : Finset (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω),
      R.card ≤ 4 * Fintype.card ι ∧ (∀ c ∈ R, layerScale L k Ω x ≤ (L : ℝ) ^ (c.1.1.1 : ℕ)) ∧
      ‖euclideanField (Qᴴ *ᵥ Y) (x, ν)‖ ≤ Fintype.card κ * (χ * Λ * ∑ a, ‖b a‖) *
        ∑ c ∈ R, (L : ℝ) ^ (c.1.1.1 : ℕ) * √(∑ i, ‖Y (c, i)‖ ^ 2) := by
  classical
  obtain ⟨Rx, hcard, hmem⟩ :=
    exists_card_le_and_mem_of_towerLevelLineSumMatrix_ne_zero b hkK hgeom hϱ hsep U Q hQ x ν
  obtain ⟨R, hR⟩ : ∃ R : Finset (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω),
      R = Rx.filter fun c ↦ ∃ i i', Q (c, i) ((x, ν), i') ≠ 0 := ⟨_, rfl⟩
  have hzero : ∀ c, c ∉ R → ∀ i i', Q (c, i) ((x, ν), i') = 0 := fun c hc i i' ↦ by
    by_contra h
    exact hc (by rw [hR]; exact mem_filter.2 ⟨hmem (c, i) ((x, ν), i') rfl h, i, i', h⟩)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hBs : 0 ≤ ∑ a, ‖b a‖ := sum_nonneg fun a _ ↦ norm_nonneg _
  refine ⟨R, by rw [hR]; exact (card_filter_le _ _).trans hcard, fun c hc ↦ ?_, ?_⟩
  · rw [hR] at hc
    obtain ⟨i, i', h⟩ := (mem_filter.1 hc).2
    have hbc := blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero b hkK U Q hQ (c, i)
      ((x, ν), i') h
    have hlay : layer k Ω x ≤ c.1.1.1 := hbc.elim (c.2.2.1 x) (c.2.2.2.1 x)
    exact pow_le_pow_right₀ hL1 hlay
  have hblock : ∀ c, ‖(Matrix.of fun i i' : κ ↦ Q (c, i) ((x, ν), i'))‖ ≤
      √((Fintype.card κ : ℝ) * Fintype.card κ) *
        (if c ∈ R then χ * Λ * (∑ a, ‖b a‖) * (L : ℝ) ^ (c.1.1.1 : ℕ) else 0) := fun c ↦ by
    refine Matrix.l2_opNorm_le_sqrt_card_mul_card_mul ?_ fun i i' ↦ ?_
    · split_ifs
      · positivity
      · exact le_rfl
    · rw [Matrix.of_apply]
      split_ifs with hc
      · exact norm_towerLevelLineSumMatrix_apply_le_of_pair b hkK U hχ hΛ hb hpair Q hQ (c, i)
          ((x, ν), i')
      · rw [hzero c hc i i', norm_zero]
  have hK : ∀ c (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = c) → ‖euclideanField (Qᴴ *ᵥ g) (x, ν)‖ ≤
        √((Fintype.card κ : ℝ) * Fintype.card κ) *
          (if c ∈ R then χ * Λ * (∑ a, ‖b a‖) * (L : ℝ) ^ (c.1.1.1 : ℕ) else 0) *
            √(∑ r, ‖g r‖ ^ 2) :=
    fun c g hg ↦ norm_euclideanField_conjTranspose_mulVec_le_of_block Q c hg (x, ν) (hblock c)
  have hsum := norm_le_sum_mul_of_rows_diagonal_mulVec
    (fun g ↦ euclideanField (Qᴴ *ᵥ g) (x, ν)) (fun g₁ g₂ ↦ by
      simp only [mulVec_add, euclideanField_add]) _ hK (fun _ ↦ 1) (fun _ ↦ zero_le_one) Y
  have h1 : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((fun _ ↦ (1 : ℝ)) r.1 : ℝ) : ℂ)) *ᵥ Y = Y := by
    simp only [Complex.ofReal_one, diagonal_one, one_mulVec]
  calc ‖euclideanField (Qᴴ *ᵥ Y) (x, ν)‖ = ‖euclideanField (Qᴴ *ᵥ
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (((fun _ ↦ (1 : ℝ)) r.1 : ℝ) : ℂ)) *ᵥ Y)) (x, ν)‖ := by rw [h1]
    _ ≤ ∑ c, √((Fintype.card κ : ℝ) * Fintype.card κ) *
          (if c ∈ R then χ * Λ * (∑ a, ‖b a‖) * (L : ℝ) ^ (c.1.1.1 : ℕ) else 0) * 1 *
            √(∑ i, ‖Y (c, i)‖ ^ 2) := hsum
    _ = ∑ c, (if c ∈ R then Fintype.card κ * (χ * Λ * ∑ a, ‖b a‖) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ) * √(∑ i, ‖Y (c, i)‖ ^ 2)) else 0) := by
        refine sum_congr rfl fun c _ ↦ ?_
        rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
        split_ifs <;> ring
    _ = _ := by rw [sum_ite_mem, univ_inter, ← mul_sum]

/-- **The read-out `Qbᴴ` at the print's line sums, uniform in the volume** (the form of the curved
read-out that the operator of CMP 102 (88) and (137) needs): there are `C`, `ε_*`, `ϱ_*`, `ν_*`,
chosen before the volume, such that at every background with plaquettes within `ε_* ℓ(p)⁻²` of
`1`, every coarse field `Y` and every fine bond `(x, ν)`, a set `R` of at most `4 d` bonds of the
levels with `ℓ(x) ≤ m_c` carries `‖(Qbᴴ Y)(x, ν)‖ ≤ C ∑_{c ∈ R} m_c ‖Y_c‖`. -/
theorem exists_norm_euclideanField_conjTranspose_mulVec_le_of_plaquette
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (Y : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ)
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ∃ R : Finset (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω),
        R.card ≤ 4 * Fintype.card ι ∧ (∀ c ∈ R, layerScale L k Ω x ≤ (L : ℝ) ^ (c.1.1.1 : ℕ)) ∧
        ‖euclideanField (Qbᴴ *ᵥ Y) (x, ν)‖ ≤
          C * ∑ c ∈ R, (L : ℝ) ^ (c.1.1.1 : ℕ) * √(∑ i, ‖Y (c, i)‖ ^ 2) := by
  refine (exists_norm_towerBlockSumAverageNormalized_le_pair_of_plaquette (ι := ι) (A := A)
    hL).elim fun Λ h ↦ h.elim fun εs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨χ, hχ, hχb⟩ := exists_norm_sq_le_sum_repr_sq b
  have hΛ := H.1
  refine ⟨Fintype.card κ * (χ * Λ * ∑ a, ‖b a‖), εs, max ϱs (4 * Fintype.card ι * L), νs,
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hχ.le hΛ)
      (sum_nonneg fun a _ ↦ norm_nonneg _)), H.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W hW Qb hQb Y x ν ↦ ?_⟩
  exact exists_norm_euclideanField_conjTranspose_mulVec_le_of_pair b hkK
    hgeom ((le_max_right _ _).trans hϱ) hsep W hχ.le hΛ (fun z ↦ (hχb z).2)
    (H.2.2 N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W hW) Qb hQb Y x ν

end Rows

section Coarse

variable {n : ℕ} [NeZero n]

open scoped Matrix.Norms.L2Operator in
/-- **The coarse vector bound from the block decay of `m M m`** (one geometry): if the colour
blocks of `m M m` (`m = L^j` on the bonds of level `j`) are at most
`C₁ m_c⁻² m_{c'}^{-d} e^{-δ D(r(c), r(c'))}` (`r` the anchors), `log L / (ϱ - 1) ≤ δ / 2` and the
counting condition holds at `δ / 2`, then for `‖v_c‖ ≤ m_c^d β` the colour vector of `(M - Wb) v`
at `c` is at most `(C₁ L 2 d κ_{δ/2} + a) m_c⁻⁴ β`, `Wb` the weights `a m^{-d-4}`. -/
theorem sqrt_sum_norm_sq_sub_mulVec_le_of_blockNorm_scale {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {δ C₁ a β : ℝ} (hδ : 0 < δ) (hθ : Real.log L / (ϱ - 1) ≤ δ / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 * (ϱ - 1)) (hC₁ : 0 ≤ C₁) (ha : 0 ≤ a)
    (hβ : 0 ≤ β)
    (M : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hM : ∀ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c₁ c₂ ≤
        C₁ * (((L : ℝ) ^ (c₁.1.1.1 : ℕ)) ^ 2)⁻¹ *
          (((L : ℝ) ^ (c₂.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
              else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) • (Pi.single c₁.1.2 1 : ι → ZMod n))
              (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
              else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) • (Pi.single c₂.1.2 1 : ι → ZMod n)))))
    (Wb : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hWb : Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)))
    (v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hv : ∀ c, √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    √(∑ i, ‖((M - Wb) *ᵥ v) (c, i)‖ ^ 2) ≤
      (C₁ * L * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (δ / 2)) + a) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  have hm : ∀ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 < (L : ℝ) ^ (c'.1.1.1 : ℕ) := fun c' ↦ pow_pos hLp _
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (δ / 2)
  -- the anchors and the layer distance between them
  obtain ⟨r, hr⟩ : ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n,
      r = fun c' ↦ if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
        else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n) := ⟨_, rfl⟩
  have hrl : ∀ c', layerScale L k Ω (r c') = (L : ℝ) ^ (c'.1.1.1 : ℕ) := fun c' ↦ by
    simp only [hr]
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c'.1.1.1.2) c'.2).1]
  have hrc : ∀ c', layerCorner L k Ω (r c') = r c' := fun c' ↦ by
    rw [hr]
    exact layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c'.1.1.1.2) c'.2
  have hrf : ∀ z, (univ.filter fun c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
      r c' = z).card ≤ 2 * Fintype.card ι := fun z ↦ by
    rw [hr]
    exact card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom z
  -- the colour vectors of a field and of a diagonal times a field
  have hfib : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
      (c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
      ∑ q ∈ univ.filter (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦ q.1 = c'),
        ‖u q‖ ^ 2 = ∑ i, ‖u (c', i)‖ ^ 2 := fun u c' ↦ by
    rw [sum_filter, Fintype.sum_prod_type, sum_eq_single c' (fun c'' _ h ↦ by simp [h])
      (fun h ↦ absurd (mem_univ c') h)]
    simp
  have hdiag : ∀ (s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ)
      (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
      (c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
      √(∑ i, ‖(diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((s q.1 : ℝ) : ℂ)) *ᵥ u) (c', i)‖ ^ 2) = |s c'| * √(∑ i, ‖u (c', i)‖ ^ 2) :=
    fun s u c' ↦ by
      simp only [mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      rw [← mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  -- `M = m⁻¹ (m M m) m⁻¹`
  have hone : diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *
      diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext q
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hm q.1).ne', Complex.ofReal_one]
  have hone' : diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
      diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext q
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hm q.1).ne', Complex.ofReal_one]
  have hMeq : diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *
      (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
        diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ))) *
      diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) = M := by
    simp only [← Matrix.mul_assoc]
    rw [hone, Matrix.one_mul, Matrix.mul_assoc, hone', Matrix.mul_one]
  -- the block step at `c`
  have hX := Matrix.sqrt_sum_norm_sq_mulVec_fiber_le
    (Prod.fst : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → _) Prod.fst
    (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
      diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)))
    (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ v) c
  simp only [hfib] at hX
  have hterm : ∀ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
          (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
            diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' *
        √(∑ i, ‖(diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ v) (c', i)‖ ^ 2) ≤
      C₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * β * (L * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
        Real.exp (-(δ / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')))) := fun c' ↦ by
    have hu : √(∑ i, ‖(diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ v) (c', i)‖ ^ 2) ≤
        ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι * β) := by
      calc _ = |((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹| * √(∑ i, ‖v (c', i)‖ ^ 2) :=
            hdiag (fun c'' ↦ ((L : ℝ) ^ (c''.1.1.1 : ℕ))⁻¹) v c'
        _ ≤ _ := by
            rw [abs_of_pos (inv_pos.2 (hm c'))]
            exact mul_le_mul_of_nonneg_left (hv c') (inv_nonneg.2 (hm c').le)
    have hb0 : blockNorm Prod.fst Prod.fst
        (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
          diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        C₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c'))) := by
      rw [hr]
      exact hM c c'
    have hD0 : 0 ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c') := layerDist_nonneg hLp.le _ _
    have hsc := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep (r c') (r c)
    rw [hrl, hrl, layerDist_comm hLp.le (r c') (r c)] at hsc
    have hinv : ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ ≤ L * Real.exp (Real.log L / (ϱ - 1) *
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
      calc ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ = ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
            (L : ℝ) ^ (c.1.1.1 : ℕ) * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (hm c).ne', mul_one]
        _ ≤ ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * (L * (L : ℝ) ^ (c'.1.1.1 : ℕ) *
            Real.exp (Real.log L / (ϱ - 1) * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c'))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (inv_nonneg.2 (hm c').le))
            (inv_nonneg.2 (hm c).le)
        _ = L * Real.exp (Real.log L / (ϱ - 1) * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
              (L : ℝ) ^ (c'.1.1.1 : ℕ)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (hm c').ne', mul_one]
    have hexp : Real.exp (Real.log L / (ϱ - 1) * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')) *
        Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c'))) ≤
        Real.exp (-(δ / 2 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c'))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hθ hD0]
    calc _ ≤ C₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
            (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c'))) *
          (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι * β)) :=
          mul_le_mul hb0 hu (Real.sqrt_nonneg _) (by positivity)
      _ = C₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * β * (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')))) *
          ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            ((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι) := by ring
      _ = C₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * β * (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
            Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')))) := by
          rw [inv_mul_cancel₀ (pow_ne_zero _ (hm c').ne'), mul_one]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ L * Real.exp (Real.log L / (ϱ - 1) * layerDist (SimpleGraph.addCayley
                  (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c)
                  (r c')) * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
                Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c'))) :=
                mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
            _ = L * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * (Real.exp (Real.log L / (ϱ - 1) *
                  layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')) *
                Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (r c) (r c')))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsum := sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep (half_pos hδ) hcond r hrc hrf (r c)
  have hXc : √(∑ i, ‖((diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
      diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
      (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ v)) (c, i)‖ ^ 2) ≤
      C₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * β * (L * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (δ / 2))) := by
    refine hX.trans ((sum_le_sum fun c' _ ↦ hterm c').trans ?_)
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
      (by positivity)
  have hMc : √(∑ i, ‖(M *ᵥ v) (c, i)‖ ^ 2) ≤
      C₁ * L * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (δ / 2)) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := by
    have hMv : M *ᵥ v = diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ
        ((diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
          diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
          (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, hMeq]
    rw [hMv]
    calc _ = |((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹| * √(∑ i, ‖((diagonal (fun q :
          LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ)) * M *
          diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (q.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
          (diagonal (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((((L : ℝ) ^ (q.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ v)) (c, i)‖ ^ 2) :=
          hdiag (fun c'' ↦ ((L : ℝ) ^ (c''.1.1.1 : ℕ))⁻¹) _ c
      _ ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * (C₁ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * β *
            (L * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (δ / 2)))) := by
          rw [abs_of_pos (inv_pos.2 (hm c))]
          exact mul_le_mul_of_nonneg_left hXc (inv_nonneg.2 (hm c).le)
      _ = _ := by ring
  have hw0 : 0 ≤ levelBondWeight (Fintype.card ι) L c.1.1.1 a := by
    rw [levelBondWeight]; positivity
  have hWc : √(∑ i, ‖(Wb *ᵥ v) (c, i)‖ ^ 2) ≤ a * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := by
    rw [hWb]
    calc _ = |levelBondWeight (Fintype.card ι) L c.1.1.1 a| * √(∑ i, ‖v (c, i)‖ ^ 2) :=
          hdiag (fun c'' ↦ levelBondWeight (Fintype.card ι) L c''.1.1.1 a) v c
      _ ≤ levelBondWeight (Fintype.card ι) L c.1.1.1 a *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) := by
          rw [abs_of_nonneg hw0]
          exact mul_le_mul_of_nonneg_left (hv c) hw0
      _ = a * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) := by
          rw [levelBondWeight]; ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ (hm c).ne'), mul_one]
  have he : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      √(∑ i, ‖u (c, i)‖ ^ 2) = ‖euclideanField u c‖ := fun u ↦ by
    rw [EuclideanSpace.norm_eq]
    rfl
  rw [he ((M - Wb) *ᵥ v), sub_mulVec]
  calc ‖euclideanField (M *ᵥ v - Wb *ᵥ v) c‖ =
        ‖euclideanField (M *ᵥ v) c - euclideanField (Wb *ᵥ v) c‖ := rfl
    _ ≤ ‖euclideanField (M *ᵥ v) c‖ + ‖euclideanField (Wb *ᵥ v) c‖ := norm_sub_le _ _
    _ ≤ C₁ * L * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (δ / 2)) *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β + a * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β :=
        add_le_add ((he (M *ᵥ v)).symm.trans_le hMc) ((he (Wb *ᵥ v)).symm.trans_le hWc)
    _ = _ := by ring

end Coarse

section Regime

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
/-- **The coarse vector bound at the print's objects** (from (3.132),
`exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette`): with the constants chosen
before the volume, at every background of the class of that theorem, every coarse field `v` with
`‖v_c‖ ≤ m_c^d β` has `‖(((Qb G Qbᴴ)⁻¹ - Wb) v)_c‖ ≤ C m_c⁻⁴ β` (CMP 102 (137), p. 298, the
coarse factor `(S⁻¹ - a) s⁻¹ B`). -/
theorem exists_norm_pullbackGauge_coarse_inv_sub_mulVec_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        √(∑ i, ‖(((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) *ᵥ v) (c, i)‖ ^ 2) ≤
          C * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := by
  refine (exists_blockNorm_scale_inv_pullbackGauge_coarse_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun C h ↦ h.elim fun δ h ↦ ?_
  have hC := h.1
  have hδ := h.2.1
  refine h.2.2.elim fun εs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (δ / 2)
  have hC₁ : 0 ≤ C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| := by positivity
  refine ⟨C * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| * L *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (δ / 2)) + a, by positivity, εs,
    max ϱs (2 + 2 * Real.log L / δ + 8 * Fintype.card ι * Real.log L / δ), νs, H.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D
      hD Rℓ hRℓ v β hβ hv c ↦ ?_⟩
  have hϱ2 : 2 + 2 * Real.log L / δ + 8 * Fintype.card ι * Real.log L / δ ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have h2 : 0 ≤ 2 * Real.log L / δ := by positivity
  have h8 : 0 ≤ 8 * Fintype.card ι * Real.log L / δ := by positivity
  have hϱ1 : 1 < ϱ := by linarith
  have hθ : Real.log L / (ϱ - 1) ≤ δ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h' : 2 * Real.log L / δ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ] at h'
    linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 * (ϱ - 1) := by
    have h' : 8 * Fintype.card ι * Real.log L / δ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ] at h'
    linarith
  exact sqrt_sum_norm_sq_sub_mulVec_le_of_blockNorm_scale hgeom hϱ1 hsep hδ hθ hcond hC₁ ha.le hβ _
    (H.2 N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ
      Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _ rfl _ rfl) Wb hWb v hv c

open scoped Matrix.Norms.L2Operator in
/-- **The operator core of CMP 102 (88) and (137) at the print's objects**: with the constants
chosen before the volume, at every background with plaquettes within `ε ℓ(p)⁻²` of `1` and current
at most `ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`, every coarse field `v` with `‖v_c‖ ≤ m_c^d β` has
`ℓ(x)³ ‖(Qbᴴ ((Qb G Qbᴴ)⁻¹ - Wb) v)(x, ν)‖ ≤ K β` at every fine bond (the bound
`|Q* (S⁻¹ - a) s⁻¹ B|_{(-3)} ≤ K |B|` of (137), p. 298, with `v = m^d B`): the read-out of `Qbᴴ`
(`exists_norm_euclideanField_conjTranspose_mulVec_le_of_plaquette`) after
the coarse vector bound. -/
theorem exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        layerScale L k Ω x ^ 3 * ‖euclideanField (Qbᴴ *ᵥ (((Qb *
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) *ᵥ v)) (x, ν)‖ ≤ Kc * β := by
  refine (exists_norm_pullbackGauge_coarse_inv_sub_mulVec_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C₂ h ↦ ?_
  have hC₂ := h.1
  refine h.2.elim fun ε₂ h ↦ h.elim fun ϱ₂ h ↦ h.elim fun ν₂ H₂ ↦ ?_
  refine (exists_norm_euclideanField_conjTranspose_mulVec_le_of_plaquette
    (ι := ι) b hL).elim fun C₁ h ↦ h.elim fun ε₁ h ↦ h.elim fun ϱ₁ h ↦ h.elim fun ν₁ H₁ ↦ ?_
  have hC₁ := H₁.1
  refine ⟨4 * Fintype.card ι * C₁ * C₂, by positivity, min ε₂ ε₁, max ϱ₂ ϱ₁, max ν₂ ν₁,
    lt_min H₂.1 H₁.2.1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb
      Wb hWb Q' hQ' D hD Rℓ hRℓ v β hβ hv x ν ↦ ?_⟩
  have hLp : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hY := H₂.2 N K k Ω hgeom hkK ((le_max_left _ _).trans hN) ϱ ((le_max_left _ _).trans hϱ)
    hsep W ε hε0 (hεs.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs.trans (min_le_left _ _)) hJ Qb
    hQb Wb hWb Q' hQ' D hD Rℓ hRℓ v β hβ hv
  have hW₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right (hεs.trans (min_le_right _ _)) (sq_nonneg _))
  refine (H₁.2.2 N K k Ω hgeom hkK ((le_max_right _ _).trans hN) ϱ ((le_max_right _ _).trans hϱ)
    hsep W hW₁ Qb hQb (((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
      Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) *ᵥ v) x ν).elim fun R hR ↦ ?_
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
  have hterm : ∀ c ∈ R, layerScale L k Ω x ^ 3 * ((L : ℝ) ^ (c.1.1.1 : ℕ) *
      √(∑ i, ‖(((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
        Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) *ᵥ v) (c, i)‖ ^ 2)) ≤ C₂ * β := fun c hc ↦ by
    have hm := pow_pos hLp (c.1.1.1 : ℕ)
    have h3 := pow_le_pow_left₀ hℓ.le (hR.2.1 c hc) 3
    calc _ ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 3 * ((L : ℝ) ^ (c.1.1.1 : ℕ) *
          (C₂ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β)) :=
          mul_le_mul h3 (mul_le_mul_of_nonneg_left (hY c) hm.le) (by positivity) (by positivity)
      _ = C₂ * β * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹) := by
          ring
      _ = C₂ * β := by rw [mul_inv_cancel₀ (pow_ne_zero 4 hm.ne'), mul_one]
  have hcard : (R.card : ℝ) ≤ 4 * Fintype.card ι := by exact_mod_cast hR.1
  calc _ ≤ layerScale L k Ω x ^ 3 * (C₁ * ∑ c ∈ R, (L : ℝ) ^ (c.1.1.1 : ℕ) *
        √(∑ i, ‖(((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) *ᵥ v) (c, i)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hR.2.2 (pow_nonneg hℓ.le 3)
    _ = C₁ * ∑ c ∈ R, layerScale L k Ω x ^ 3 * ((L : ℝ) ^ (c.1.1.1 : ℕ) *
        √(∑ i, ‖(((Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
          Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) *ᵥ v) (c, i)‖ ^ 2)) := by
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun c _ ↦ by ring
    _ ≤ C₁ * ∑ _c ∈ R, C₂ * β := mul_le_mul_of_nonneg_left (sum_le_sum hterm) hC₁
    _ = C₁ * (R.card * (C₂ * β)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C₁ * (4 * Fintype.card ι * (C₂ * β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hC₁
    _ = _ := by ring

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The hypotheses of
`exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette` hold together at a
curved background, and its conclusion holds there**: at the `2 × 2` matrices, depth `K = k = 1`,
the background of `exists_curved_plaquette_current_depth_one` at the theorem's `ε_*` (a coarse
bond, the plaquette in the plane `(μ₀, ν₀)` not `1` at any site, `ε > 0`).

Exercises: (i) premise satisfiability, jointly, at one curved background; (iii) the curvature,
`ε > 0` and a coarse bond in the same example. Not (ii). NOT shown: `ε_J > 0`, `v ≠ 0`. -/
theorem norm_conjTranspose_pullbackGauge_coarse_mulVec_le_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
                p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
          κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω,
        √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        layerScale L 1 Ω x ^ 3 * ‖euclideanField (Qbᴴ *ᵥ (((Qb *
          (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ - Wb) *ᵥ v)) (x, ν)‖ ≤ Kc * β := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun Kc h ↦ ?_
  refine h.2.elim fun εs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.1 proj
  exact ⟨Kc, h.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le hεs hW εJ hJ0
      hJs hJ⟩

end Witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_pair_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_pair_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_towerLevelLineSumMatrix_apply_le_of_pair'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_towerLevelLineSumMatrix_apply_le_of_pair

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_conjTranspose_mulVec_le_of_pair'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_conjTranspose_mulVec_le_of_pair

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_conjTranspose_mulVec_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_conjTranspose_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_sq_sub_mulVec_le_of_blockNorm_scale'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_sum_norm_sq_sub_mulVec_le_of_blockNorm_scale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_coarse_inv_sub_mulVec_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pullbackGauge_coarse_inv_sub_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_conjTranspose_pullbackGauge_coarse_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_conjTranspose_pullbackGauge_coarse_mulVec_le_curved_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_conjTranspose_pullbackGauge_coarse_mulVec_le_curved_witness
end LatticeGauge.Multiscale
