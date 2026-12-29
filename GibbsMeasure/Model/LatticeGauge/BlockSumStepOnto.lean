/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinTower
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerInverse
public import GibbsMeasure.Model.LatticeGauge.BlockSumBound

/-!
# The steps of the block-sum tower are onto

The step matrices `q_s = blockSumStepMatrix b U s` of the block-sum averages `Q^B` (T. Bałaban,
CMP 99 (1985), 389, (3.15), at the carrier's averaging `contourFamily`, CMP 109 (0.4): a READING,
DATA-ID) are onto, uniformly in the volume, at the backgrounds of the class of the uniform
block-spin coercivity: the hypothesis `q_s q_sᵀ` invertible of the δ-precision `M(D_s, q_s)` of
the soft block-spin chain (`SmallFieldOneFormBlockSpinDelta`).

* `stepBlockSumAverage_surjective`: `Q^B(V) = q(V) - D(V̄) Λ(V)` is onto when the root average
  `q(V)` and the average of gauge functions `Q'(V)` are: for `y` take `q x = y` and `Q' ω = Λ x`;
  then `Q^B (x + D(V) ω) = y` by (L2), `Q^B D = D̄ Q'` (CMP 99 (3.114)).
* `exists_isUnit_det_blockSumStepMatrix`: there is `κ₁ > 0`, depending on `d`, `L`, `A`, `b`
  only, such that on every tower with `2 ((2d + 3) L + 1) ≤ L N` and `2 R < L N`
  (`R = stepFrameRadius`), at every `U` with plaquettes within `α₀ L^{-2K}` of `1`, `α₀ ≤ κ₁`,
  every step matrix `q_s`, `s < K`, has `q_s q_sᵀ` invertible: the plaquettes of every level are
  within `2 α₀` of `1` (`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`), so the root step
  is onto (`exists_surjective_stepAverageDeriv`), the one-step coordinates are differentiable
  (`exists_differentiableAt_stepCoord`), and the step `Q'` is onto as the outer factor of the
  tower average `Q'_{K-(s+1)}(U)`, which has a right inverse
  (`exists_rightInverse_towerGaugeAverage_of_levelPlaquette`).
* `isUnit_det_blockSumStepMatrix_fin_one`: the witness in one dimension for `U(2)` with the
  Hermitian coordinates, at every field.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace LatticeGauge

section Step

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L M : ℕ} [NeZero L]
  [NeZero M]

/-- **The block-sum average is onto when the root average and the average of gauge functions
are**: at a background `V` where the one-step coordinate is differentiable, for a choice of
contours `F`, `Q^B(V) = q(V) - D(V̄) Λ(V)` (T. Bałaban, CMP 99 (1985), 389, (3.15)) is onto if
`q(V)` and `Q'(V)` are: for `y` take `q x = y` and `Q' ω = Λ x`; then `Q^B (x + D(V) ω) = y`
by (L2). -/
theorem stepBlockSumAverage_surjective {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (hV : DifferentiableAt ℝ (stepCoord L M V) 0)
    (hq : Function.Surjective (stepAverageDeriv L M V))
    (hQ' : Function.Surjective (stepGaugeAverage F L M V)) :
    Function.Surjective (stepBlockSumAverage F V) := fun y ↦ by
  obtain ⟨x, hx⟩ := hq y
  obtain ⟨ω, hω⟩ := hQ' (stepContourPotential F L M V x)
  refine ⟨x + gaugeDirection (Pi.single · 1) V ω, ?_⟩
  rw [map_add, stepBlockSumAverage_gaugeDirection hF V hV ω, stepBlockSumAverage_apply, hx, hω,
    sub_add_cancel]

end Step

section Tower

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

/-- **The steps of the block-sum tower are onto**: for `L ≥ 2` and a basis `b` orthonormal for
`τ` there is `κ₁ > 0`, depending on `d`, `L`, `A`, `b` only, such that on every tower with
`2 ((2d + 3) L + 1) ≤ L N` and `2 R < L N` (`R = stepFrameRadius ι L`), at every `U` whose
plaquettes are within `α₀ L^{-2K}` of `1` with `0 ≤ α₀ ≤ κ₁`, every step matrix
`q_s = blockSumStepMatrix b U s`, `s < K`, has `q_s q_sᵀ` invertible. -/
theorem exists_isUnit_det_blockSumStepMatrix (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₁ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      2 * stepFrameRadius ι L < L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₁ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ s < K, IsUnit (blockSumStepMatrix b U s * (blockSumStepMatrix b U s)ᵀ).det := by
  have : FiniteDimensional ℝ (selfAdjoint A) := b.finiteDimensional_of_finite
  obtain ⟨ρ, hρ, Hq⟩ := exists_surjective_stepAverageDeriv (ι := ι) (A := A) L
  obtain ⟨ρd, hρd, Hd⟩ := exists_differentiableAt_stepCoord (ι := ι) (A := A) L
  obtain ⟨κ₂, hκ₂, HJ⟩ := exists_rightInverse_towerGaugeAverage_of_levelPlaquette (A := A)
    (ι := ι) hL hb (isContourChoice_contourFamily (ι := ι))
  set c₀ : ℝ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨min (min (ρ / 4) (ρd / 4)) (min (κ₂ / 2) (1 / (3 * c₀))),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
    fun N K _ hN hNR U α₀ hα₀ hκ hU s hs ↦ ?_⟩
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hκ432 : c₀ * α₀ ≤ 1 / 3 := by
    have h := hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  -- the plaquettes of every level
  have hlev : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        2 * α₀ * ((L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹) ^ 2 := fun j hj p ↦
    norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ432 hU hj p
  have hpl2 : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        2 * α₀ := fun j hj p ↦ by
    refine (hlev j hj p).trans ?_
    have h1 : (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hLR (Nat.sub_le K j)
    have h2 : 0 ≤ (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ := by positivity
    nlinarith [mul_le_mul h1 h1 h2 zero_le_one]
  have hpl : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        ((L : ℝ) ^ 2) ^ (K - j) * (2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) := fun j hj p ↦ by
    refine (hlev j hj p).trans (le_of_eq ?_)
    have e : ((L : ℝ) ^ 2) ^ (K - j) = ((L : ℝ) ^ (K - j)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    ring
  have hLK : ((L : ℝ) ^ K) ≠ 0 := pow_ne_zero _ (by positivity)
  have hBK : 2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 * ((L : ℝ) ^ K) ^ 2 = 2 * α₀ := by field_simp
  have hκ2 : 2 * α₀ ≤ κ₂ := by
    have := hκ.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right L (by omega)) 1))
      hN
  set n := K - (s + 1) with hn
  have hnK : n < K := by omega
  -- the step of the average of gauge functions is onto
  obtain ⟨J, hJ, -⟩ := HJ N K hN' U (2 * α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) (by positivity) hpl
    (by rw [hBK]; exact hκ2) n hnK.le
  have hQ' : Function.Surjective (stepGaugeAverage contourFamily L (towerSize L N n)
      (levelFieldN A L N K U (n + 1))) := by
    have hT : Function.Surjective (towerGaugeAverage contourFamily U n) := fun v ↦
      ⟨J v, by rw [← LinearMap.comp_apply, hJ, LinearMap.id_apply]⟩
    rw [towerGaugeAverage_of_lt contourFamily U hnK] at hT
    intro y
    obtain ⟨x, hx⟩ := hT y
    exact ⟨towerGaugeAverage contourFamily U (n + 1) x, hx⟩
  -- the root step is onto and the one-step coordinates are differentiable
  have hL1 := NeZero.pos L
  have hR : 12 * L + 8 ≤ 2 * stepFrameRadius ι L := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    simp only [stepFrameRadius]
    nlinarith
  have hN12 : 12 < N := by
    by_contra h
    have : L * N ≤ L * 12 := Nat.mul_le_mul_left L (by omega)
    omega
  have hsize : N ≤ towerSize L N n := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos hL1 n)
  have hNn : 2 * stepFrameRadius ι L < L * towerSize L N n :=
    hNR.trans_le (Nat.mul_le_mul_left L hsize)
  have hq := Hq (towerSize L N n) hNn (by omega) (levelFieldN A L N K U (n + 1))
    (show (0 : ℝ) ≤ 2 * α₀ by positivity)
    (by have := hκ.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith)
    (hpl2 (n + 1) (by omega))
  have hV := Hd (towerSize L N n) (levelFieldN A L N K U (n + 1))
    (show (0 : ℝ) ≤ 2 * α₀ by positivity)
    (by have := hκ.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith)
    (hpl2 (n + 1) (by omega))
  have hB := stepBlockSumAverage_surjective (isContourChoice_contourFamily (ι := ι)) _ hV hq hQ'
  have hf : Function.Surjective (stepBlockSumAverage (L := L) (M := towerSize L N n)
      contourFamily (levelFieldN A L N K U (n + 1)) ∘ₗ
        (levelCast ι A L N (by omega : K - s = n + 1)).toLinearMap) :=
    hB.comp (levelCast ι A L N _).surjective
  rw [blockSumStepMatrix, dite_eq_left_of_eq_true (eq_true hs)]
  exact Matrix.isUnit_det_mul_transpose_of_surjective
    (Matrix.mulVecLin_toMatrix_surjective _ _ hf)

section Witness

open scoped Matrix.Norms.L2Operator

/-- **Witness**: in one dimension (no plaquettes), on the towers `(ℤ/2^K N)¹`, `N ≥ 17`, for
`U(2)` with the trace `re tr` and the Hermitian coordinates, at every field `U`, every step matrix
`q_s` of the block-sum tower has `q_s q_sᵀ` invertible. -/
theorem isUnit_det_blockSumStepMatrix_fin_one (N : ℕ) [NeZero N] (hN : 17 ≤ N) (K : ℕ)
    (U : LatticeLink (Fin 1 → ZMod (towerSize 2 N K)) (Fin 1) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) (s : ℕ) (hs : s < K)
    (q : Matrix (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 N (K - (s + 1)))
      (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 N (K - s)) ℝ)
    (hq : q = blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2)) U s) :
    IsUnit (q * qᵀ).det := by
  subst hq
  obtain ⟨κ₁, hκ₁, H⟩ := exists_isUnit_det_blockSumStepMatrix (ι := Fin 1) (L := 2) le_rfl
    (τ := reTrace (Fin 2)) (b := Matrix.hermitianBasis (n := Fin 2))
    (reTrace_hermitianBasis_mul (Fin 2))
  refine H N K (by simp only [Fintype.card_fin]; omega)
    (by simp only [stepFrameRadius, Fintype.card_fin]; omega) U 0 le_rfl hκ₁.le
    (fun p ↦ absurd p.dir1_lt_dir2 (by
      rw [Subsingleton.elim p.dir1 p.dir2]
      exact lt_irrefl _)) s hs

end Witness

end Tower

end LatticeGauge

/-- info:
'LatticeGauge.stepBlockSumAverage_surjective' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumAverage_surjective

/-- info:
'LatticeGauge.exists_isUnit_det_blockSumStepMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isUnit_det_blockSumStepMatrix

/-- info:
'LatticeGauge.isUnit_det_blockSumStepMatrix_fin_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isUnit_det_blockSumStepMatrix_fin_one
