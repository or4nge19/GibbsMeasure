/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinDelta
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MarginalPrecisionBound
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepRightInverse

/-!
# The upper bound `γ₁` of the δ-precision of the block-spin step from a right inverse

T. Bałaban, CMP 102 (1985), 255, (63) needs an upper bound `γ₁` of `C* Δ_k C`. At the block-spin
step of `SmallFieldOneFormBlockSpinDelta`, the soft operator of depth `t + 1` is at most its
penalty `b_t` (`Matrix.PosSemidef.penaltySchurIter_succ_le`), its real form is positive definite
(the uniform coercivity), and the marginal precision is the least energy of the fibre
(`Matrix.dotProduct_marginalPrecision_mulVec_le`). So every right inverse `R` of the next step
`q_{t+1}` with `‖R y‖² ≤ ρ ‖y‖²` gives `Δ_{t+2} ≤ b_t ρ`:

* `exists_dotProduct_marginalPrecision_penaltySchurIter_le_of_mul_eq_one`:
  `⟨y, Δ_{t+2} y⟩ ≤ b_t ρ ‖y‖²`, `b_t = a (L^{t+1})^d / (L^{t+1})⁴`, for every right inverse of
  `q_{t+1}`; with `‖C v‖² ≤ c ‖v‖²` this is `C* Δ_{t+2} C ≤ b_t ρ c`
  (`Matrix.transpose_mul_mul_le_smul_one_of_dotProduct_le`), an upper bound `γ₁` for (63).

* `exists_dotProduct_marginalPrecision_penaltySchurIter_le_uniform`: with the right inverse of
  `exists_rightInverse_blockSumStepMatrix_uniform`, `⟨y, Δ_{t+2} y⟩ ≤ b_t ρ ‖y‖²` with one `ρ`
  depending on `d`, `L`, `A`, `τ`, `b` only, on the towers with the extra volume condition
  `2 R < L N` (`R = stepFrameRadius`) of the ontoness of the steps.

SAID FIRST: the depth `0` (`Δ_1`, with `T_U` in place of a soft step) is not covered.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]

/-- **The upper bound of the δ-precision from a right inverse of the step**: for `L ≥ 2` and a
basis `b` orthonormal for a cyclic `τ` there is `κ₀ > 0`, depending on `d`, `L`, `A`, `τ`, `b`
only, such that under the hypotheses of
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform` (`α₀ ≤ κ₀`), for every `a > 0`,
every `t` with `t + 1 < K` and every right inverse `R` of the step `q_{t+1}` with
`‖R y‖² ≤ ρ ‖y‖²`, the δ-precision `Δ_{t+2} = M(Re D_{t+1}, q_{t+1})` satisfies
`⟨y, Δ_{t+2} y⟩ ≤ b_t ρ ‖y‖²`, `b_t = a (L^{t+1})^d / (L^{t+1})⁴`. -/
theorem exists_dotProduct_marginalPrecision_penaltySchurIter_le_of_mul_eq_one
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ i ≤ K,
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ t, t + 1 < K →
      ∀ (R : Matrix (levelCoordIndex ι κ L N (K - (t + 1)))
        (levelCoordIndex ι κ L N (K - (t + 1 + 1))) ℝ) (ρ : ℝ),
      blockSumStepMatrix b U (t + 1) * R = 1 → (∀ y, (R *ᵥ y) ⬝ᵥ (R *ᵥ y) ≤ ρ * (y ⬝ᵥ y)) →
      ∀ y, y ⬝ᵥ (Matrix.marginalPrecision ((Matrix.penaltySchurIter
          (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
          ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
          (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
          (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
          (t + 1)).map Complex.re) (blockSumStepMatrix b U (t + 1)) *ᵥ y) ≤
        a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 * ρ * (y ⬝ᵥ y) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform (ι := ι) hL hτ hb
  refine ⟨κ₀, hκ₀, fun N K _ hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha t ht R ρ hQR hR y ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hT := (posSemidef_multiscaleOneFormOperator univ
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q ha.le (L := L) (k := K - i)
    (Ω := fun _ ↦ univ)).submatrix (levelCoordEquivBondOn ι κ L N K)
  have hbs : ∀ t : ℕ, 0 ≤ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 :=
    fun t ↦ by positivity
  have hD := hT.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
    (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) hbs (t + 1)
  have hle := hT.penaltySchurIter_succ_le (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
    (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) hbs t
  have hP := Matrix.posDef_map_re_add_smul_transpose_mul hD.isHermitian (by positivity)
    (H N K hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha (t + 1) ht.le)
    (blockSumStepMatrix b U (t + 1)) le_rfl
  rw [zero_smul, add_zero] at hP
  refine Matrix.dotProduct_marginalPrecision_mulVec_le_mul_of_mul_eq_one hP (hbs t)
    (fun x ↦ ?_) hQR hR y
  have h := (Matrix.le_iff.1 hle).dotProduct_mulVec_nonneg (fun j ↦ (x j : ℂ))
  have h' := (RCLike.nonneg_iff.1 h).1
  rw [sub_mulVec, dotProduct_sub, map_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    RCLike.smul_re, re_star_dotProduct_ofReal_self, re_star_dotProduct_mulVec_ofReal] at h'
  exact sub_nonneg.1 h'

/-- **The right inverse of the step exists at every admissible field** (the hypothesis of
`exists_dotProduct_marginalPrecision_penaltySchurIter_le_of_mul_eq_one` is satisfiable): under
the hypotheses of `exists_isUnit_det_blockSumStepMatrix`, every step `q_s`, `s < K`, has a right
inverse `R` with `‖R y‖² ≤ ρ ‖y‖²` for some `ρ`; this `ρ` depends on the volume and the field. -/
theorem exists_rightInverse_blockSumStepMatrix (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₁ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      2 * stepFrameRadius ι L < L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₁ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ s < K, ∃ (R : Matrix (levelCoordIndex ι κ L N (K - s))
        (levelCoordIndex ι κ L N (K - (s + 1))) ℝ) (ρ : ℝ),
        blockSumStepMatrix b U s * R = 1 ∧ ∀ y, (R *ᵥ y) ⬝ᵥ (R *ᵥ y) ≤ ρ * (y ⬝ᵥ y) := by
  obtain ⟨κ₁, hκ₁, Hq⟩ := exists_isUnit_det_blockSumStepMatrix (ι := ι) (A := A) hL hb
  exact ⟨κ₁, hκ₁, fun N K _ hN hNR U α₀ h0 h1 hU s hs ↦
    Matrix.exists_mul_eq_one_and_dotProduct_mulVec_le (Hq N K hN hNR U α₀ h0 h1 hU s hs)⟩

/-- **The upper bound of the δ-precision, uniform in the volume, the level and the field**: for
`L ≥ 2` and a basis `b` orthonormal for a cyclic `τ` there are `κ₀ > 0` and `ρ ≥ 0`, depending on
`d`, `L`, `A`, `τ`, `b` only, such that on every tower with `2 ((2d + 3) L + 1) ≤ L N` and
`2 R < L N` (`R = stepFrameRadius ι L`), at every `U` with plaquettes within `α₀ L^{-2K}` of `1`,
`0 ≤ α₀ ≤ κ₀`, for every level `i ≤ K`, every `a > 0` and every `t` with `t + 1 < K`, the
δ-precision `Δ_{t+2} = M(Re D_{t+1}, q_{t+1})` satisfies `⟨y, Δ_{t+2} y⟩ ≤ b_t ρ ‖y‖²`,
`b_t = a (L^{t+1})^d / (L^{t+1})⁴`
(`exists_dotProduct_marginalPrecision_penaltySchurIter_le_of_mul_eq_one` at the right inverse of
`exists_rightInverse_blockSumStepMatrix_uniform`). -/
theorem exists_dotProduct_marginalPrecision_penaltySchurIter_le_uniform
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * stepFrameRadius ι L < L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ i ≤ K,
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ t, t + 1 < K →
      ∀ y, y ⬝ᵥ (Matrix.marginalPrecision ((Matrix.penaltySchurIter
          (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
          ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
          (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
          (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
          (t + 1)).map Complex.re) (blockSumStepMatrix b U (t + 1)) *ᵥ y) ≤
        a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 * ρ * (y ⬝ᵥ y) := by
  obtain ⟨κ₀, hκ₀, H⟩ :=
    exists_dotProduct_marginalPrecision_penaltySchurIter_le_of_mul_eq_one (ι := ι) hL hτ hb
  obtain ⟨κ₁, hκ₁, ρ, hρ, HR⟩ :=
    exists_rightInverse_blockSumStepMatrix_uniform (ι := ι) (κ := κ) hL hτ hb
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, ρ, hρ,
    fun N K _ hN hNR U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha t ht y ↦ ?_⟩
  obtain ⟨R, hqR, hR⟩ := HR N K hN hNR U α₀ h0 (h1.trans (min_le_right _ _)) hU (t + 1) ht
  exact H N K hN U α₀ h0 (h1.trans (min_le_left _ _)) hU i hi Q' Q hQ' hQ a ha t ht R ρ hqR hR y

end LatticeGauge

/-- info:
'LatticeGauge.exists_dotProduct_marginalPrecision_penaltySchurIter_le_uniform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_dotProduct_marginalPrecision_penaltySchurIter_le_uniform

/-- info:
'LatticeGauge.exists_dotProduct_marginalPrecision_penaltySchurIter_le_of_mul_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_dotProduct_marginalPrecision_penaltySchurIter_le_of_mul_eq_one

/-- info:
'LatticeGauge.exists_rightInverse_blockSumStepMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_rightInverse_blockSumStepMatrix
