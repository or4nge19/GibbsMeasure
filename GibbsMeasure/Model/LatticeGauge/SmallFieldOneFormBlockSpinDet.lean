/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinTower
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetTraceResolvent
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurDet

/-!
# The Gaussian determinant of the iterated block-spin operator at a background

The iterated block-spin operator `D_s = penaltySchurIter T_U P b s` of the `1`-forms along the
one-step averages `P_t = blockSumStepMatrix b U t` (the carrier's averaging `contourFamily`,
CMP 109 (0.4), a READING of CMP 99 (3.15): DATA-ID, rv80 F2 / rv81) with the penalties
`b_t = a (L^{t+1})^d / (L^{t+1})⁴` satisfies the hypotheses of T. Bałaban, CMP 102 (1985), 255,
(63) with bounds DERIVED, not assumed: `D_{s+1}` is positive definite (the uniform coercivity
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform`) and `D_{s+1} ≤ b_s` (the penalty,
`Matrix.PosSemidef.penaltySchurIter_succ_le`, from `T_U ≥ 0`). So (63) holds at `γ₁ = b_s`, and
the normalised ratio (61) of the Gaussian determinants at two backgrounds of the class (the
print's pair `U`, `1`) is the integral of the difference of the resolvent traces and the series
of the differences of the traces of the powers, the constants cancelled.

SAID FIRST. The print's normaliser `Z^{(k)}(Λ, U)` of CMP 102 (61) is the δ-function Gaussian of
the unit-lattice form `Δ_k` of CMP 99 (3.155)–(3.157) (on the carrier
`Matrix.logConstrainedGaussian`, `Matrix.towerLogNormaliser`); `D_s` is the soft (penalty) chain,
one soft step being `(a⁻¹ + M⁻¹)⁻¹ ≤ M` for the δ-precision `M`: the identities below are (63) and
(61) at the soft chain's determinant, not at the print's `C*Δ_k C`. The localisation of the terms
of (63) (random walk expansions, CMP 99 Theorem 3.10) is not supplied. NO PRINTED COUNTERPART for
the soft chain.

* `exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le`: the bounds;
* `exists_neg_half_log_det_penaltySchurIter_blockSumStepMatrix_eq`: (63) at `D_{s+1}`;
* `exists_half_log_det_sub_half_log_det_penaltySchurIter_blockSumStepMatrix_eq`: (61) with (63);
* `posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le_fin_one`: the witness of the bounds,
  hence of the hypotheses of (63) and (61), in one dimension for `U(2)` with the Hermitian
  coordinates at every field (so at every pair of fields, a non-constant one and `1` among them).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]

/-- **The bounds of CMP 102 (63) at the iterated block-spin operator, derived**: for `L ≥ 2` and
a basis `b` orthonormal for a cyclic `τ` there is `κ₀ > 0`, depending on `d`, `L`, `A`, `τ`, `b`
only, such that under the hypotheses of
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform` (`α₀ ≤ κ₀`), for every `a > 0` and
every `s < K`, `D_{s+1}` is positive definite and `D_{s+1} ≤ b_s`,
`b_s = a (L^{s+1})^d / (L^{s+1})⁴`. -/
theorem exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le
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
      ∀ a : ℝ, 0 < a → ∀ s < K,
        (Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
            ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
                (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
            (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
            (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
            (s + 1)).PosDef ∧
        Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
            ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
                (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
            (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
            (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
            (s + 1) ≤
          (a * ((L : ℝ) ^ (s + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (s + 1)) ^ 4) •
            (1 : Matrix (levelCoordIndex ι κ L N (K - (s + 1)))
              (levelCoordIndex ι κ L N (K - (s + 1))) ℂ) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform (ι := ι) hL hτ hb
  refine ⟨κ₀, hκ₀, fun N K _ hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hT := (posSemidef_multiscaleOneFormOperator univ
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q ha.le (L := L) (k := K - i)
    (Ω := fun _ ↦ univ)).submatrix (levelCoordEquivBondOn ι κ L N K)
  have hbs : ∀ t : ℕ, 0 ≤ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 :=
    fun t ↦ by positivity
  have hpsd := hT.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
    (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) hbs (s + 1)
  refine ⟨hpsd.posDef_iff_isUnit.2 (Matrix.isUnit_of_mul_re_dotProduct_le ?_
    (H N K hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha (s + 1) hs)),
    hT.penaltySchurIter_succ_le (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
      (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) hbs s⟩
  positivity

/-- **T. Bałaban, CMP 102 (1985), 255, (63), at the iterated block-spin operator**: under the
hypotheses of `exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le`, with
`γ₁ = b_s = a (L^{s+1})^d / (L^{s+1})⁴` (DERIVED: `D_{s+1} ≤ b_s`), for `s < K`,
`-(1/2) log det D_{s+1} = (1/2) ∫₀^{2 b_s} Re Tr (D_{s+1} + x)⁻¹ dx - (N/2) log 2 b_s
  + ∑_{n ≥ 0} (-1)^{n+1} / (2 (n + 1)) (2 b_s)^{-(n+1)} Re Tr D_{s+1}^{n+1}`, `N` the number of
the coordinates of level `K - (s + 1)`. -/
theorem exists_neg_half_log_det_penaltySchurIter_blockSumStepMatrix_eq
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
      ∀ a : ℝ, 0 < a → ∀ s < K,
        let D := Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
            ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
                (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
            (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
            (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
            (s + 1)
        let γ₁ := a * ((L : ℝ) ^ (s + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (s + 1)) ^ 4;
        -(1 / 2) * Real.log (RCLike.re D.det) =
          (1 / 2) * (∫ x in (0 : ℝ)..2 * γ₁, RCLike.re (trace ((D + (x : ℂ) • 1)⁻¹))) -
            Fintype.card (levelCoordIndex ι κ L N (K - (s + 1))) / 2 * Real.log (2 * γ₁) +
            ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ₁)⁻¹ ^ (n + 1) *
              RCLike.re (trace (D ^ (n + 1))) := by
  obtain ⟨κ₀, hκ₀, H⟩ := exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le (ι := ι)
    hL hτ hb
  refine ⟨κ₀, hκ₀, fun N K _ hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs ↦ ?_⟩
  obtain ⟨hD, hle⟩ := H N K hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs
  exact hD.neg_half_log_det_eq hle

/-- **The normalised ratio of the Gaussian determinants of the iterated block-spin operator at two
backgrounds** (T. Bałaban, CMP 102 (1985), 255, (61) with (63); the print's pair is `U`, `U₀ = 1`):
under the hypotheses of `exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le` at two
fields `U`, `U₀` (with the same `α₀`), for `s < K` and `γ₁ = b_s`,
`(1/2) log det D_{s+1}(U₀) - (1/2) log det D_{s+1}(U)
  = (1/2) ∫₀^{2 b_s} Re Tr ((D_{s+1}(U) + x)⁻¹ - (D_{s+1}(U₀) + x)⁻¹) dx
    + ∑_{n ≥ 0} (-1)^{n+1} / (2 (n + 1)) (2 b_s)^{-(n+1)}
      Re Tr (D_{s+1}(U)^{n+1} - D_{s+1}(U₀)^{n+1})`:
the constants of (63) cancel, with no hypothesis on `γ₁`. -/
theorem exists_half_log_det_sub_half_log_det_penaltySchurIter_blockSumStepMatrix_eq
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₀ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U₀ p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) → ∀ i ≤ K,
      ∀ (Q' Q₀' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q Q₀ : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      Q₀' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U₀ i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q₀ = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U₀ i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ s < K,
        let D := Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
            ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
                (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
            (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
            (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
            (s + 1)
        let D₀ := Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
            ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U₀ l)) Q₀' Q₀ a).submatrix
                (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
            (fun t ↦ (blockSumStepMatrix b U₀ t).map Complex.ofRealHom)
            (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
            (s + 1)
        let γ₁ := a * ((L : ℝ) ^ (s + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (s + 1)) ^ 4;
        (1 / 2) * Real.log (RCLike.re D₀.det) - (1 / 2) * Real.log (RCLike.re D.det) =
          (1 / 2) * (∫ x in (0 : ℝ)..2 * γ₁,
              RCLike.re (trace ((D + (x : ℂ) • 1)⁻¹ - (D₀ + (x : ℂ) • 1)⁻¹))) +
            ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ₁)⁻¹ ^ (n + 1) *
              RCLike.re (trace (D ^ (n + 1) - D₀ ^ (n + 1))) := by
  obtain ⟨κ₀, hκ₀, H⟩ := exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le (ι := ι)
    hL hτ hb
  refine ⟨κ₀, hκ₀, fun N K _ hN U U₀ α₀ h0 h1 hU hU₀ i hi Q' Q₀' Q Q₀ hQ' hQ hQ₀' hQ₀ a ha s hs ↦
    ?_⟩
  obtain ⟨hD, hle⟩ := H N K hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs
  obtain ⟨hD₀, hle₀⟩ := H N K hN U₀ α₀ h0 h1 hU₀ i hi Q₀' Q₀ hQ₀' hQ₀ a ha s hs
  exact hD.half_log_det_sub_half_log_det_eq hD₀ hle hle₀

section Witness

open scoped Matrix.Norms.L2Operator

/-- **Witness of the bounds at every field**: in one dimension (no plaquettes), on the towers
`(ℤ/2^K 11)¹` for `U(2)` with the trace `re tr` and the Hermitian coordinates, for every field
`U`, every level `i ≤ K`, `a > 0` and `s < K`, `D_{s+1}` is positive definite and
`D_{s+1} ≤ b_s`: the hypotheses of `Matrix.PosDef.neg_half_log_det_eq` and of
`Matrix.PosDef.half_log_det_sub_half_log_det_eq` hold at every field and every pair of fields. -/
theorem posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le_fin_one (K : ℕ)
    (U : LatticeLink (Fin 1 → ZMod (towerSize 2 11 K)) (Fin 1) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) (i : ℕ) (hi : i ≤ K)
    (Q' : Matrix ((Fin 1 → ZMod (towerSize 2 11 K)) × (Fin 2 × Fin 2))
      ((Fin 1 → ZMod (towerSize 2 11 K)) × (Fin 2 × Fin 2)) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (Fin 1 → ZMod (towerSize 2 11 K))) 2 (K - i)
      (fun _ ↦ univ) × (Fin 2 × Fin 2))
      (((Fin 1 → ZMod (towerSize 2 11 K)) × Fin 1) × (Fin 2 × Fin 2)) ℂ)
    (hQ' : Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner 2 (K - i) r.1 = r.1 then
      ((LinearMap.toMatrix (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) K)
        (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) i)
        (towerGaugeAverage contourFamily U i) (towerIndex 2 11 K i r.1, r.2) p : ℝ) : ℂ)
      else 0))
    (hQ : Q = Matrix.of (fun r p ↦ (((((2 : ℕ) : ℝ) ^ (K - i)) ^ Fintype.card (Fin 1) *
      LinearMap.toMatrix (levelBasis (Matrix.hermitianBasis (n := Fin 2)) K)
        (levelBasis (Matrix.hermitianBasis (n := Fin 2)) i)
        (towerBlockSumAverage contourFamily U i)
          (⟨towerIndex 2 11 K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)))
    (a : ℝ) (ha : 0 < a) (s : ℕ) (hs : s < K) :
      (Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 11 (K - t))
          ((multiscaleOneFormOperator univ 2 (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2))
              (reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
              (reTrace_hermitianBasis_mul (Fin 2)) (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 11 K)
              (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 11 K))
          (fun t ↦ (blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2)) U t).map
            Complex.ofRealHom)
          (fun t ↦ a * (((2 : ℕ) : ℝ) ^ (t + 1)) ^ Fintype.card (Fin 1) /
            (((2 : ℕ) : ℝ) ^ (t + 1)) ^ 4) (s + 1)).PosDef ∧
      Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 11 (K - t))
          ((multiscaleOneFormOperator univ 2 (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2))
              (reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
              (reTrace_hermitianBasis_mul (Fin 2)) (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 11 K)
              (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 11 K))
          (fun t ↦ (blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2)) U t).map
            Complex.ofRealHom)
          (fun t ↦ a * (((2 : ℕ) : ℝ) ^ (t + 1)) ^ Fintype.card (Fin 1) /
            (((2 : ℕ) : ℝ) ^ (t + 1)) ^ 4) (s + 1) ≤
        (a * (((2 : ℕ) : ℝ) ^ (s + 1)) ^ Fintype.card (Fin 1) / (((2 : ℕ) : ℝ) ^ (s + 1)) ^ 4) •
          (1 : Matrix (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 11 (K - (s + 1)))
            (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 11 (K - (s + 1))) ℂ) := by
  obtain ⟨κ₀, hκ₀, H⟩ := exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le
    (ι := Fin 1) (L := 2) le_rfl (τ := reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
    (b := Matrix.hermitianBasis (n := Fin 2)) (reTrace_hermitianBasis_mul (Fin 2))
  exact H 11 K (by simp) U 0 le_rfl hκ₀.le
    (fun p ↦ absurd p.dir1_lt_dir2 (by
      rw [Subsingleton.elim p.dir1 p.dir2]
      exact lt_irrefl _)) i hi Q' Q hQ' hQ a ha s hs

end Witness

end LatticeGauge

/-- info:
'LatticeGauge.exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le

/-- info:
'LatticeGauge.exists_neg_half_log_det_penaltySchurIter_blockSumStepMatrix_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_neg_half_log_det_penaltySchurIter_blockSumStepMatrix_eq

/-- info:
'LatticeGauge.exists_half_log_det_sub_half_log_det_penaltySchurIter_blockSumStepMatrix_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_half_log_det_sub_half_log_det_penaltySchurIter_blockSumStepMatrix_eq

/-- info:
'LatticeGauge.posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le_fin_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.posDef_and_penaltySchurIter_blockSumStepMatrix_succ_le_fin_one
