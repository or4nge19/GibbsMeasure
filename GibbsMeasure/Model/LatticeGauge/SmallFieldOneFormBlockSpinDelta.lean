/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinDet
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepOnto
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedLogDet

/-!
# The δ-function normaliser of the block-spin step, with `γ₀` from the soft chain

T. Bałaban, CMP 102 (1985), 255, (61) and (63) at the print's normaliser `Z^{(k)}(Λ, U)`: the
Gaussian integral `∫ dB δ(Q₁ B) δ_Ax(B) e^{-⟨B, Δ_k B⟩/2}` of CMP 99 (1985), 389, (3.155), with
the δ-precision `Δ_k = (Q G₁ Q*)⁻¹ - a`, `G₁ = (D + a Q*Q)⁻¹`, `D` the soft operator of the
previous level ((3.156); the term `D^{(2)}` of (3.155)–(3.156), from the non-Gaussian part, is
not included). On the carrier, at the iterated block-spin operator
`D_s = penaltySchurIter T_U P b s` of `SmallFieldOneFormBlockSpinTower` (one-step averages
`P_t = blockSumStepMatrix b U t` at the carrier's averaging `contourFamily`, CMP 109 (0.4): a
READING, DATA-ID), the δ-precision of depth `s + 1` is the marginal precision
`Δ_{s+1} = M(Re D_s, q_s)` of the real form of `D_s` along the real step `q_s`
(`Matrix.marginalPrecision`; the fields of the print are real), and `Z^{(s+1)}` is
`Matrix.logConstrainedGaussian Δ_{s+1} Q₁` for the constraint `Q₁` of the integration (the
stacked `(Q₁, Ax)` of the print is one surjective constraint).

* `exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix`: **the lower
  bound `γ₀` derived from the soft chain**: `Δ_{s+1}` is symmetric and `γ₀ ‖y‖² ≤ ⟨y, Δ_{s+1} y⟩`
  on the real fields, `γ₀` the constant of the uniform coercivity of the soft operator `D_{s+1}`
  (`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform`): soft below hard,
  `D_{s+1} = penaltySchur D_s P_s b_s ≤ Δ_{s+1}` on the real fields
  (`Matrix.mul_dotProduct_le_marginalPrecision_of_penaltySchur`), the steps being onto
  (`exists_isUnit_det_blockSumStepMatrix`). The constants and the exponential factor do not
  depend on `N`, `K`, the level `i`, `s` or the field (CMP 99, p. 428: `C*Δ_k C ≥ γ₀`
  independent of `k` and `U`, proved there at `U = 1` by CMP 96 Lemma 2.4).
* `exists_marginalPrecision_penaltySchurIter_eq_inv_sub`: **the print's form**
  `Δ_{s+1} = (q_s G₁ q_sᵀ)⁻¹ - b_s`, `G₁ = (Re D_s + b_s q_sᵀ q_s)⁻¹`, the regulated real form
  positive definite (`Matrix.marginalPrecision_eq_inv_sub_smul`).
* `exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_eq`: **(63) at
  `Z^{(s+1)}`**: for every surjective constraint `Q₁` and basis `C` of its kernel, `C* Δ_{s+1} C`
  is positive definite and for every upper bound `γ₁` the logarithm of the normaliser is the
  Jacobian of the elimination, the resolvent integral, the constant `-(N/2) log 2γ₁` and the
  trace series.
* `exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_sub_eq`: **(61) with (63)**
  between two fields `U`, `U₀` of the class (the print's pair `U`, `1`), the constants cancelled.
* `exists_mul_dotProduct_le_marginalPrecision_blockSumStepMatrix_fin_one`: the
  witness of the lower bound in one dimension for `U(2)` at every field.

SAID FIRST: the print's term of order zero in (63) is the operator `-½ C*Δ_k C`; the identity
holds with the constant `-(N/2) log 2γ₁` there
(`Matrix.PosDef.neg_half_log_det_eq_sub_half_trace_iff`). The upper bound `γ₁` is a binder:
every bound gives the identity and one exists
(`Matrix.IsHermitian.le_sum_abs_eigenvalues_smul_one`); it is not derived uniformly in the
volume.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]

/-- **The lower bound `γ₀` of the δ-precision of the block-spin step, derived from the soft
chain** (T. Bałaban, CMP 99 (1985), 389, p. 428: `C*Δ_k C ≥ γ₀ > 0` independent of `k` and `U`):
for `L ≥ 2` and a basis `b` orthonormal for a cyclic `τ` there are `κ₀ > 0`, `K₀ > 0` and
`E ≥ 0`, depending on `d`, `L`, `A`, `τ`, `b` only, such that under the hypotheses of
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform` and `2 R < L N`, for every `a > 0`
and `s < K` the δ-precision `Δ_{s+1} = M(Re D_s, q_s)` of the soft operator `D_s` along the step
`q_s = blockSumStepMatrix b U s` is symmetric and
`((L^{s+1})⁴ / (L^{s+1})^d e^{2 E α₀ / (L² - 1)} (a⁻¹ ∑_{t ≤ s} L^{-2t}
  + L^{-2(s+1)} K₀ (1 + a⁻¹) m²))⁻¹ ‖y‖² ≤ ⟨y, Δ_{s+1} y⟩`, `m = L^{K-i}`, on the real fields:
the constant of the soft operator `D_{s+1} ≤ Δ_{s+1}`. -/
theorem exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K₀ > 0, ∃ E : ℝ, 0 ≤ E ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ a : ℝ, 0 < a → ∀ s < K,
      ∀ Δ : Matrix (levelCoordIndex ι κ L N (K - (s + 1)))
        (levelCoordIndex ι κ L N (K - (s + 1))) ℝ,
      Δ = Matrix.marginalPrecision ((Matrix.penaltySchurIter
          (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
          ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
          (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
          (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
          s).map Complex.re) (blockSumStepMatrix b U s) →
      Δᵀ = Δ ∧ ∀ y : levelCoordIndex ι κ L N (K - (s + 1)) → ℝ,
        (((L : ℝ) ^ (s + 1)) ^ 4 / ((L : ℝ) ^ (s + 1)) ^ Fintype.card ι *
          (Real.exp (2 * E * α₀ / ((L : ℝ) ^ 2 - 1)) *
            (a⁻¹ * ∑ t ∈ range (s + 1), (1 / (L : ℝ) ^ 2) ^ t +
              (1 / (L : ℝ) ^ 2) ^ (s + 1) * (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2))))⁻¹ *
            (y ⬝ᵥ y) ≤ y ⬝ᵥ (Δ *ᵥ y) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform (ι := ι) hL hτ hb
  obtain ⟨κ₁, hκ₁, Hq⟩ := exists_isUnit_det_blockSumStepMatrix (ι := ι) (A := A) hL hb
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, K₀, hK₀, E, hE,
    fun N K _ hN hNR U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs Δ hΔ ↦ ?_⟩
  subst hΔ
  have h1a : α₀ ≤ κ₀ := h1.trans (min_le_left _ _)
  have h1b : α₀ ≤ κ₁ := h1.trans (min_le_right _ _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hT := (posSemidef_multiscaleOneFormOperator univ
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q ha.le (L := L) (k := K - i)
    (Ω := fun _ ↦ univ)).submatrix (levelCoordEquivBondOn ι κ L N K)
  have hbs : ∀ t : ℕ, 0 ≤ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 :=
    fun t ↦ by positivity
  have hD := hT.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
    (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) hbs s
  have hq := Hq N K hN hNR U α₀ h0 h1b hU s hs
  refine ⟨Matrix.transpose_marginalPrecision hD.isHermitian.transpose_map_re, fun y ↦ ?_⟩
  exact Matrix.mul_dotProduct_le_marginalPrecision_of_penaltySchur hD _ (hbs s)
    (by positivity) (H N K hN U α₀ h0 h1a hU i hi Q' Q hQ' hQ a ha s hs.le)
    (fun w ↦ by
      have h := H N K hN U α₀ h0 h1a hU i hi Q' Q hQ' hQ a ha (s + 1) hs w
      rwa [Matrix.penaltySchurIter_succ] at h) hq y

/-- **The δ-precision of the block-spin step in the print's form** (T. Bałaban, CMP 99 (1985),
389, (3.156): `Δ_k = (Q G₁ Q*)⁻¹ - a`, `G₁ = (D + a Q*Q)⁻¹`): under the hypotheses of
`exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix`, for every
`a > 0` and `s < K` the regulated real form `Re D_s + b_s q_sᵀ q_s` is positive definite and
`Δ_{s+1} = M(Re D_s, q_s) = (q_s (Re D_s + b_s q_sᵀ q_s)⁻¹ q_sᵀ)⁻¹ - b_s`,
`b_s = a (L^{s+1})^d / (L^{s+1})⁴` the penalty of the step. -/
theorem exists_marginalPrecision_penaltySchurIter_eq_inv_sub
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N],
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
      ∀ a : ℝ, 0 < a → ∀ s < K,
      ∀ D : Matrix (levelCoordIndex ι κ L N (K - s)) (levelCoordIndex ι κ L N (K - s)) ℝ,
      D = (Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
          ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
          (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
          (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
          s).map Complex.re →
      (D + (a * ((L : ℝ) ^ (s + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (s + 1)) ^ 4) •
          ((blockSumStepMatrix b U s)ᵀ * blockSumStepMatrix b U s)).PosDef ∧
        Matrix.marginalPrecision D (blockSumStepMatrix b U s) =
          (blockSumStepMatrix b U s *
              (D + (a * ((L : ℝ) ^ (s + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (s + 1)) ^ 4) •
                ((blockSumStepMatrix b U s)ᵀ * blockSumStepMatrix b U s))⁻¹ *
              (blockSumStepMatrix b U s)ᵀ)⁻¹ -
            (a * ((L : ℝ) ^ (s + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (s + 1)) ^ 4) •
              (1 : Matrix (levelCoordIndex ι κ L N (K - (s + 1)))
                (levelCoordIndex ι κ L N (K - (s + 1))) ℝ) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform (ι := ι) hL hτ hb
  obtain ⟨κ₁, hκ₁, Hq⟩ := exists_isUnit_det_blockSumStepMatrix (ι := ι) (A := A) hL hb
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁,
    fun N K _ hN hNR U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs D hD ↦ ?_⟩
  subst hD
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hT := (posSemidef_multiscaleOneFormOperator univ
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q ha.le (L := L) (k := K - i)
    (Ω := fun _ ↦ univ)).submatrix (levelCoordEquivBondOn ι κ L N K)
  have hbs : ∀ t : ℕ, 0 ≤ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4 :=
    fun t ↦ by positivity
  have hDs := hT.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
    (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) hbs s
  have hP := Matrix.posDef_map_re_add_smul_transpose_mul hDs.isHermitian (by positivity)
    (H N K hN U α₀ h0 (h1.trans (min_le_left _ _)) hU i hi Q' Q hQ' hQ a ha s hs.le)
    (blockSumStepMatrix b U s) (hbs s)
  exact ⟨hP, Matrix.marginalPrecision_eq_inv_sub_smul hP
    (Hq N K hN hNR U α₀ h0 (h1.trans (min_le_right _ _)) hU s hs)⟩

/-- **T. Bałaban, CMP 102 (1985), 255, (63), at the δ-function normaliser `Z^{(s+1)}` of the
block-spin step**: under the hypotheses of
`exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix`, for every
`a > 0`, `s < K`, every surjective constraint `Q₁` of the fields of depth `s + 1` and every basis
`C` of its kernel (`k ⊕ m` in bijection with the coordinates; the print's parametrisation
`B = C B̃`), the form
`C* Δ_{s+1} C` is positive definite (from `γ₀`) and for every `γ₁` with `C* Δ_{s+1} C ≤ γ₁`,
`log Z(Δ_{s+1}, Q₁) = (n - m)/2 log 2π - ½ log det (Q₁ Q₁ᵀ) + ½ log det (Cᵀ C)
  + ½ ∫₀^{2γ₁} Tr (C* Δ C + x)⁻¹ dx - (N/2) log 2γ₁
  + ∑_{j ≥ 0} (-1)^{j+1} / (2 (j + 1)) (2γ₁)^{-(j+1)} Tr (C* Δ C)^{j+1}`, `N = card k`. -/
theorem exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_eq {k m : Type*}
    [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N],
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
      ∀ a : ℝ, 0 < a → ∀ s < K,
      ∀ Δ : Matrix (levelCoordIndex ι κ L N (K - (s + 1)))
        (levelCoordIndex ι κ L N (K - (s + 1))) ℝ,
      Δ = Matrix.marginalPrecision ((Matrix.penaltySchurIter
          (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
          ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
          (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
          (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
          s).map Complex.re) (blockSumStepMatrix b U s) →
      ∀ (Q₁ : Matrix m (levelCoordIndex ι κ L N (K - (s + 1))) ℝ)
        (C : Matrix (levelCoordIndex ι κ L N (K - (s + 1))) k ℝ),
      Nonempty (k ⊕ m ≃ levelCoordIndex ι κ L N (K - (s + 1))) →
      Q₁ * C = 0 → IsUnit (Cᵀ * C).det → IsUnit (Q₁ * Q₁ᵀ).det →
      (Cᵀ * Δ * C).PosDef ∧ ∀ γ₁ : ℝ, Cᵀ * Δ * C ≤ γ₁ • (1 : Matrix k k ℝ) →
        Matrix.logConstrainedGaussian Δ Q₁ =
          ((Fintype.card (levelCoordIndex ι κ L N (K - (s + 1))) : ℝ) - Fintype.card m) / 2 *
              Real.log (2 * Real.pi) - Real.log (Q₁ * Q₁ᵀ).det / 2 +
            Real.log (Cᵀ * C).det / 2 +
            ((1 / 2) * (∫ x in (0 : ℝ)..2 * γ₁,
                trace ((Cᵀ * Δ * C + x • (1 : Matrix k k ℝ))⁻¹)) -
              Fintype.card k / 2 * Real.log (2 * γ₁) +
              ∑' j : ℕ, (-1) ^ (j + 1) / (2 * ((j : ℝ) + 1)) * (2 * γ₁)⁻¹ ^ (j + 1) *
                trace ((Cᵀ * Δ * C) ^ (j + 1))) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix (ι := ι) hL hτ
      hb
  refine ⟨κ₀, hκ₀, fun N K _ hN hNR U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs Δ hΔ Q₁ C ⟨e⟩ hQC hC
    hQ₁ ↦ ?_⟩
  obtain ⟨hsym, hlow⟩ := H N K hN hNR U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs Δ hΔ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hX := Matrix.posDef_transpose_mul_mul_of_mul_dotProduct_le hsym (by positivity) hlow hC
  exact ⟨hX, fun γ₁ hγ ↦ Matrix.logConstrainedGaussian_eq_integral_add_tsum e hQC hC hQ₁ hX hγ⟩

/-- **T. Bałaban, CMP 102 (1985), 255, (61) with (63), at the δ-function normalisers of the
block-spin step at two fields** (the print's pair `U`, `1`): under the hypotheses of
`exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix` at two fields
`U`, `U₀` (the same `α₀`), for every `a > 0`, `s < K`, surjective constraints `Q₁`, `Q₁₀` of the
fields of depth `s + 1` with bases `C`, `C₀` of their kernels and every common bound `γ₁` of
`C* Δ_{s+1}(U) C` and `C₀* Δ_{s+1}(U₀) C₀`, the constants cancel:
`log Z(Δ_{s+1}(U), Q₁) - log Z(Δ_{s+1}(U₀), Q₁₀)` is the difference of the Jacobians of the
elimination plus `½ ∫₀^{2γ₁} Tr ((X + x)⁻¹ - (X₀ + x)⁻¹) dx
  + ∑_{j ≥ 0} (-1)^{j+1} / (2 (j + 1)) (2γ₁)^{-(j+1)} Tr (X^{j+1} - X₀^{j+1})`,
`X = C* Δ_{s+1}(U) C`, `X₀ = C₀* Δ_{s+1}(U₀) C₀`. -/
theorem exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_sub_eq {k m : Type*}
    [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * stepFrameRadius ι L < L * N →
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
      ∀ Δ Δ₀ : Matrix (levelCoordIndex ι κ L N (K - (s + 1)))
        (levelCoordIndex ι κ L N (K - (s + 1))) ℝ,
      Δ = Matrix.marginalPrecision ((Matrix.penaltySchurIter
          (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
          ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
          (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom)
          (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
          s).map Complex.re) (blockSumStepMatrix b U s) →
      Δ₀ = Matrix.marginalPrecision ((Matrix.penaltySchurIter
          (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
          ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U₀ l)) Q₀' Q₀ a).submatrix
              (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
          (fun t ↦ (blockSumStepMatrix b U₀ t).map Complex.ofRealHom)
          (fun t ↦ a * ((L : ℝ) ^ (t + 1)) ^ Fintype.card ι / ((L : ℝ) ^ (t + 1)) ^ 4)
          s).map Complex.re) (blockSumStepMatrix b U₀ s) →
      ∀ (Q₁ Q₁₀ : Matrix m (levelCoordIndex ι κ L N (K - (s + 1))) ℝ)
        (C C₀ : Matrix (levelCoordIndex ι κ L N (K - (s + 1))) k ℝ),
      Nonempty (k ⊕ m ≃ levelCoordIndex ι κ L N (K - (s + 1))) → Q₁ * C = 0 → Q₁₀ * C₀ = 0 →
      IsUnit (Cᵀ * C).det → IsUnit (C₀ᵀ * C₀).det →
      IsUnit (Q₁ * Q₁ᵀ).det → IsUnit (Q₁₀ * Q₁₀ᵀ).det → ∀ γ₁ : ℝ,
      Cᵀ * Δ * C ≤ γ₁ • (1 : Matrix k k ℝ) → C₀ᵀ * Δ₀ * C₀ ≤ γ₁ • (1 : Matrix k k ℝ) →
        Matrix.logConstrainedGaussian Δ Q₁ - Matrix.logConstrainedGaussian Δ₀ Q₁₀ =
          (-(Real.log (Q₁ * Q₁ᵀ).det / 2) + Real.log (Cᵀ * C).det / 2) -
              (-(Real.log (Q₁₀ * Q₁₀ᵀ).det / 2) + Real.log (C₀ᵀ * C₀).det / 2) +
            ((1 / 2) * (∫ x in (0 : ℝ)..2 * γ₁, trace ((Cᵀ * Δ * C + x • (1 : Matrix k k ℝ))⁻¹ -
                (C₀ᵀ * Δ₀ * C₀ + x • (1 : Matrix k k ℝ))⁻¹)) +
              ∑' j : ℕ, (-1) ^ (j + 1) / (2 * ((j : ℝ) + 1)) * (2 * γ₁)⁻¹ ^ (j + 1) *
                trace ((Cᵀ * Δ * C) ^ (j + 1) - (C₀ᵀ * Δ₀ * C₀) ^ (j + 1))) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix (ι := ι) hL hτ
      hb
  refine ⟨κ₀, hκ₀, fun N K _ hN hNR U U₀ α₀ h0 h1 hU hU₀ i hi Q' Q₀' Q Q₀ hQ' hQ hQ₀' hQ₀ a ha s
    hs Δ Δ₀ hΔ hΔ₀ Q₁ Q₁₀ C C₀ ⟨e⟩ hQC hQC₀ hC hC₀ hQ₁ hQ₁₀ γ₁ hγ hγ₀ ↦ ?_⟩
  obtain ⟨hsym, hlow⟩ := H N K hN hNR U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha s hs Δ hΔ
  obtain ⟨hsym₀, hlow₀⟩ := H N K hN hNR U₀ α₀ h0 h1 hU₀ i hi Q₀' Q₀ hQ₀' hQ₀ a ha s hs Δ₀ hΔ₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hX := Matrix.posDef_transpose_mul_mul_of_mul_dotProduct_le hsym (by positivity) hlow hC
  have hX₀ := Matrix.posDef_transpose_mul_mul_of_mul_dotProduct_le hsym₀ (by positivity) hlow₀
    hC₀
  exact Matrix.logConstrainedGaussian_sub_eq_integral_add_tsum e hQC hQC₀ hC hC₀ hQ₁ hQ₁₀ hX hX₀
    hγ hγ₀

section Witness

open scoped Matrix.Norms.L2Operator

/-- **Witness of the lower bound at every field**: in one dimension (no plaquettes), on the towers
`(ℤ/2^K 17)¹` for `U(2)` with the trace `re tr` and the Hermitian coordinates, for every field
`U`, every level `i ≤ K`, `a > 0` and `s < K`, the δ-precision `Δ_{s+1}` is symmetric with the
lower bound of `exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix`
at `α₀ = 0`. -/
theorem exists_mul_dotProduct_le_marginalPrecision_blockSumStepMatrix_fin_one :
    ∃ K₀ > 0, ∃ E : ℝ, 0 ≤ E ∧ ∀ (K : ℕ)
      (U : LatticeLink (Fin 1 → ZMod (towerSize 2 17 K)) (Fin 1) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)), ∀ i ≤ K,
      ∀ (Q' : Matrix ((Fin 1 → ZMod (towerSize 2 17 K)) × (Fin 2 × Fin 2))
          ((Fin 1 → ZMod (towerSize 2 17 K)) × (Fin 2 × Fin 2)) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (Fin 1 → ZMod (towerSize 2 17 K))) 2 (K - i)
          (fun _ ↦ univ) × (Fin 2 × Fin 2))
          (((Fin 1 → ZMod (towerSize 2 17 K)) × Fin 1) × (Fin 2 × Fin 2)) ℂ),
      Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner 2 (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) K)
          (levelSiteBasis (Matrix.hermitianBasis (n := Fin 2)) i)
          (towerGaugeAverage contourFamily U i) (towerIndex 2 17 K i r.1, r.2) p : ℝ) : ℂ)
        else 0) →
      Q = Matrix.of (fun r p ↦ (((((2 : ℕ) : ℝ) ^ (K - i)) ^ Fintype.card (Fin 1) *
        LinearMap.toMatrix (levelBasis (Matrix.hermitianBasis (n := Fin 2)) K)
          (levelBasis (Matrix.hermitianBasis (n := Fin 2)) i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex 2 17 K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
      ∀ a : ℝ, 0 < a → ∀ s < K,
      ∀ Δ : Matrix (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 17 (K - (s + 1)))
        (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 17 (K - (s + 1))) ℝ,
      Δ = Matrix.marginalPrecision ((Matrix.penaltySchurIter
          (X := fun t ↦ levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 17 (K - t))
          ((multiscaleOneFormOperator univ 2 (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2))
              (reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
              (reTrace_hermitianBasis_mul (Fin 2)) (U l)) Q' Q a).submatrix
              (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 17 K)
              (levelCoordEquivBondOn (Fin 1) (Fin 2 × Fin 2) 2 17 K))
          (fun t ↦ (blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2)) U t).map
            Complex.ofRealHom)
          (fun t ↦ a * (((2 : ℕ) : ℝ) ^ (t + 1)) ^ Fintype.card (Fin 1) /
            (((2 : ℕ) : ℝ) ^ (t + 1)) ^ 4) s).map Complex.re)
          (blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2)) U s) →
      Δᵀ = Δ ∧ ∀ y,
        ((((2 : ℕ) : ℝ) ^ (s + 1)) ^ 4 / (((2 : ℕ) : ℝ) ^ (s + 1)) ^ Fintype.card (Fin 1) *
          (Real.exp (2 * E * 0 / (((2 : ℕ) : ℝ) ^ 2 - 1)) *
            (a⁻¹ * ∑ t ∈ range (s + 1), (1 / ((2 : ℕ) : ℝ) ^ 2) ^ t +
              (1 / ((2 : ℕ) : ℝ) ^ 2) ^ (s + 1) *
                (K₀ * (1 + a⁻¹) * (((2 : ℕ) : ℝ) ^ (K - i)) ^ 2))))⁻¹ *
            (y ⬝ᵥ y) ≤ y ⬝ᵥ (Δ *ᵥ y) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, E, hE, H⟩ :=
    exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix
      (ι := Fin 1) (L := 2) le_rfl (τ := reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
      (b := Matrix.hermitianBasis (n := Fin 2)) (reTrace_hermitianBasis_mul (Fin 2))
  exact ⟨K₀, hK₀, E, hE, fun K U i hi Q' Q hQ' hQ a ha s hs Δ hΔ ↦
    H 17 K (by simp) (by simp [stepFrameRadius]) U 0 le_rfl hκ₀.le
      (fun p ↦ absurd p.dir1_lt_dir2 (by
        rw [Subsingleton.elim p.dir1 p.dir2]
        exact lt_irrefl _)) i hi Q' Q hQ' hQ a ha s hs Δ hΔ⟩

end Witness

end LatticeGauge

/-- info:
'LatticeGauge.exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_mul_dotProduct_le_marginalPrecision_penaltySchurIter_blockSumStepMatrix

/-- info:
'LatticeGauge.exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_eq

/-- info:
'LatticeGauge.exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_sub_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_logConstrainedGaussian_marginalPrecision_penaltySchurIter_sub_eq

/-- info:
'LatticeGauge.exists_mul_dotProduct_le_marginalPrecision_blockSumStepMatrix_fin_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mul_dotProduct_le_marginalPrecision_blockSumStepMatrix_fin_one

/-- info:
'LatticeGauge.exists_marginalPrecision_penaltySchurIter_eq_inv_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_marginalPrecision_penaltySchurIter_eq_inv_sub
