/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormOperator
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurIter
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The block-spin steps at the operator of the `1`-forms with the print's averages

AGAINST THE PRINT'S SETTING, FIRST (inherited from
`exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`): the volumes
`2 ((2 d + 3) L + 1) ≤ L N` on the tori of side `L^K N`; the uniform geometry (all cells of
level `i` of side `m = L^{K-i}`, no Dirichlet condition outside `Ω₀`); backgrounds whose
plaquettes are within `α₀ η²` of `1` at the finest scale `η = L^{-K}`, `α₀ ≤ κ₀`; the fine
operator `T_U` is (3.26) of T. Bałaban, CMP 99 (1985), 389, with the Hessian `Δ(U)` replaced by
its principal part (`Δ'(U)` omitted; the coercivity of the form with `Δ'` is
`exists_forall_le_backgroundHessian_of_plaquette`, a quadratic form, not a matrix). The averages
ARE the print's: `Q'_i(U)` (`towerGaugeAverage contourFamily U i`) at the corners of the cells
and `m^d Q^B_i(U)` (`towerBlockSumAverage contourFamily U i`). NO PRINTED COUNTERPART: the print
states no coercivity of a block-spin step; this is the harmonic coercivity of
`Matrix.penaltySchur` with the coercivity constant `μ = (K₀ (1 + a⁻¹) m²)⁻¹` of `T_U` PROVED.
These statements replace, at the print's averages, the round-four statements at the covariant
model of `GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormBlockSpin` (which stay).

* `exists_inv_add_mul_le_sq_mul_re_penaltySchur_towerGaugeAverage`: for every average `P` with
  `‖P x‖² ≤ c ‖x‖²` and the penalty `β m^{-2}` (the units of the cells of level `i`),
  `(β⁻¹ + c K₀ (1 + a⁻¹))⁻¹ ‖w‖² ≤ m² Re ⟨w, D w⟩`, `D = penaltySchur T_U P (β m^{-2})`, with
  `κ₀`, `K₀` depending on `d`, `L`, `τ`, `b` only: uniformly in `N`, `K`, the level `i`, the
  field and `P`;
* `exists_inv_le_penaltySchurIter_towerGaugeAverage`: the iterated operator
  `Matrix.penaltySchurIter` from `T_U` (read on a tower whose first level is identified with the
  `1`-forms by `e`), for averages with `‖Q_j x‖² ≤ c ‖x‖²`, `0 ≤ c < 1`, and penalties
  `b_j ≥ β > 0`: `(β⁻¹ / (1 - c) + K₀ (1 + a⁻¹) m²)⁻¹ ‖w‖² ≤ Re ⟨w, D_s w⟩` for every number `s`
  of steps.

The contraction `c` of the averages of the next steps is a hypothesis here. At the print's
one-step averages `Q^B(Ū^j)` (at the carrier's averaging `contourFamily`, CMP 109 (0.4): a
READING, DATA-ID) the bound `‖P x‖² ≤ L² L^{-d} (1 + E α₀)² ‖x‖²` is proved in
`GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinTower`
(`exists_re_star_dotProduct_blockSumStepMatrix_mulVec_le`): a contraction in counting norms for
`d ≥ 3` only, so the hypothesis `c < 1` here does not follow from it for `d ≤ 2`; the iterated
statements there at the print's weights, where the constant of one step is below `1` in every `d`
(`exists_inv_le_penaltySchurIter_blockSumStepMatrix`,
`exists_inv_le_penaltySchurIter_blockSumStepMatrix_uniform`), replace the iterated theorem of this
file for those averages.
-/

@[expose] public section

open Finset Matrix

universe u

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]

/-- **The scaled block-spin step at the operator of the `1`-forms with the print's averages**:
there are `κ₀ > 0` and `K₀ > 0`, depending on `d`, `L`, `τ`, `b` only, such that under the
hypotheses of `exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator`, for
every average `P` with `‖P x‖² ≤ c ‖x‖²`, `c ≥ 0`, and every `β > 0`,
`(β⁻¹ + c K₀ (1 + a⁻¹))⁻¹ ‖w‖² ≤ m² Re ⟨w, penaltySchur T_U P (β m^{-2}) w⟩`, `m = L^{K-i}`. -/
theorem exists_inv_add_mul_le_sq_mul_re_penaltySchur_towerGaugeAverage
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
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
      ∀ a : ℝ, 0 < a → ∀ (X : Type u) [Fintype X] [DecidableEq X]
        (P : Matrix X (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ) (c β : ℝ),
        0 ≤ c → 0 < β →
        (∀ x, RCLike.re (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)) ≤ c * RCLike.re (star x ⬝ᵥ x)) →
        ∀ w : X → ℂ,
          (β⁻¹ + c * (K₀ * (1 + a⁻¹)))⁻¹ * RCLike.re (star w ⬝ᵥ w) ≤
            ((L : ℝ) ^ (K - i)) ^ 2 * RCLike.re (star w ⬝ᵥ (penaltySchur
              (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a) P
              (β / ((L : ℝ) ^ (K - i)) ^ 2) *ᵥ w)) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, H⟩ :=
    exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator
      (ι := ι) hL hτ hb
  refine ⟨κ₀, hκ₀, K₀, hK₀,
    fun N K _ hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha X _ _ P c β hc hβ hP w ↦ ?_⟩
  have hm : (0 : ℝ) < ((L : ℝ) ^ (K - i)) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hK : 0 < K₀ * (1 + a⁻¹) := by positivity
  have hμ : 0 < (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ := by positivity
  have hA : ∀ v, (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) := fun v ↦ by
    have h := H N K hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha v
    rw [re_star_dotProduct_self]
    calc (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2
        = (K₀ * (1 + a⁻¹))⁻¹ * ((((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2) := by
          rw [mul_inv, mul_assoc]
      _ ≤ (K₀ * (1 + a⁻¹))⁻¹ * (K₀ * (1 + a⁻¹) * RCLike.re (star v ⬝ᵥ
            (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v))) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK.le)
      _ = _ := inv_mul_cancel_left₀ hK.ne' _
  have h := Matrix.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec
    (div_pos hβ hm) hμ hc hA hP w
  rw [inv_inv] at h
  have e : (β / ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ + c * (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2) =
      ((L : ℝ) ^ (K - i)) ^ 2 * (β⁻¹ + c * (K₀ * (1 + a⁻¹))) := by
    rw [inv_div]
    field_simp
  rw [e, mul_inv] at h
  calc (β⁻¹ + c * (K₀ * (1 + a⁻¹)))⁻¹ * RCLike.re (star w ⬝ᵥ w)
      = ((L : ℝ) ^ (K - i)) ^ 2 * ((((L : ℝ) ^ (K - i)) ^ 2)⁻¹ *
          (β⁻¹ + c * (K₀ * (1 + a⁻¹)))⁻¹ * RCLike.re (star w ⬝ᵥ w)) := by
        rw [mul_assoc (((L : ℝ) ^ (K - i)) ^ 2)⁻¹, mul_inv_cancel_left₀ hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h hm.le

/-- **The iterated block-spin operator from the operator of the `1`-forms with the print's
averages**: with the constants of `exists_inv_add_mul_le_sq_mul_re_penaltySchur_towerGaugeAverage`
and under its hypotheses on the volume, the field and the averages `Q'_i(U)`, `m^d Q^B_i(U)`, for
every tower `X` whose first level is identified with the `1`-forms by `e`, averages with
`‖Q_j x‖² ≤ c ‖x‖²`, `0 ≤ c < 1`, and penalties `b_j ≥ β > 0`, the iterated operator
`D_s = penaltySchurIter (T_U ∘ e) Q b s` has `(β⁻¹ / (1 - c) + K₀ (1 + a⁻¹) m²)⁻¹ ‖w‖² ≤
Re ⟨w, D_s w⟩` for every `s`, uniformly in `s`, `N`, `K`, the level and the field. -/
theorem exists_inv_le_penaltySchurIter_towerGaugeAverage
    (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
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
      ∀ a : ℝ, 0 < a → ∀ (X : ℕ → Type u) [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
        (e : X 0 ≃ BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
        (P : ∀ s, Matrix (X (s + 1)) (X s) ℂ) (bs : ℕ → ℝ) (β c : ℝ), 0 < β → 0 ≤ c → c < 1 →
        (∀ s, β ≤ bs s) →
        (∀ s x, RCLike.re (star (P s *ᵥ x) ⬝ᵥ (P s *ᵥ x)) ≤ c * RCLike.re (star x ⬝ᵥ x)) →
        ∀ s (w : X s → ℂ),
          (β⁻¹ / (1 - c) + K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ *
              RCLike.re (star w ⬝ᵥ w) ≤
            RCLike.re (star w ⬝ᵥ (penaltySchurIter ((multiscaleOneFormOperator univ L (K - i)
              (fun _ ↦ univ) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q
                a).submatrix e e) P bs s *ᵥ w)) := by
  obtain ⟨κ₀, hκ₀, K₀, hK₀, H⟩ :=
    exists_inv_sq_mul_sum_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator
      (ι := ι) hL hτ hb
  refine ⟨κ₀, hκ₀, K₀, hK₀, fun N K _ hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha X _ _ e P bs β c
    hβ hc hc1 hbs hP s w ↦ ?_⟩
  have hm : (0 : ℝ) < ((L : ℝ) ^ (K - i)) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hK : 0 < K₀ * (1 + a⁻¹) := by positivity
  have hμ : 0 < (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ := by positivity
  have hT : ∀ v, (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) := fun v ↦ by
    have h := H N K hN U α₀ h0 h1 hU i hi Q' Q hQ' hQ a ha v
    rw [re_star_dotProduct_self]
    calc (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2
        = (K₀ * (1 + a⁻¹))⁻¹ * ((((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ∑ j, ‖v j‖ ^ 2) := by
          rw [mul_inv, mul_assoc]
      _ ≤ (K₀ * (1 + a⁻¹))⁻¹ * (K₀ * (1 + a⁻¹) * RCLike.re (star v ⬝ᵥ
            (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v))) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hK.le)
      _ = _ := inv_mul_cancel_left₀ hK.ne' _
  have hA : ∀ x : X 0 → ℂ, (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ *
      RCLike.re (star x ⬝ᵥ x) ≤ RCLike.re (star x ⬝ᵥ ((multiscaleOneFormOperator univ L (K - i)
        (fun _ ↦ univ) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
          e e *ᵥ x)) :=
    fun x ↦ by
      have hTs : ∀ v, ∑ y, (K₀ * (1 + a⁻¹) * ((L : ℝ) ^ (K - i)) ^ 2)⁻¹ * ‖v y‖ ^ 2 ≤
          RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ v)) := fun v ↦ by
        rw [← Finset.mul_sum, ← re_star_dotProduct_self]
        exact hT v
      have h := Matrix.sum_mul_norm_sq_le_re_submatrix e.injective hTs x
      beta_reduce at h
      rwa [← Finset.mul_sum, ← re_star_dotProduct_self] at h
  have h := Matrix.inv_div_one_sub_add_inv_mul_re_le_penaltySchurIter hμ hβ hc hc1 hA hbs hP s w
  rwa [inv_inv] at h

end LatticeGauge

/-- info:
'LatticeGauge.exists_inv_add_mul_le_sq_mul_re_penaltySchur_towerGaugeAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_inv_add_mul_le_sq_mul_re_penaltySchur_towerGaugeAverage

/-- info:
'LatticeGauge.exists_inv_le_penaltySchurIter_towerGaugeAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_inv_le_penaltySchurIter_towerGaugeAverage
