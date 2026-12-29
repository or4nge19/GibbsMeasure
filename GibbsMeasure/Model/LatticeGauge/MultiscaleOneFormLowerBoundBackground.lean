/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoerciveBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise

/-!
# The operator of the `1`-forms at a background is bounded below, covariant model

AGAINST THE PRINT'S SETTING, FIRST: the print's operator `Δ_a = Δ + D R D* + Q* a Q` (T. Bałaban,
CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is taken with Dirichlet conditions on `Ω₀ᶜ`; here the
first domain is the whole torus. The averages are the covariant model (the axial cell sums
`layerCellSumMatrix` and the line sums `levelLineSumMatrix`), ANOTHER OBJECT than the print's
`Q_j(U)`, `Q'_j(U)` of (3.16)–(3.21); the curvature part `Δ'` of the Hessian (3.10) and the
current term `Δ'_π` of (3.119)–(3.120) are absent (the operator is
`multiscaleOneFormOperator`, whose curl part is `½ C(U)ᴴ C(U)`). NO PRINTED COUNTERPART: the
print's Theorem 3.11 (p. 416) states positivity without a constant; this is a quantitative lower
bound by another proof (the coercivity of the gauge-fixed form,
`exists_sum_mul_norm_sq_le_gaugeFixed_of_plaquette`).

* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette`: for `L ≥ 2` and `a > 0`
  there are `K₃ > 0`, `ϱ₀` and `κ₀ > 0`, chosen before the volume, the depth, the domains and the
  background, with `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T(U) v⟩` for the operator `T(U)` of the `1`-forms of the
  torus at every background whose plaquettes are within `κ₀ ℓ(p)⁻²` of `1`. The Landau
  projection of the operator is taken at the coupling `a` of the averaging energy, that of the
  gauge-fixed form at coupling `1`: both are the star projection onto `Δ_U N(Q')`
  (`multiscaleLandauProjection_eq_of_ker`), once `G'(U)` exists at both couplings; the curl
  enters the operator with the factor `½`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

attribute [local instance] instDecidableEqLevelBondRows

variable (ι κ) in
/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ`; here the first domain is the whole torus. The covariant model of
the averages, ANOTHER OBJECT than the print's averages (3.16)–(3.21); the part `Δ' - Δ'_π` of the
print's operator is absent; the volume hypothesis `4 L^k ≤ n`; the plaquettes only, a WEAKER
hypothesis than (3.35). NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is
qualitative.

**The operator of the `1`-forms of the torus at a background with small plaquettes is bounded
below in the scale norm, uniformly in the volume, the depth, the domains and the background**:
for `L ≥ 2` and `a > 0` there are `K₃ > 0`, `ϱ₀` and `κ₀ > 0`, bound after `L` and `a` and before
`n`, `k`, `Ω`, `o`, `ϱ` and `U`, such that on every multiscale geometry with `4 L^k ≤ n`
separated by `ϱ ≥ ϱ₀`, at every `U` with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` on every plaquette, for every
`v` on the `1`-form coordinates of the torus,
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T(U) v⟩`, `T(U) = multiscaleOneFormOperator univ L k Ω U Q'(U) Q(U) a`
with the axial cell sums `Q'(U)` and the line sums `Q(U)` at `U`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette [Nonempty ι]
    [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ κ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U
            (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a *ᵥ v)) := by
  obtain ⟨K, ϱ₀, κ₀, hK, hκ₀, H⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_of_plaquette ι κ hL ha
  -- a cell constant for which the cell bounds at the couplings `1` and `a` are positive
  obtain ⟨ε, hε0, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * (Fintype.card ι : ℝ) ^ 3 * ε ^ 2 < min (2 / (Fintype.card ι : ℝ)) (min 1 a) := by
    have hm : (0 : ℝ) < min (2 / (Fintype.card ι : ℝ)) (min 1 a) :=
      lt_min (by positivity) (lt_min one_pos ha)
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_lt hm (2 * (Fintype.card ι : ℝ) ^ 3)
    refine ⟨min δ 1, lt_min hδ one_pos, lt_of_le_of_lt ?_ hδc⟩
    have h0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h1 : min δ 1 ^ 2 ≤ δ :=
      (pow_le_of_le_one h0 (min_le_right _ _) two_ne_zero).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hK1 : (0 : ℝ) < 2 * K + 1 := by linarith
  refine ⟨2 * K + 1, ϱ₀, min κ₀ ε, hK1, lt_min hκ₀ hε0,
    fun n _ k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU v ↦ ?_⟩
  have hU₀ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hUε : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hcell : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        ε / layerScale L k Ω c ^ 2 := fun c hc p hp ↦
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox hgeom hUε hc hp
  -- the cell averages, `G'(U)` and `Q' G'² Q'*` at the couplings `1` and `a`
  have hQ1 := isCellAverage_layerCellSumMatrix hgeom ho ho' hε0.le hcell (θ := 1 / 2) (a := 1)
    (by norm_num) (by norm_num) zero_le_one
  have hQa := isCellAverage_layerCellSumMatrix hgeom ho ho' hε0.le hcell (θ := 1 / 2) (a := a)
    (by norm_num) (by norm_num) ha.le
  have hγ1 : 0 < cellBound (Fintype.card ι) (1 / 2) 1 ε :=
    cellBound_half_pos (hεs.trans_le (min_le_min le_rfl (min_le_left _ _)))
  have hγa : 0 < cellBound (Fintype.card ι) (1 / 2) a ε :=
    cellBound_half_pos (hεs.trans_le (min_le_min le_rfl (min_le_right _ _)))
  have hB1 := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ1 hQ1 univ
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hRa : multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) a =
      multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) 1 :=
    multiscaleLandauProjection_eq_of_ker hgeom hQa.supp hQ1.supp univ (fun x _ ↦ mem_univ _) hBa
      (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa) hB1
      (isUnit_cornerGreenSq_layerCellSumMatrix univ hB1) fun _ ↦ Iff.rfl
  have hP := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB1)
  -- the compression to `BondOn univ κ` of the lower bound of the uncompressed operator
  rw [multiscaleOneFormOperator, hRa, ← inv_mul_le_iff₀ hK1]
  refine le_trans (le_of_eq ?_) (sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
    (Γ := fun x : ((ι → ZMod n) × ι) × κ ↦ ((2 * K + 1) * layerScale L k Ω x.1.1 ^ 2)⁻¹)
    (fun w ↦ ?_) v)
  · rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mul_inv]
    ring
  · refine le_trans ?_ (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec
      ((torusDiffMatrix U).submatrix id (Subtype.val : {x : (ι → ZMod n) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ))
      (covariantCurlMatrix (Pi.single · 1) U) (levelLineSumMatrix univ o L k Ω U)
      (fun b : LevelBond univ L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
      hP.isSelfAdjoint hP.isIdempotentElem.eq w).symm)
    rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq]
    have hc := H n k Ω o hgeom h4 ho ho' ϱ hϱ hsep U hU₀ w
    have h1 : 0 ≤ ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ w) p‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ x, ‖(multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U)
        1 *ᵥ (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ w)) x‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ lineAverageEnergy univ o L k Ω U a w := by
      unfold lineAverageEnergy
      refine sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_
      split_ifs
      · exact mul_nonneg (by unfold levelBondWeight; exact div_nonneg ha.le (by positivity))
          (sq_nonneg _)
      · exact le_rfl
    have hsum : ∑ x, ((2 * K + 1) * layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖w x‖ ^ 2 =
        (2 * K + 1)⁻¹ * ∑ x, (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖w x‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_inv]
      ring
    rw [hsum, inv_mul_le_iff₀ hK1]
    nlinarith [mul_nonneg hK h1, mul_nonneg hK h2, mul_nonneg hK h3]

end LatticeGauge.Multiscale
