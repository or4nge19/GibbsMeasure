/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Analytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityDomain

/-!
# The local terms of `E_k^#` along a complex line of incoming data

NLM1 eq:rgnl-coupling-Lipschitz (prop:rgnl-scaled-correction, QED3.tex:12531–12538 at 31a47c5)
compares `E_k^*` at two data `(m₁, 𝓔₁)`, `(m₂, 𝓔₂)` of `Ball_k^x(1)` by a Cauchy estimate along
the complex line `t ↦ (m₁, 𝓔₁) + t ((m₂, 𝓔₂) - (m₁, 𝓔₁))`. This file owns the first step: along
that line the local terms of the fluctuation integral are affine in `t`.

* `chamberFiniteActivity_lineMap`: `F[lineMap d₁ d₂ t] = lineMap F[d₁] F[d₂] t` for the inputs
  `d = (m', 𝓔, y)` of `chamberFiniteActivity` (from `exists_linearMap_chamberFiniteActivity_eq_add`,
  [NL1, Proposition 5.4], last sentence).
* `ExteriorAlgebra.WeightedEven.liftContinuous_lineMap`: the continuous even lift of an affine
  combination of two families that lift is the affine combination of their lifts, and
  `AbelianGauge.liftContinuous_chamberFiniteActivity_lineMap`: the lift of `F[lineMap d₁ d₂ t]` is
  `lineMap (lift F[d₁]) (lift F[d₂]) t` when the endpoint lifts have values `F[dᵢ]`.
* `ExteriorAlgebra.WeightedEven.continuous_fieldGaussianIntegral`: `ℐ` is continuous for the
  supremum norm, and `differentiable_fieldGaussianIntegral_mayerActivity_lineMap`: along a line
  of local terms `V_t = lineMap V₁ V₂ t` the fluctuation integral `ℐ K_t(Y)` of the Mayer
  activity of `exp V_t - 1` is entire in `t`.

Toward the continuity of `F(z, Y)` in the box coordinates `z` (so that the lift of `F` is `F`):

* (used from their homes) `analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul`
  (`Mathlib/Analysis/Complex/Osgood`): Osgood's lemma on the interior of a set on which the map is
  bounded and holomorphic along complex lines;
  `LatticeGauge.Abelian.mem_interior_of_isLocallyRegular` (`Renormalization/Activity`): the cell
  connection of `A + Z₀`, `Z₀` regular, is interior to the reference ball
  `{A' | ∀ c, ‖A' c - A₀ c‖ ≤ θ₁}`.
* `AbelianGauge.continuous_repr_finiteActivity`: the localized activity has continuous
  coefficients when its first families do at the parameters with coordinates `0` or `1`.
* `AbelianGauge.differentiableOn_repr_weakenedFirstFamily_field`: the first families are
  holomorphic in the value `ξ` of the photon field on the regular fields, and
  `AbelianGauge.continuous_repr_finiteActivity_weakenedFirstFamily`: the localized activity of the
  first families at a continuous photon field regular at the `0`/`1` parameters has continuous
  coefficients.
* `AbelianGauge.val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`: at the chamber
  objects (photon field `H(s) C C^{1/2}(s') z` of the box coordinates) the continuous even lift of
  `F(·, Y)` is `F(·, Y)`.

* `norm_sub_le_of_differentiableOn_norm_mul_lt`: the Cauchy estimate of the proof,
  `‖f 1 - f 0‖ ≤ 2 B D / 3` for `f` holomorphic and bounded by `B` on `{t | ‖t‖ D < 3}`.
* `AbelianGauge.differentiableOn_fluctuationLogarithm_lineMap`: the connected logarithm `E^#(X)`
  at the local terms `lineMap V₁ V₂ t` is holomorphic on every open set of `t` on which these
  local terms obey the bound of Proposition 6.1 with the same constants.

* `AbelianGauge.norm_sub_fluctuationLogarithm_le_of_lineMap`: the Cauchy estimate for `E^#(X)`
  between the ends of a line of local terms obeying Proposition 6.1 on the disc `‖t‖ δ < 3`,
  and `AbelianGauge.activityNorm_sub_reblockFamily_fluctuationActivity_le`: the reduction of
  eq:rgnl-coupling-Lipschitz to that hypothesis, `‖E^*[V₂] - E^*[V₁]‖_{k+1} ≤ e^{1/4-6ε} (2δ/3)`.
* `norm_lineMap_le_of_le`, `ExteriorAlgebra.weightedCoeffNorm_lineMap_le_of_le`,
  `AbelianGauge.Extraction.activityNorm_lineMap_le_of_le`: the data `lineMap d₁ d₂ t` of the
  Cauchy disc `‖t‖ δ ≤ 3` stay in the four-fold ball when `d₁` lies in the ball of radius `c` and
  `‖d₂ - d₁‖ ≤ δ c`; `AbelianGauge.Extraction.IsAnalyticOn.lineMap`: analyticity along the line.

* The incoming data `(m', 𝓔^r, y)` from `(m, 𝓔)`: `LatticeGauge.card_filter_cubeIndex_eq` and
  `AbelianGauge.le_polymerVolume_cubeIndex` (`Vol(X) ≥ M³`);
  `AbelianGauge.norm_le_of_massCounterterm_eq_smul_one` (`|m(𝓔)| ≤ K_pol B / (M³ h_{k,1}²)`),
  `AbelianGauge.mul_div_le_mul_div_of_mul_rpow_le`, `AbelianGauge.count₀_mul_rpow_le_pow_of_small`
  (the mass window against the activity window); `Extraction.remainderFamily_sub`,
  `Extraction.massCounterterm_sub`, `AbelianGauge.localInteraction_zero_sub` (linearity);
  `Extraction.remainderFamily_mem_even`, `AbelianGauge.weightedCoeffNorm_localInteraction_zero_le`
  (evenness and the mass form bound `‖m ⟨ψ̄, ψ⟩_□‖ ≤ |m| 4 M³ h_{k,1}²`).

* `AbelianGauge.activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains`: the
  reduction of eq:rgnl-coupling-Lipschitz at the chamber objects, at the data of the norm clause
  `activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains` for two incoming data
  `(m'ᵢ, 𝓔ᵢ, yᵢ)` of the localized fluctuation activity.

* `AbelianGauge.activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_ball`: the printed
  eq:rgnl-coupling-Lipschitz in the incoming `(m, 𝓔) ∈ Ball_k^x(1)`, through `m' = m + m(𝓔)`,
  `𝓔^r = R𝓔`, `y = -m' ⟨ψ̄, ψ⟩_□`, reduced to the scalar mass extraction `M(𝓔) = m(𝓔) 1`;
  `AbelianGauge.activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_ball`: the norm clause
  `‖E_k^*(m, 𝓔)‖_{k+1}^x ≤ e^{1/4-6ε}` on `Ball_k^x(4)` through the same data. In both the
  remainder is read at a translated first connection `(𝒜 - c, 𝒞)` (`c = A_χ`: the source's
  antiperiodic fermions).

* `AbelianGauge.exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`,
  `AbelianGauge.exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` and
  `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks`
  (moved here from `PhotonDomainPreservation`): both clauses at the `∃` constants of
  prop:ordered-constants, the constant conditions derived once for the two clauses; with them the
  lift values, the holomorphy of `E_k^#` and the norm and Lipschitz clauses for every incoming
  datum `(m', E, y)` (the `_of_domains` conclusions at the chain constants).

The scalar extraction `M(𝓔) = m(𝓔) 1` at the generators of the first localization (RN1
prop:rg-scalar-counterterms, `hm₀`) is a premise here, discharged at `𝓔 ∈ K_k^{x,ℂ}` by
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`
(ChamberScaledCorrection). Not proved here (owed, Divergences NLM1-8.1-M′): `E_k^* ∈ K_{k+1}^{x,ℂ}`,
real data, `k = 0`, `𝒞 = 0`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  AffineSignedPerm

namespace ExteriorAlgebra.WeightedEven

variable {I M X : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  {b : Module.Basis I ℂ M} {w : I → ℝ} [Fact (∀ i, 0 < w i)] [TopologicalSpace X]

/-- **The lift of an affine combination**: if `f₁` and `f₂` have continuous even lifts, the lift
of `x ↦ lineMap (f₁ x) (f₂ x) t` is `lineMap (lift f₁) (lift f₂) t`. -/
theorem liftContinuous_lineMap {f₁ f₂ : X → ExteriorAlgebra ℂ M}
    (h₁ : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f₁ x)
    (h₂ : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f₂ x) (t : ℂ) :
    liftContinuous b w (fun x ↦ AffineMap.lineMap (f₁ x) (f₂ x) t) =
      AffineMap.lineMap (liftContinuous b w f₁) (liftContinuous b w f₂) t := by
  have h : ∀ x, val b w (AffineMap.lineMap (liftContinuous b w f₁) (liftContinuous b w f₂) t x) =
      AffineMap.lineMap (f₁ x) (f₂ x) t := fun x ↦ by
    simp only [AffineMap.lineMap_apply_module, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      map_add, map_smul, val_liftContinuous_of_exists h₁, val_liftContinuous_of_exists h₂]
  ext1 x
  exact val_injective b w ((val_liftContinuous_of_exists ⟨_, h⟩ x).trans (h x).symm)

section FieldIntegral

open MeasureTheory

variable {κ N J L : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)]

/-- **The field Gaussian integral is continuous** for the supremum norm:
`‖ℐ G‖ ≤ ‖ℐ_F‖ ‖G‖`, `ℐ_F` the Grassmann integration of the modes. -/
theorem continuous_fieldGaussianIntegral : Continuous (fieldGaussianIntegral b₂ w wW ν μ) := by
  refine AddMonoidHomClass.continuous_of_bound _
    ‖LinearMap.toContinuousLinearMap (gaussianIntegral b₂ w wW ν)‖ fun G ↦ ?_
  rw [fieldGaussianIntegral_apply]
  refine (norm_integral_le_of_norm_le_const
    (C := ‖LinearMap.toContinuousLinearMap (gaussianIntegral b₂ w wW ν)‖ * ‖G‖)
    (ae_of_all _ fun Φ ↦ ?_)).trans (le_of_eq ?_)
  · exact ((LinearMap.toContinuousLinearMap (gaussianIntegral b₂ w wW ν)).le_opNorm (G Φ)).trans
      (mul_le_mul_of_nonneg_left (G.norm_coe_le_norm Φ) (norm_nonneg _))
  · simp

/-- **The fluctuation integral of a Mayer activity is entire along a line of local terms**: for
two families `V₁, V₂` of local terms, `t ↦ ℐ (K_t(Y))`, `K_t` the Mayer activity of
`exp (lineMap V₁ V₂ t) - 1`, is differentiable on `ℂ`. -/
theorem differentiable_fieldGaussianIntegral_mayerActivity_lineMap {B T : Type*} [DecidableEq B]
    [Fintype T] (H : SimpleGraph B) (sup : T → Finset B)
    (V₁ V₂ : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))) (Y : Finset B) :
    Differentiable ℂ fun t : ℂ ↦ fieldGaussianIntegral b₂ w wW ν μ
      (H.mayerActivity sup (fun i ↦ NormedSpace.exp (AffineMap.lineMap (V₁ i) (V₂ i) t) - 1)
        Y) := by
  have hexp : ∀ i, Differentiable ℂ fun t : ℂ ↦
      NormedSpace.exp (AffineMap.lineMap (V₁ i) (V₂ i) t) := fun i t ↦ by
    simp only [AffineMap.lineMap_apply_module']
    exact (hasFDerivAt_exp (𝕂 := ℂ)).differentiableAt.comp t
      ((differentiable_id.smul_const (V₂ i - V₁ i)).add_const (V₁ i) t)
  have hm : Differentiable ℂ fun t : ℂ ↦
      H.mayerActivity sup (fun i ↦ NormedSpace.exp (AffineMap.lineMap (V₁ i) (V₂ i) t) - 1) Y := by
    unfold SimpleGraph.mayerActivity
    exact Differentiable.fun_sum fun C _ ↦ Differentiable.fun_finsetProd fun i _ ↦
      (hexp i).sub_const 1
  exact (⟨fieldGaussianIntegral b₂ w wW ν μ, continuous_fieldGaussianIntegral b₂ w wW ν μ⟩ :
    _ →L[ℂ] WeightedEven b₂ w).differentiable.comp hm

end FieldIntegral

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

section LineHolomorphy

open MeasureTheory SimpleGraph ExteriorAlgebra.WeightedEven EuclideanSpace

variable {κ N J L T : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [NeZero n] [Fintype T]

/-- **The connected logarithm is holomorphic along a line of local terms**: if, for every `z` in
an open `U ⊆ ℂ`, the local terms `lineMap V₁ V₂ z` obey the bound
`‖V t‖ ≤ H_cl e^{-(κ' - 2κ₀ - 2) d(sup t)}` of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm`, with the same constants, then
`z ↦ E^#(X)` at the local terms `lineMap V₁ V₂ z` is holomorphic on `U`. The majorant is the
`V`-independent bound of
`SimpleGraph.norm_map_mayerActivity_le_and_summable_localClusterTermAbs_torusFree`. -/
theorem differentiableOn_fluctuationLogarithm_lineMap (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    (V₁ V₂ : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    {U : Set ℂ} (hU : IsOpen U) {κ' κ₀ K₀ c_X H_cl : ℝ}
    (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72) (hK₀ : K₀ = Real.exp κ₀ / 36)
    (hH : 0 ≤ H_cl)
    (hVb : ∀ z ∈ U, ∀ t, ‖AffineMap.lineMap (V₁ t) (V₂ t) z‖ ≤
      H_cl * Real.exp (-(κ' - 2 * κ₀ - 2) * (torusFreeTreeLength n (sup t)).toReal))
    (ha₃ : 0 ≤ κ' - 5 * κ₀ - 4) (hsmall₁ : H_cl ≤ 1)
    (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ' - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ' - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ *
      K₀ * Real.exp (3 * (κ' - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) (X : Finset (Fin 3 → ZMod n)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ fluctuationLogarithm b₂ w wW ν μ sup
      (fun t ↦ AffineMap.lineMap (V₁ t) (V₂ t) z) Λ X) U := by
  have : ∀ l, Nonempty (Ω l) := fun l ↦ nonempty_of_isProbabilityMeasure (μ l)
  obtain ⟨hmaj, hsum⟩ := norm_map_mayerActivity_le_and_summable_localClusterTermAbs_torusFree
    (fieldGaussianIntegral b₂ w wW ν μ).toAddMonoidHom
    (norm_fieldGaussianIntegral_le b₂ w wW ν μ hwW hν) hsupc hsupi hcX hκ₀ hK₀ hH ha₃ hsmall₁
    hsmall₂ hsmall₃ hΛ
  exact differentiableOn_localClusterSum_of_summable id hU (fun Y _ ↦
    (differentiable_fieldGaussianIntegral_mayerActivity_lineMap b₂ w wW ν μ _ sup V₁ V₂
      Y).differentiableOn) (fun Y hY z hz ↦ hmaj _ (hVb z hz) Y hY) X (hsum X)

end LineHolomorphy

end AbelianGauge

section LineContinuity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The Cauchy estimate along a line of data** (the analytic step of the proof of NLM1
eq:rgnl-coupling-Lipschitz, with Schwarz's lemma in place of the Cauchy integral): if `f : ℂ → F`
is holomorphic and bounded by `B` on `{t | ‖t‖ D < 3}`, `0 ≤ D < 3`, then
`‖f 1 - f 0‖ ≤ 2 B D / 3`. At `D = 0` the bound holds on every disc, so `f 1 = f 0`. -/
theorem norm_sub_le_of_differentiableOn_norm_mul_lt {f : ℂ → F} {B D : ℝ} (hD0 : 0 ≤ D)
    (hD : D < 3) (hd : DifferentiableOn ℂ f {t | ‖t‖ * D < 3})
    (hB : ∀ t : ℂ, ‖t‖ * D < 3 → ‖f t‖ ≤ B) :
    ‖f 1 - f 0‖ ≤ 2 * B * D / 3 := by
  have key : ∀ R : ℝ, 1 < R → R * D ≤ 3 → ‖f 1 - f 0‖ ≤ 2 * B / R := by
    intro R hR hRD
    have hsub : Metric.ball (0 : ℂ) R ⊆ {t | ‖t‖ * D < 3} := fun t ht => by
      rw [mem_ball_zero_iff] at ht
      rcases hD0.eq_or_lt with h | h
      · simp [← h]
      · exact (mul_lt_mul_of_pos_right ht h).trans_le hRD
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_one]; exact hR
    have hmaps : Set.MapsTo f (Metric.ball 0 R) (Metric.closedBall (f 0) (2 * B)) := fun t ht => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖f t - f 0‖ ≤ ‖f t‖ + ‖f 0‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB t (hsub ht)) (hB 0 (hsub h0))
        _ = 2 * B := by ring
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono hsub) hmaps h1
    rwa [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h
  rcases hD0.eq_or_lt with hD0 | hDpos
  · rw [← hD0, mul_zero, zero_div]
    by_contra hlt
    push Not at hlt
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
    have hq : 0 ≤ 2 * B / ‖f 1 - f 0‖ := div_nonneg (by linarith) hlt.le
    have h := key (2 * B / ‖f 1 - f 0‖ + 2) (by linarith) (by rw [← hD0, mul_zero]; norm_num)
    rw [le_div_iff₀ (by linarith)] at h
    have he : ‖f 1 - f 0‖ * (2 * B / ‖f 1 - f 0‖ + 2) = 2 * B + 2 * ‖f 1 - f 0‖ := by
      field_simp
    linarith
  · have h := key (3 / D) (by rw [lt_div_iff₀ hDpos]; linarith)
      (by rw [div_mul_cancel₀ _ hDpos.ne'])
    calc ‖f 1 - f 0‖ ≤ 2 * B / (3 / D) := h
      _ = 2 * B * D / 3 := by field_simp

end LineContinuity

namespace AbelianGauge

section LineLipschitz

open MeasureTheory SimpleGraph ExteriorAlgebra.WeightedEven EuclideanSpace Extraction Polymer

variable {Q N J Lb T : Type*} [Fintype Q] [LinearOrder Q] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (Q ×ₗ Fin 2) ⊕ J))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : Q → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fintype Lb] [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [NeZero n] [Fintype T]

/-- **The Cauchy estimate for `E^#` along a line of local terms** (the per-polymer step of the
proof of [NL1, eq:rgnl-coupling-Lipschitz]): if on the disc `{z | ‖z‖ δ < 3}`, `0 ≤ δ < 3`,
the local terms `lineMap V₁ V₂ z` are local and obey the bound of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge`, then on every
wall-connected `X`, `‖E^#(X)[V₂] - E^#(X)[V₁]‖ ≤ (2δ/3) c_S' H_cl e^{-(κ - 5κ₀ - 4) d_M(X)}`
(`differentiableOn_fluctuationLogarithm_lineMap`, Proposition 6.1 at every point of the disc and
`norm_sub_le_of_differentiableOn_norm_mul_lt`). -/
theorem norm_sub_fluctuationLogarithm_le_of_lineMap (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : Q → Fin 3 → ZMod n)
    (lblk : Lb → Fin 3 → ZMod n) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    {V₁ V₂ : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (hV₁ : ∀ t, V₁ t ∈ fieldLocal b₂ w wW blk lblk (sup t))
    (hV₂ : ∀ t, V₂ t ∈ fieldLocal b₂ w wW blk lblk (sup t)) {κ e ε δ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 3)
    (hVb : ∀ z : ℂ, ‖z‖ * δ < 3 → ∀ t, ‖AffineMap.lineMap (V₁ t) (V₂ t) z‖ ≤
      36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κ - 2 * decay₀ - 2) * size n (sup t)))
    {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) (X : Finset (Fin 3 → ZMod n))
    (hX : ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected) :
    ‖fluctuationLogarithm b₂ w wW ν μ sup V₂ Λ X - fluctuationLogarithm b₂ w wW ν μ sup V₁ Λ X‖ ≤
      2 * (14 * sizeConst ^ 2 * count₀ ^ 2 * Real.exp (3 * κ) *
        (36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε)) *
          Real.exp (-(κ - 5 * decay₀ - 4) * size n X)) * δ / 3 := by
  have ht := Real.rpow_nonneg he (1 / 4 - 5 * ε)
  have hH0 : 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) := by
    rw [sizeConst, count₀]
    positivity
  have hκ₀0 : 0 ≤ decay₀ := by
    rw [decay₀]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hloc : ∀ z : ℂ, ∀ t, AffineMap.lineMap (V₁ t) (V₂ t) z ∈
      fieldLocal b₂ w wW blk lblk (sup t) := fun z t ↦ by
    rw [AffineMap.lineMap_apply_module]
    exact add_mem (Subalgebra.smul_mem _ (hV₁ t) _) (Subalgebra.smul_mem _ (hV₂ t) _)
  obtain ⟨h1, h2, h3⟩ := cluster_smallness_of_smallCharge (c_X := sizeConst) (κ₀ := decay₀)
    (K₀ := count₀) rfl rfl rfl hκ ht rfl hcS
  have hU : IsOpen {z : ℂ | ‖z‖ * δ < 3} :=
    isOpen_lt (continuous_norm.mul continuous_const) continuous_const
  have hd := differentiableOn_fluctuationLogarithm_lineMap b₂ w wW ν μ hwW hν hsupc hsupi V₁ V₂
    hU (c_X := sizeConst) (κ₀ := decay₀) (K₀ := count₀) rfl rfl rfl hH0
    (fun z hz t ↦ hVb z hz t) (by linarith only [hκ, hκ₀0]) h1 h2 h3 hΛ X
  have key := norm_sub_le_of_differentiableOn_norm_mul_lt hδ0 hδ hd fun z hz ↦
    ((fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge b₂ w wW ν μ hwW
      hν blk lblk hsupc hsupi (hloc z) (c_X := sizeConst) (κ₀ := decay₀) (K₀ := count₀) rfl rfl
      rfl hκ he rfl hcS (hVb z hz) hΛ).2.2 X hX).1
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at key
  exact key

end LineLipschitz

end AbelianGauge

namespace AbelianGauge

section LineLipschitzScaled

open MeasureTheory SimpleGraph ExteriorAlgebra.WeightedEven EuclideanSpace Extraction Polymer

variable {Q G J Lb T : Type*} [Fintype Q] [LinearOrder Q] [Fintype G] [LinearOrder G] [Fintype J]
  [LinearOrder J] (w : G → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (Q ×ₗ Fin 2) ⊕ G))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : Q → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fintype Lb] [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {L N' : ℕ} [NeZero L] [NeZero N'] [Fintype T]

/-- **Reduction of [NL1, eq:rgnl-coupling-Lipschitz]** (prop:rgnl-scaled-correction) to
Proposition 6.1 along a complex line of local terms: if at every `ζ ∈ dom'` the local terms
`V₁ ζ_L`, `V₂ ζ_L` are local and `lineMap (V₁ ζ_L) (V₂ ζ_L) z` obeys the bound of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge` on the disc
`‖z‖ δ < 3`, `0 ≤ δ < 3`, under the scaling and rate conditions of
`activityNorm_reblockFamily_fluctuationActivity_le`, then the scaled corrections
`E^*(Y; ζ) = ∑_{X̄^L = LY} S_L E^#(X; ζ_L)` at `V₁`, `V₂` obey
`‖E^*[V₂] - E^*[V₁]‖_{k+1} ≤ e^{1/4-6ε} (2δ/3)`
(`norm_sub_fluctuationLogarithm_le_of_lineMap` per polymer, then NLM1's reblock sum). The
instance at the chamber local terms along a line of data is owed (C9 lane plan (b2.5)). -/
theorem activityNorm_sub_reblockFamily_fluctuationActivity_le {D D' : Type*}
    [NormedAddCommGroup D'] [NormedSpace ℂ D'] (scale : D' → D) {dom' : Set D'} (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : Q → Fin 3 → ZMod (L * N'))
    (lblk : Lb → Fin 3 → ZMod (L * N')) {sup : T → Finset (Fin 3 → ZMod (L * N'))}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (sup t : Set (Fin 3 → ZMod (L * N')))).Connected) (hsupi : Function.Injective sup)
    {V₁ V₂ : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ G)).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (hV₁ : ∀ ζ ∈ dom', ∀ t, V₁ (scale ζ) t ∈ fieldLocal (Pi.basisFun ℂ G) w wW blk lblk (sup t))
    (hV₂ : ∀ ζ ∈ dom', ∀ t, V₂ (scale ζ) t ∈ fieldLocal (Pi.basisFun ℂ G) w wW blk lblk (sup t))
    {κ e ε δ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 3)
    (hVb : ∀ ζ ∈ dom', ∀ z : ℂ, ‖z‖ * δ < 3 → ∀ t,
      ‖AffineMap.lineMap (V₁ (scale ζ) t) (V₂ (scale ζ) t) z‖ ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * N') (sup t)))
    {Λ : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (Y : Set (Fin 3 → ZMod (L * N')))).Connected)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ G g))) ≤ w g)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1) :
    activityNorm w' κ (size N') dom'
      (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L N')) f scale
          (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₂ Λ) -
        reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L N')) f scale
          (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₁ Λ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3)) := by
  classical
  have hsc : (0 : ℝ) ≤ sizeConst := by norm_num [sizeConst]
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have hκ₀0 : 0 ≤ decay₀ := by
    rw [decay₀]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hpow := Real.rpow_nonneg he.le (1 / 4 - 6 * ε)
  have hε := Real.rpow_pos_of_pos he ε
  have ht := Real.rpow_nonneg he.le (1 / 4 - 5 * ε)
  have hδ' : 0 ≤ 2 * δ / 3 := by linarith only [hδ0]
  have hsub : reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L N')) f scale
          (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₂ Λ) -
        reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L N')) f scale
          (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₁ Λ) =
      reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L N')) f scale
        (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₂ Λ -
          fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₁ Λ) := by
    funext Y ζ
    simp only [reblockFamily, Pi.sub_apply, map_sub, sum_sub_distrib]
  rw [hsub]
  refine activityNorm_reblockFamily_le 𝒳 _ f scale _ hw' (mul_nonneg hpow hδ') fun Y ζ hζ ↦ ?_
  have hrate : κ ≤ L * ((κ - 5 * decay₀ - 4) - decay₀) - 1 := by
    have : (L : ℝ) * ((κ - 5 * decay₀ - 4) - decay₀) = L * (κ - 6 * decay₀ - 4) := by ring
    linarith
  have hsum := sum_le_reblock_of_le_sub_one h𝒳 Y
    (t := fun X ↦ weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.map f ((fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₂ Λ -
        fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup V₁ Λ) X (scale ζ))))
    (a := 14 * sizeConst ^ 2 * count₀ ^ 2 * Real.exp (3 * κ) *
      (36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε)) * (2 * δ / 3))
    (by positivity) (by linarith) hrate fun X hX _ ↦ (weightedCoeffNorm_map_le hw' hf _).trans (by
      rw [Pi.sub_apply, Pi.sub_apply, fluctuationActivity, fluctuationActivity, ← map_sub,
        ← WeightedEven.norm_def]
      refine (norm_sub_fluctuationLogarithm_le_of_lineMap (Pi.basisFun ℂ G) w wW ν μ hwW hν blk
        lblk hsupc hsupi (hV₁ ζ hζ) (hV₂ ζ hζ) hκ he.le hcS hδ0 hδ (hVb ζ hζ) hΛ X
        (h𝒳 X hX)).trans (le_of_eq ?_)
      ring)
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hsplit : e ^ (1 / 4 - 5 * ε) = e ^ (1 / 4 - 6 * ε) * e ^ ε := by
    rw [← Real.rpow_add he]
    ring_nf
  have h36 : Real.exp (3 * κ) ≤ Real.exp (6 * κ) := Real.exp_le_exp.2 (by linarith)
  have hA : 0 ≤ sizeConst ^ 5 * count₀ ^ 5 * (L : ℝ) ^ 3 * e ^ ε := by positivity
  calc sizeConst * count₀ * (L : ℝ) ^ 3 * (14 * sizeConst ^ 2 * count₀ ^ 2 *
        Real.exp (3 * κ) * (36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε)) *
          (2 * δ / 3))
      = (504 * (sizeConst ^ 5 * count₀ ^ 5 * L ^ 3 * e ^ ε) * Real.exp (3 * κ)) *
          e ^ (1 / 4 - 6 * ε) * (2 * δ / 3) := by rw [hsplit]; ring
    _ ≤ (10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε) *
          e ^ (1 / 4 - 6 * ε) * (2 * δ / 3) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hpow) hδ'
        nlinarith [mul_le_mul_of_nonneg_left h36 hA, Real.exp_pos (3 * κ)]
    _ ≤ e ^ (1 / 4 - 6 * ε) * (2 * δ / 3) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hpow hcSL) hδ'

end LineLipschitzScaled

end AbelianGauge

/-! ### Continuous coefficients through the localizations -/

namespace ExteriorAlgebra

variable {M N I J X : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [Finite I] [LinearOrder I] [LinearOrder J] [TopologicalSpace X]

/-- **A fixed linear map preserves continuous coefficients**: if the coefficients of `g x` are
continuous in `x`, so are those of `φ (g x)` (each is `∑_S g_S(x) φ(e_S)_T`). -/
theorem continuous_repr_linearMap_apply (b : Module.Basis I ℂ M) (bN : Module.Basis J ℂ N)
    (φ : ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ N) {g : X → ExteriorAlgebra ℂ M}
    (hg : ∀ S, Continuous fun x ↦ b.ExteriorAlgebra.repr (g x) S) (T : Finset J) :
    Continuous fun x ↦ bN.ExteriorAlgebra.repr (φ (g x)) T := by
  have := Fintype.ofFinite I
  have h : ∀ x, bN.ExteriorAlgebra.repr (φ (g x)) T = ∑ S,
      b.ExteriorAlgebra.repr (g x) S * bN.ExteriorAlgebra.repr (φ (b.ExteriorAlgebra S)) T :=
    fun x ↦ by
      conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (g x)]
      rw [map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [h]
  exact continuous_finsetSum _ fun S _ ↦ (hg S).mul continuous_const

end ExteriorAlgebra

namespace Localization

variable {B ι M I X : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [AddCommGroup M]
  [Module ℂ M] [LinearOrder I] [TopologicalSpace X]

/-- **The localization preserves continuous coefficients**: if the coefficients of `G x X' y` are
continuous in `x` at the parameters `y` with coordinates `0` or `1` (the only parameters at which
`Loc` reads the families: `1_{P₀} + ∑_{p ∈ t} e_p`, `t ⊆ P ⊆ P₀ᶜ`), so are those of
`Loc (G x) (Y)`. -/
theorem continuous_repr_localize (b : Module.Basis I ℂ M) (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    {G : X → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M}
    (hG : ∀ X' ∈ 𝒳, ∀ y : ι → ℂ, (∀ c, y c = 0 ∨ y c = 1) → ∀ S,
      Continuous fun x ↦ b.ExteriorAlgebra.repr (G x X' y) S) (Y : Finset B) (S : Finset I) :
    Continuous fun x ↦ b.ExteriorAlgebra.repr (localize 𝒳 P₀ Y' (G x) Y) S := by
  have h : ∀ x, b.ExteriorAlgebra.repr (localize 𝒳 P₀ Y' (G x) Y) S =
      localize 𝒳 P₀ Y' (fun X' y ↦ b.ExteriorAlgebra.repr (G x X' y) S) Y := fun x ↦
    map_localize ((Finsupp.lapply S).comp b.ExteriorAlgebra.repr.toLinearMap) 𝒳 P₀ Y' (G x) Y
  simp only [h]
  simp only [localize, interpolate, mixedFwdDiff]
  refine continuous_finsetSum _ fun X' hX' ↦ continuous_finsetSum _ fun P hP ↦
    continuous_finsetSum _ fun t ht ↦
      (hG X' hX' _ (fun c ↦ ?_) S).const_smul ((-1 : ℤ) ^ #(P \ t))
  have hPt : t ⊆ univ \ P₀ X' := (mem_powerset.1 ht).trans (mem_powerset.1 (mem_filter.1 hP).1)
  by_cases hc : c ∈ P₀ X'
  · have hct : c ∉ t := fun h ↦ (mem_sdiff.1 (hPt h)).2 hc
    right
    simp [vertex, hc, Finset.sum_apply, Pi.single_apply, hct]
  · by_cases hct : c ∈ t
    · right
      simp [vertex, hc, Finset.sum_apply, Pi.single_apply, hct]
    · left
      simp [vertex, hc, Finset.sum_apply, Pi.single_apply, hct]

end Localization

namespace AbelianGauge

variable {B ι ι₂ T M I X : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup M] [Module ℂ M] [Finite I] [LinearOrder I]
  [TopologicalSpace X]

/-- **The localized fluctuation activity has continuous coefficients when its first families
do** (at the parameters with coordinates `0` or `1`): the two localizations, the substitutions
`sub_Y`, the shifts and the local terms `I` are fixed. -/
theorem continuous_repr_finiteActivity (b : Module.Basis I ℂ M) (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    (sub : Finset B → ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ M)
    {G : X → T → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M}
    (hG : ∀ i, ∀ X' ∈ 𝒳, ∀ y : ι → ℂ, (∀ c, y c = 0 ∨ y c = 1) → ∀ S,
      Continuous fun x ↦ b.ExteriorAlgebra.repr (G x i X' y) S)
    (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂) (Y'₂ : Finset B → Finset ι₂ → Finset B)
    (shift : (ι₂ → ℂ) → ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ M)
    (Iℓ : Finset B → ExteriorAlgebra ℂ M) (Y : Finset B) (S : Finset I) :
    Continuous fun x ↦ b.ExteriorAlgebra.repr
      (finiteActivity 𝒳 P₀ Y' sub (G x) 𝒴 P₀₂ Y'₂ shift Iℓ Y) S := by
  have hE₃ : ∀ X' S, Continuous fun x ↦
      b.ExteriorAlgebra.repr (firstActivity 𝒳 P₀ Y' sub (G x) X') S := fun X' S ↦ by
    simp only [firstActivity, map_sum, Finsupp.finsetSum_apply]
    exact continuous_finsetSum _ fun i _ ↦ ExteriorAlgebra.continuous_repr_linearMap_apply b b
      (sub X') (fun S ↦ Localization.continuous_repr_localize b 𝒳 P₀ Y' (hG i) X' S) S
  unfold finiteActivity
  refine Localization.continuous_repr_localize
    (G := fun x ↦ secondFamily shift (firstActivity 𝒳 P₀ Y' sub (G x)) Iℓ) b 𝒴 P₀₂ Y'₂
    (fun X' _ y _ S ↦ ?_) Y S
  simp only [secondFamily, map_add, Finsupp.add_apply]
  exact (ExteriorAlgebra.continuous_repr_linearMap_apply b b (shift y) (hE₃ X') S).add
    continuous_const

end AbelianGauge

namespace AbelianGauge

open Extraction

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*} [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The localized fluctuation activity along a line of data** ([NL1, Proposition 5.4], last
sentence, on the complex line through two data): `F[lineMap d₁ d₂ t] = lineMap F[d₁] F[d₂] t` for
the inputs `d = (m', 𝓔, y)`, at every photon field `Z`, connection pair `ζ` and coarse phases
`ψc`. -/
theorem chamberFiniteActivity_lineMap
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m₁ m₂ : ℂ)
    (E₁ E₂ : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y₁ y₂ : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) (t : ℂ) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν'
        (AffineMap.lineMap m₁ m₂ t) (AffineMap.lineMap E₁ E₂ t) (AffineMap.lineMap y₁ y₂ t) 𝒳 Zf
        ζ Y =
      AffineMap.lineMap
        (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁
          y₁ 𝒳 Zf ζ Y)
        (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₂ E₂
          y₂ 𝒳 Zf ζ Y) t := by
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_chamberFiniteActivity_eq_add (sc := sc) γ w ρ p β₁ m Γ τ π ψc q
    a b' α ℓ₁ c' V V' bT μT hT ν' 𝒳 Zf ζ Y
  rw [hΛ (AffineMap.lineMap m₁ m₂ t) (AffineMap.lineMap E₁ E₂ t) (AffineMap.lineMap y₁ y₂ t),
    hΛ m₁ E₁ y₁, hΛ m₂ E₂ y₂]
  simp only [AffineMap.lineMap_apply_module]
  have hd : ((1 - t) • m₁ + t • m₂, (1 - t) • E₁ + t • E₂, (1 - t) • y₁ + t • y₂) =
      (1 - t) • (m₁, E₁, y₁) + t • (m₂, E₂, y₂) := rfl
  rw [hd, map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul,
    sub_add_cancel, one_smul]

/-- **The continuous even lift along a line of data**: if the localized fluctuation activities
`F[d₁](x)`, `F[d₂](x)` at the photon fields `Zf x` of a parameter `x` have continuous even lifts
with values `F[dᵢ](x)` (at the chamber objects:
`val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`), then the lift of
`F[lineMap d₁ d₂ t]` is `lineMap (lift F[d₁]) (lift F[d₂]) t` (`chamberFiniteActivity_lineMap`,
`WeightedEven.liftContinuous_lineMap`). -/
theorem liftContinuous_chamberFiniteActivity_lineMap
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) {m₁ m₂ : ℂ}
    {E₁ E₂ : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y₁ y₂ : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {X : Type*} [TopologicalSpace X]
    (Zf : X → ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) {I : Type*} [Fintype I] [LinearOrder I]
    (bN : Module.Basis I ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (wv : I → ℝ) [Fact (∀ i, 0 < wv i)]
    (h₁ : ∀ x, WeightedEven.val bN wv (WeightedEven.liftContinuous bN wv (fun x ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁ y₁
        𝒳 (Zf x) ζ Y) x) =
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁ y₁
        𝒳 (Zf x) ζ Y)
    (h₂ : ∀ x, WeightedEven.val bN wv (WeightedEven.liftContinuous bN wv (fun x ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₂ E₂ y₂
        𝒳 (Zf x) ζ Y) x) =
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₂ E₂ y₂
        𝒳 (Zf x) ζ Y) (t : ℂ) :
    WeightedEven.liftContinuous bN wv (fun x ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν'
        (AffineMap.lineMap m₁ m₂ t) (AffineMap.lineMap E₁ E₂ t) (AffineMap.lineMap y₁ y₂ t) 𝒳
        (Zf x) ζ Y) =
      AffineMap.lineMap
        (WeightedEven.liftContinuous bN wv fun x ↦ chamberFiniteActivity γ w ρ p β₁ m Γ τ π
          ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁ y₁ 𝒳 (Zf x) ζ Y)
        (WeightedEven.liftContinuous bN wv fun x ↦ chamberFiniteActivity γ w ρ p β₁ m Γ τ π
          ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₂ E₂ y₂ 𝒳 (Zf x) ζ Y) t :=
  (congrArg (WeightedEven.liftContinuous bN wv) (funext fun x ↦
    chamberFiniteActivity_lineMap γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ m₂
      E₁ E₂ y₁ y₂ 𝒳 (Zf x) ζ Y t)).trans (WeightedEven.liftContinuous_lineMap ⟨_, h₁⟩ ⟨_, h₂⟩ t)

end AbelianGauge

/-! ### The first families in the value of the photon field -/

namespace AbelianGauge

open Metric Parametrix ChamberDirac Extraction

variable {M : ℕ}

variable {n Nc K K' sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B B₁ Bc : Type*}
  [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β : (Fin 3 → ZMod (n * Nc)) → B) (L : ℕ)
  [NeZero L] (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ)
  (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
  (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The first families are holomorphic in the value of the photon field** (NLM1
prop:rgnl-finite-locality, the dependence on the connection): at the data of
`differentiableOn_repr_weakenedFirstFamily`, with a reference `A₀` within `θ₁` of `A + 𝒞 + t Z` for
every regular `Z` and `|t| < r₁` (`IsSplitGaugeRegular.exists_cellReference`), and parameters
`σ` with `|σ''| ≤ r`, the coefficients of `Gᵢ(σ, X)` at the constant photon field `ξ` are
holomorphic in `ξ` on the regular fields `|ξ|_* ≤ ½ e^{-ε/2}`. The families are at the fine and
coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` of a frame `τ = τ_f + τ_c ∘ β₁` (`M = R⁻¹ M̂ R`,
`H = Ĥ R`, `H̄ = Ĥ̄ R⁻¹` with `R_B = diag(e^{iqτ_c B})` entire in `B`; `τ_c = 0` gives coarse
phases `1`). The entries of the transported `M̂` and `Ĥ` are
analytic on the interior of the reference ball (Osgood's lemma,
`analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul`), which contains the cell
connections of `A + 𝒞 + ξ` (`LatticeGauge.Abelian.mem_interior_of_isLocallyRegular`). -/
theorem differentiableOn_repr_weakenedFirstFamily_field [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    [NeZero K'] {L : ℕ} [NeZero L] {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {e ε R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 < contourRadius₁ e ε)
    {A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hθ : 0 ≤ θ) (hnear : ∀ Z : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) Z →
      ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
      ‖(A + Cc + t • Z) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    (V V' : Matrix s s ℂ)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K)) (S : Finset (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hσ : ∀ c, ‖σ (.inr c)‖ ≤ r) :
    DifferentiableOn ℂ (fun ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V'
        (fun _ ↦ ξ) A Cc E y i
        X σ) S)
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := by
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  classical
  -- the spec at the charges `q` and `-q`
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  have h21 : (2 + 1 : ℝ) = 3 := by norm_num
  have hspec := hbd (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π
      hQPQ q τ
    ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e₀ hey hei (by rw [h21]; exact hvG)
    (by rw [h21]; exact hrq) dY D hd htri Rπ hπ
  have hspec' := hbd (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy
    hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π
      hQPQ (-q)
    τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β (by rwa [abs_neg]) (by rwa [abs_neg]) e₀ hey
    hei (by rw [h21, abs_neg]; exact hvG) (by rw [h21, abs_neg]; exact hrq) dY D hd htri Rπ hπ
  -- the cell connections of the regular fields are interior to the reference ball
  have he2 : 0 < e ^ (-ε / 2) / 2 := div_pos (Real.rpow_pos_of_pos he _) two_pos
  have hcell : ∀ ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) ξ →
      (fun c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c)) ∈
        interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
          ∀ l, ‖A' l - A₀ l‖ ≤ θ₁} := fun ξ hξ ↦
    LatticeGauge.Abelian.mem_interior_of_isLocallyRegular (A₀ := fun c ↦ (A₀ c : ℂ)) hr₁ hnear hξ
      hθ he2 he2 he2
  -- the entries are analytic there (Osgood: bounded, holomorphic along lines)
  have hlin : ∀ (x v : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) (U' : Set ℂ) l,
      DifferentiableOn ℂ (fun t : ℂ ↦ (x + t • v) l) U' := fun x v U' l ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((differentiable_id.mul_const _).const_add _).differentiableOn
  have hent : ∀ (Mx : Matrix (B₁ × s) (B₁ × s) ℂ) (x y : B₁ × s),
      ‖Mx x y‖ ≤ blockMajorant Prod.fst Prod.fst Mx x.1 y.1 := fun Mx x y ↦
    (Finset.single_le_sum (s := univ.filter fun b : B₁ × s ↦ b.1 = y.1) (f := fun b ↦ ‖Mx x b‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩)).trans
        (sum_norm_le_blockMajorant Prod.fst Prod.fst Mx (a := x) rfl y.1)
  have hDP : ∀ (Z : Finset (Fin 3 → ZMod K)) (x y : B₁ × s), AnalyticOnNhd ℂ (fun A' ↦
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
        (expLinkC q A') (expPhaseC q τ A') Z x y)
      (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) := fun Z x y ↦
    analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
      (fun A' hA' ↦ (hent _ x y).trans ((hspec.1 A' hA').2.1 Z x.1 y.1))
      fun x' v U' hU' hxU ↦ (hspec.2 U' hU' _ (hlin x' v U') hxU).1 Z x y
  have hMF : ∀ (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (e' : B₁ × s),
      AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π 1 a b' (expLinkC q A') (expPhaseC q τ A') (fun c ↦ σ (.inr c)) x e')
      (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) := fun x e' ↦
    analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
      (fun A' hA' ↦ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e')).trans
        ((hspec.1 A' hA').1 _ hσ x))
      fun x' v U' hU' hxU ↦ (hspec.2 U' hU' _ (hlin x' v U') hxU).2 _ x e'
  have hMF' : ∀ (x : ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) × s) (e' : B₁ × s),
      AnalyticOnNhd ℂ (fun A' ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π 1 a b' (expLinkC (-q) A') (expPhaseC (-q) τ A') (fun c ↦ σ (.inr c)) x
          e')
      (interior {A' : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) := fun x e' ↦
    analyticOnNhd_interior_of_norm_le_of_differentiableOn_add_smul
      (fun A' hA' ↦ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e')).trans
        ((hspec'.1 A' hA').1 _ hσ x))
      fun x' v U' hU' hxU ↦ (hspec'.2 U' hU' _ (hlin x' v U') hxU).2 _ x e'
  -- composed with the affine map `ξ ↦ A + 𝒞 + ξ`
  have hgd : Differentiable ℂ fun (ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
      (c : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1) ↦
        (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c) :=
    differentiable_pi.2 fun c ↦ (differentiable_const _).add (differentiable_apply _)
  have hDPξ : ∀ (Z : Finset (Fin 3 → ZMod K)) (x y : B₁ × s), DifferentiableOn ℂ (fun ξ ↦
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
        (expLinkC q fun c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c)) Z x y)
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := fun Z x y ξ hξ ↦ by
    have h := (hDP Z x y _ (hcell ξ hξ)).differentiableAt.comp ξ (hgd ξ)
    exact h.differentiableWithinAt
  have hMFξ : ∀ x e', DifferentiableOn ℂ (fun ξ ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC q fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c))
      ((fun _ c ↦ σ (.inr c)) ξ) x e')
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := fun x e' ξ hξ ↦ by
    have h := (hMF x e' _ (hcell ξ hξ)).differentiableAt.comp ξ (hgd ξ)
    exact h.differentiableWithinAt
  have hMF'ξ : ∀ x e', DifferentiableOn ℂ (fun ξ ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
      (expLinkC (-q) ((fun ξ c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c)) ξ))
      (expPhaseC (-q) τ ((fun ξ c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c)) ξ))
      ((fun _ c ↦ σ (.inr c)) ξ) x e')
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := fun x e' ξ hξ ↦ by
    have h := (hMF' x e' _ (hcell ξ hξ)).differentiableAt.comp ξ (hgd ξ)
    exact h.differentiableWithinAt
  have hpt : ∀ x x', DifferentiableOn ℂ
      (fun ξ ↦ pairTransport q ((fun ξ ↦ A + Cc + ξ) ξ) x x')
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := fun x x' ↦
    ((differentiable_pairTransport q x x').comp
      ((differentiable_const _).add differentiable_id)).differentiableOn
  have hptb : ∀ x x', DifferentiableOn ℂ
      (fun ξ ↦ pairTransport q (-(fun ξ ↦ A + Cc + ξ) ξ) x x')
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := fun x x' ↦
    ((differentiable_pairTransport q x x').comp
      ((differentiable_const _).add differentiable_id).neg).differentiableOn
  -- the source families in the moving frame `R_B = diag(e^{iqτ_c B})` (rs104 (20))
  have hφ : ∀ B : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ,
      (fun v ↦ expPhaseC q τf B v * expPhaseC q τc B (β₁ v.1)) = expPhaseC q τ B := fun B ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have hAd : ∀ c, DifferentiableOn ℂ (fun ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ ↦
      (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c))
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := fun c ↦ (differentiable_pi.1 hgd c).differentiableOn
  have hH : ∀ x e', DifferentiableOn ℂ (fun ξ ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (expPhaseC q τc fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τf fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c))
      ((fun _ c ↦ σ (.inr c)) ξ) x e')
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} :=
    fun x e' ↦ ((hMFξ x e').fun_mul (differentiableOn_coe_expPhaseC_apply q τc hAd e'.1)).congr
      fun ξ _ ↦ by
        rw [weakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
          hφ (fun c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal]
  have hHb : ∀ x e', DifferentiableOn ℂ (fun ξ ↦ barWeakenedMeanField γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (expPhaseC q τc fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τf fun c ↦ (fun ξ ↦ A + Cc + ξ) ξ (LatticeLink.equivCubicalCell.symm c)) V V'
      ((fun _ c ↦ σ (.inr c)) ξ) x e')
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} :=
    fun x e' ↦ ((differentiableOn_barWeakenedMeanField_apply γ w ρ p L β₁ m Γ τ π q a b' ℓ₁ V V'
      hMF'ξ x e').fun_mul (differentiableOn_coe_inv_expPhaseC_apply q τc hAd e'.1)).congr
      fun ξ _ ↦ by
        rw [barWeakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
          hφ (fun c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal]
  -- the shifts
  have hT := differentiableOn_weakenedSharpShift_apply (sc := sc) γ w ρ p L β₁ m Γ τf π
    (expPhaseC q τc) q a b' α ℓ₁ (A + Cc) hH (fun x e' ↦ differentiableOn_const _) hpt
  have hTb := differentiableOn_barWeakenedSharpShift_apply (sc := sc) γ w ρ p L β₁ m Γ τf π
    (expPhaseC q τc) q a b' α ℓ₁ V V' (A + Cc) hHb (fun x e' ↦ differentiableOn_const _) hptb
  have hEd : ∀ S', DifferentiableOn ℂ (fun ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (E X (A + ξ, Cc)) S')
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := fun S' ↦
    (hE X S').comp (((differentiableOn_const _).add differentiableOn_id).prodMk
      (differentiableOn_const _)) fun ξ hξ ↦ by
      have h := (contourDomain_mem (t := 1) he he1 hε hcharge hA hCc hξ
        (by rw [norm_one]; exact hr₁.le)).1
      rw [one_smul] at h
      exact hdomU h
  -- the three families
  have h0 : DifferentiableOn ℂ (fun ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V'
        (fun _ ↦ ξ) A Cc E y 0
        X σ) S)
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := by
    simp only [weakenedFirstFamily, Matrix.cons_val_zero, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    refine (differentiableOn_const _).sub (differentiableOn_repr_gaussianForm (fun k l ↦ ?_) S)
    rcases k with k | k <;> rcases l with l | l <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · refine (((differentiableOn_coe_inv_expPhaseC_apply q τc hAd k.1).fun_mul
        (hDPξ X k l)).fun_mul (differentiableOn_coe_expPhaseC_apply q τc hAd l.1)).congr
        fun ξ _ ↦ ?_
      dsimp only [weakenedDiracCell]
      rw [weakenedDiracPrimitive_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp,
        hφ (fun c ↦ (A + Cc + ξ) (LatticeLink.equivCubicalCell.symm c)), Matrix.mul_diagonal,
        Matrix.diagonal_mul]
    all_goals exact differentiableOn_const _
  have h1' : DifferentiableOn ℂ (fun ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V'
        (fun _ ↦ ξ) A Cc E y 1
        X σ) S)
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := by
    simp only [weakenedFirstFamily, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub,
      Finsupp.coe_sub, Pi.sub_apply]
    exact (differentiableOn_repr_map_pairMap_shiftRows activityLegSet hT hTb hEd S).sub
      (differentiableOn_const _)
  have h2' : DifferentiableOn ℂ (fun ξ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ ↦
      (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V'
        (fun _ ↦ ξ) A Cc E y 2
        X σ) S)
      {ξ | IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) ξ} := by
    simp only [weakenedFirstFamily, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      map_sub, Finsupp.coe_sub, Pi.sub_apply]
    exact (differentiableOn_repr_map_pairMap_shiftRows activityLegSet hT hTb
      (fun _ ↦ differentiableOn_const _) S).sub (differentiableOn_const _)
  fin_cases i
  exacts [h0, h1', h2']

/-- **The localized activity of the first families has continuous coefficients in a continuous
photon field** (the box-coordinate continuity of NLM1's `F(z, Y)`, so that its continuous even lift
is `F` itself): at the data of `differentiableOn_repr_weakenedFirstFamily_field`, for a photon field
`Zf x` depending continuously on `x` in a topological space and regular at the parameters with
coordinates `0` or `1` (families at the frame `τ = τ_f + τ_c ∘ β₁`), and any fixed linear map `φ`,
substitutions `sub`, shift and local terms,
the coefficients of `Loc (… Loc (φ ∘ Gᵢ(Zf x)) …)(Y)` are continuous in `x`
(`AbelianGauge.continuous_repr_finiteActivity`: the localizations read the families only at those
parameters, where `Gᵢ` is holomorphic in the field value). -/
theorem continuous_repr_finiteActivity_weakenedFirstFamily
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    [NeZero K'] {L : ℕ} [NeZero L] {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {e ε R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hr₁ : 1 < contourRadius₁ e ε)
    {A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain n Nc M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hθ : 0 ≤ θ) (hnear : ∀ Z : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) Z →
      ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ c,
      ‖(A + Cc + t • Z) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    (V V' : Matrix s s ℂ)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) n Nc M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (y : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    {Xs : Type*} [TopologicalSpace Xs]
    {Zf : Xs → ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hZc : ∀ σ' l, Continuous fun x ↦ Zf x σ' l)
    (hZr : ∀ x σ', (∀ i, σ' i = 0 ∨ σ' i = 1) →
      IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf x σ'))
    {I Mo ι₂ : Type*} [Finite I] [LinearOrder I] [AddCommGroup Mo] [Module ℂ Mo] [Fintype ι₂]
    [DecidableEq ι₂] (bN : Module.Basis I ℂ Mo)
    (φ : ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ Mo)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (P₀ : Finset (Fin 3 → ZMod K) →
      Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)))
    (Y' : Finset (Fin 3 → ZMod K) →
      Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) →
        Finset (Fin 3 → ZMod K))
    (sub : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ Mo →ₗ[ℂ] ExteriorAlgebra ℂ Mo)
    (𝒴 : Finset (Finset (Fin 3 → ZMod K))) (P₀₂ : Finset (Fin 3 → ZMod K) → Finset ι₂)
    (Y'₂ : Finset (Fin 3 → ZMod K) → Finset ι₂ → Finset (Fin 3 → ZMod K))
    (shift : (ι₂ → ℂ) → ExteriorAlgebra ℂ Mo →ₗ[ℂ] ExteriorAlgebra ℂ Mo)
    (Iℓ : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ Mo) (Y : Finset (Fin 3 → ZMod K))
    (S : Finset I) :
    Continuous fun x ↦ bN.ExteriorAlgebra.repr (finiteActivity 𝒳 P₀ Y' sub
      (fun i X t ↦ φ (weakenedFirstFamily γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ V V'
        (Zf x) A
        Cc E y i X t)) 𝒴 P₀₂ Y'₂ shift Iℓ Y) S := by
  refine continuous_repr_finiteActivity bN 𝒳 P₀ Y' sub (fun i X' _ σ h01 S' ↦ ?_) 𝒴 P₀₂ Y'₂ shift
    Iℓ Y S
  refine ExteriorAlgebra.continuous_repr_linearMap_apply
    (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2)) bN φ (fun S'' ↦ ?_) S'
  have hσ : ∀ c, ‖σ (.inr c)‖ ≤ r := fun c ↦ by
    rcases h01 (.inr c) with h | h <;> rw [h]
    · simpa using zero_le_one.trans hr
    · simpa using hr
  have h := (differentiableOn_repr_weakenedFirstFamily_field γ w ρ p β β₁ m A₀ ν Γ τ π q a b' α ℓ₁
    hbd hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hNK hdvd hodd hN3 hsc hr
    hQPQ hΛ hctr hτd hτr hτb τf τc hfr hθ₀ hA₀ hey hei h1 h2 hvG hrq hd htri hπ he he1 hε hcharge
    hr₁ hA hCc
    hθ hnear V V' hdomU hE y i X' S'' σ hσ).continuousOn.comp_continuous
      (continuous_pi fun l ↦ hZc (fun j ↦ σ (.inl j)) l) fun x ↦ hZr x _ fun j ↦ h01 (.inl j)
  -- the families read the photon field only at `σ ∘ inl`
  refine h.congr fun x ↦ ?_
  fin_cases i
  · simp only [Function.comp_apply, Fin.zero_eta, Fin.isValue, weakenedFirstFamily,
      Matrix.cons_val_zero]
  · simp only [Function.comp_apply, Fin.mk_one, Fin.isValue, weakenedFirstFamily,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp only [Function.comp_apply, Fin.reduceFinMk, weakenedFirstFamily, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

end AbelianGauge

namespace AbelianGauge

open Metric Parametrix ChamberDirac Extraction ExteriorAlgebra.WeightedEven

variable {M L k K K' sc : ℕ} [NeZero M] [NeZero L] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B Bc : Type*}
  [DecidableEq B] [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The continuous even lift of `F` is `F`** (the box-coordinate continuity of NLM1's
`F(z, Y)`, so that the local terms of `chamberFluctuationLogarithm` are `F` itself): at the data
of `weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le` that enter the first
families (`ℓ₁ = L^k`, the reference of `exists_firstFamilies_reference`, the transport smallness
of `transport_hypotheses_le`, `r₁ > 1` from `contourRadii_le`), the photon field
`Z(s'; z) = H(s) C C^{1/2}(s') z` of the box coordinates `z ∈ ∏ [-p₀, p₀]` regular on the
polydisc `‖σ'‖ ≤ r`, `r ≥ 1`, and even activities `𝓔`, `y`, the localized fluctuation activity
`F(z, Y)` has coefficients continuous in `z` in any basis
(`continuous_repr_finiteActivity_weakenedFirstFamily`), so for any weights its continuous even
lift has value `F(z, Y)` at every `z` (`WeightedEven.val_liftContinuous`). The families are at the
fine and coarse phases of a frame `τ = τ_f + τ_c ∘ β₁` (any `τ_c`; `τ_c = 0` gives coarse
phases `1`). -/
theorem val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    {b κ ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ α ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
      SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁)
    (hNK : sc * K = L ^ k * (L * (M * K')))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K'))) (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ}
    (hr : 1 ≤ r) (hℓ₁ : ℓ₁ = L ^ k)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) →
      Fin 3 → ZMod (L ^ k * (L * (M * K')))} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
      ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    {θ₀ θ₁ : ℝ}
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {e ε R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M R θ ((1 - e ^ ε) *
      connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hθ : 0 ≤ θ) (hR : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ R)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {p₀ : ℝ}
    (hZbox : ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ,
        (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
          (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (weakenedBasisFluctuation (L ^ k) L M K M K' k bE
            z σ'))
    (V V' : Matrix s s ℂ)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M *
      K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)}
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (bT μT hT ν' : ℝ) (m' : ℂ) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Y : Finset (Fin 3 → ZMod K)) {I : Type*} [Fintype I] [LinearOrder I]
    (bN : Module.Basis I ℂ ((((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)))
    (wv : I → ℝ) [Fact (∀ i, 0 < wv i)]
    (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) :
    val bN wv (liftContinuous bN wv (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
        m' E y 𝒳
        (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (z c : ℝ)) (A, Cc) Y) z) =
      chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
        m' E y 𝒳
        (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (z c : ℝ)) (A, Cc) Y := by
  subst hℓ₁
  have hn : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (L ^ k)
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  obtain ⟨A₀, ν, θ₀', θ₁', -, hA₀, hθ₀n, hθ₁n, href⟩ :=
    exists_firstFamilies_reference (K := K) (L := L) he
      (isSplitGaugeRegular_of_mem_splitGaugeDomain hA) (NeZero.pos M) hNK hR p hp
  have hθ₀le : θ₀' ≤ θ₀ := le_of_mul_le_mul_right (hθ₀n.trans hθ₀ℓ.ge) hn
  have hθ₁le : θ₁' ≤ θ₁ := le_of_mul_le_mul_right (hθ₁n.trans hθ₁ℓ.ge) hn
  have hθ₀ : 0 ≤ θ₀ :=
    le_of_mul_le_mul_right (by rw [zero_mul, hθ₀ℓ]; exact (Real.rpow_pos_of_pos he _).le) hn
  have hθ₁ : 0 ≤ θ₁ := le_of_mul_le_mul_right (by rw [zero_mul, hθ₁ℓ]; positivity) hn
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr₁ : 1 < contourRadius₁ e ε := by linarith only [h88, h41]
  -- NLM1's charge conditions give the transport smallness (as in the first-family bound)
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
  have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hL1) (by linarith only [hε])
  have hMe0 : 0 ≤ 160 * M * e ^ ε := by
    have := zero_le_one.trans hM
    positivity
  have hMe : 160 * M * e ^ ε ≤ 1 :=
    calc 160 * M * e ^ ε = 1 * (160 * M * e ^ ε) := (one_mul _).symm
      _ ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * (160 * M * e ^ ε) := mul_le_mul_of_nonneg_right hLp hMe0
      _ = 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by ring
      _ ≤ 1 := h160
  have hMa : e ^ ε ≤ M * e ^ ε := le_mul_of_one_le_left hea.le hM
  have he4 : e ^ ε ≤ 1 / 4 := by linarith only [hMe, hMa]
  have h3M : 3 * M * e ^ ε ≤ 1 := by linarith only [hMe, hMe0]
  obtain ⟨-, -, h2⟩ := transport_hypotheses_le he hε he4 hM h3M hsmall hL1 h160 hq hθ₀ℓ.le hθ₁
    hθ₁ℓ.le hscM hΛL
  refine val_liftContinuous (fun S ↦ ?_) (fun z ↦ chamberFiniteActivity_mem_even γ w ρ p β₁ m Γ
    τf π (expPhaseC q τc) q a b' α (L ^ k) c' V V' bT μT hT ν' m' hEe hye 𝒳 _ _ Y) z
  have key := continuous_repr_finiteActivity_weakenedFirstFamily (γ := γ) (w := w) (ρ := ρ) (p := p)
    (β := β) (β₁ := β₁) (m := m) (A₀ := A₀) (ν := ν) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a)
    (b' := b') (α := α) (ℓ₁ := L ^ k) (ι₂ := Fin 3 → ZMod K) (hbd := hbd) (hp := hp)
    (hβt := hβt) (hβ₁t := hβ₁t)
    (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy)
    (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hNK)
    (hdvd := hdvd) (hodd := hodd) (hN3 := hN3) (hsc := hsc) (hr := hr) (hQPQ := hQPQ) (hΛ := hΛ)
    (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb) (τf := τf) (τc := τc) (hfr := hfr)
    (hθ₀ := hθ₀)
    (hA₀ := fun k x μ hx ↦ (hA₀ k x μ hx).trans hθ₀le) (hey := hey) (hei := hei) (h1 := h1)
    (h2 := h2) (hvG := hvG) (hrq := hrq) (hd := hd) (htri := htri) (hπ := hπ) (he := he)
    (he1 := he1) (hε := hε) (hcharge := hcharge) (hr₁ := hr₁) (hA := hA) (hCc := hCc) (hθ := hθ)
    (hnear := fun Z hZ t ht c ↦
      (href (isDifferenceBounded_of_mem_differenceDomain hCc) hZ t ht c).trans hθ₁le)
    (V := V) (V' := V') (hdomU := hdomU) (hE := hE) (y := y)
    (Zf := fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀ ↦ weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (z c : ℝ))
    (hZc := fun σ' l ↦ by
      simp only [weakenedBasisFluctuation, mulVec, dotProduct]
      exact continuous_finsetSum _ fun Υ _ ↦ continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_apply Υ))))
    (hZr := fun z σ' h01 ↦ hZbox _ (fun c ↦ abs_le.2 (z c).2) σ' fun i ↦ by
      rcases h01 i with h | h <;> rw [h]
      · simpa using zero_le_one.trans hr
      · simpa using hr)
    (bN := bN) (φ := (ExteriorAlgebra.map (LinearMap.inr ℂ
      (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)).toLinearMap)
    (𝒳 := 𝒳) (Y := Y) (S := S)
  unfold chamberFiniteActivity
  simp only [← AlgHom.toLinearMap_apply]
  exact key _ _ _ _ _ _ _ _

/-- **The contour radius and the transport smallness at NLM1's charge conditions**:
`r₁ > 1` (`contourRadii_le`) and `2 |q| Λ θ₁ ≤ 1` (`transport_hypotheses_le`, through
`e^ε ≤ 1/4` and `3 M e^ε ≤ 1` from `160 L^{1+3ε/2} M e^ε ≤ 1`): the premises `hr₁`, `h2` of the
holomorphy of the chamber families on `R̃_k^- × 𝔛_k`. -/
theorem one_lt_contourRadius₁_and_transport_le {e ε M q θ₀ θ₁ Λ : ℝ} {L ℓ₁ sc : ℕ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hL1 : 1 ≤ L)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hq : |q| = e)
    (hθ₀ : θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε)) (hθ₁0 : 0 ≤ θ₁)
    (hθ₁ : θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hsc : (sc : ℝ) ≤ M * ℓ₁) (hΛ : Λ ≤ 3 * (L * ℓ₁)) :
    1 < contourRadius₁ e ε ∧ 2 * |q| * (Λ * θ₁) ≤ 1 := by
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
  have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hL1) (by linarith only [hε])
  have hMe0 : 0 ≤ 160 * M * e ^ ε := by
    have := zero_le_one.trans hM
    positivity
  have hMe : 160 * M * e ^ ε ≤ 1 :=
    calc 160 * M * e ^ ε = 1 * (160 * M * e ^ ε) := (one_mul _).symm
      _ ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * (160 * M * e ^ ε) := mul_le_mul_of_nonneg_right hLp hMe0
      _ = 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by ring
      _ ≤ 1 := h160
  have hMa : e ^ ε ≤ M * e ^ ε := le_mul_of_one_le_left hea.le hM
  have he4 : e ^ ε ≤ 1 / 4 := by linarith only [hMe, hMa]
  have h3M : 3 * M * e ^ ε ≤ 1 := by linarith only [hMe, hMe0]
  exact ⟨by linarith only [h88, h41], (transport_hypotheses_le he hε he4 hM h3M hsmall hL1 h160
    hq hθ₀ hθ₁0 hθ₁ hsc hΛ).2.2⟩

end AbelianGauge

/-! ### The incoming data along the complex line -/

section DataLine

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A point of the Cauchy disc stays in the four-fold ball**: if `‖x‖ ≤ c`,
`‖y - x‖ ≤ δ c` and `‖t‖ δ ≤ 3`, then `‖lineMap x y t‖ ≤ 4 c`. -/
theorem norm_lineMap_le_of_le {x y : E} {c δ : ℝ} {t : ℂ} (hc : 0 ≤ c) (h₁ : ‖x‖ ≤ c)
    (h₂₁ : ‖y - x‖ ≤ δ * c) (ht : ‖t‖ * δ ≤ 3) : ‖AffineMap.lineMap x y t‖ ≤ 4 * c := by
  rw [AffineMap.lineMap_apply_module', add_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  nlinarith [mul_le_mul_of_nonneg_left h₂₁ (norm_nonneg t), mul_nonneg (sub_nonneg.2 ht) hc]

end DataLine

namespace ExteriorAlgebra

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  {b : Module.Basis I ℂ M} {w : I → ℝ}

/-- **The weighted coefficient norm on the Cauchy disc**: if `‖x‖_w ≤ c`, `‖y - x‖_w ≤ δ c` and
`‖t‖ δ ≤ 3`, then `‖lineMap x y t‖_w ≤ 4 c`. -/
theorem weightedCoeffNorm_lineMap_le_of_le (hw : 0 ≤ w) {x y : ExteriorAlgebra ℂ M} {c δ : ℝ}
    {t : ℂ} (hc : 0 ≤ c) (h₁ : weightedCoeffNorm b w x ≤ c)
    (h₂₁ : weightedCoeffNorm b w (y - x) ≤ δ * c) (ht : ‖t‖ * δ ≤ 3) :
    weightedCoeffNorm b w (AffineMap.lineMap x y t) ≤ 4 * c := by
  rw [AffineMap.lineMap_apply_module', add_comm]
  refine (weightedCoeffNorm_add_le hw _ _).trans ?_
  have hs := weightedCoeffNorm_smul_le (b := b) hw t (y - x)
  nlinarith [mul_le_mul_of_nonneg_left h₂₁ (norm_nonneg t), mul_nonneg (sub_nonneg.2 ht) hc]

end ExteriorAlgebra

namespace AbelianGauge.Extraction

variable {C D G : Type*} [LinearOrder G]

/-- **Analyticity along a line of families**: if `E₁`, `E₂` are analytic on `U`, so is
`lineMap E₁ E₂ t`. -/
theorem IsAnalyticOn.lineMap [Finite G] [NormedAddCommGroup D] [NormedSpace ℂ D] {U : Set D}
    {E₁ E₂ : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (h₁ : IsAnalyticOn U E₁) (h₂ : IsAnalyticOn U E₂) (t : ℂ) :
    IsAnalyticOn U (AffineMap.lineMap E₁ E₂ t) := fun X S ↦ by
  refine (((h₁ X S).const_mul (1 - t)).add ((h₂ X S).const_mul t)).congr fun ζ _ ↦ ?_
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- **The activity norm on the Cauchy disc**: if `‖E₁‖ ≤ c`, `‖E₂ - E₁‖ ≤ δ c` and `‖t‖ δ ≤ 3`,
then `‖lineMap E₁ E₂ t‖ ≤ 4 c` (`activityNorm_add_le`, `activityNorm_smul_le`). -/
theorem activityNorm_lineMap_le_of_le [Fintype G] {w : G → ℝ} (hw : 0 ≤ w) {κ : ℝ}
    {d : Finset C → ℝ} {dom : Set D} {E₁ E₂ : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    {c δ : ℝ} {t : ℂ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (h₁ : activityNorm w κ d dom E₁ ≤ ENNReal.ofReal c)
    (h₂₁ : activityNorm w κ d dom (E₂ - E₁) ≤ ENNReal.ofReal (δ * c)) (ht : ‖t‖ * δ ≤ 3) :
    activityNorm w κ d dom (AffineMap.lineMap E₁ E₂ t) ≤ ENNReal.ofReal (4 * c) := by
  rw [AffineMap.lineMap_apply_module', add_comm]
  refine (activityNorm_add_le hw _ _).trans ((add_le_add h₁
    ((activityNorm_smul_le hw t _).trans (mul_le_mul_right h₂₁ _))).trans ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_add hc (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.2 ht) hc])

end AbelianGauge.Extraction

/-! ### The incoming data `(m', 𝓔^r, y)` from `(m, 𝓔)` -/

namespace LatticeGauge

/-- **`M^d` sites per cube** (the equality case of `card_filter_cubeIndex_eq_le`): a cube of
side `M` of the torus `(ℤ/M K)^ι` has exactly `M^d` sites, since the `K^d` fibres of `cubeIndex`
exhaust the `(M K)^d` sites and none has more than `M^d`. -/
theorem card_filter_cubeIndex_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {Mc K : ℕ}
    [NeZero (Mc * K)] (c : ι → ZMod K) :
    #(univ.filter fun y : ι → ZMod (Mc * K) ↦ cubeIndex Mc K y = c) = Mc ^ Fintype.card ι := by
  have : NeZero K := ⟨fun h ↦ NeZero.ne (Mc * K) (by rw [h, mul_zero])⟩
  refine (card_filter_cubeIndex_eq_le c).antisymm (not_lt.1 fun hlt ↦ ?_)
  have htot := card_eq_sum_card_fiberwise (s := (univ : Finset (ι → ZMod (Mc * K))))
    (t := (univ : Finset (ι → ZMod K))) (f := cubeIndex Mc K) fun _ _ ↦ mem_univ _
  have hlt' : ∑ c' : ι → ZMod K, #(univ.filter fun y : ι → ZMod (Mc * K) ↦
      cubeIndex Mc K y = c') < ∑ _c' : ι → ZMod K, Mc ^ Fintype.card ι :=
    sum_lt_sum (fun c' _ ↦ card_filter_cubeIndex_eq_le c') ⟨c, mem_univ _, hlt⟩
  rw [← htot] at hlt'
  simp only [card_univ, Fintype.card_fun, ZMod.card, sum_const, smul_eq_mul, mul_pow] at hlt'
  exact lt_irrefl _ (hlt'.trans_eq (mul_comm _ _))

end LatticeGauge

namespace AbelianGauge.Extraction

section IncomingData

variable {G C V s D : Type*} [LinearOrder G] [DecidableEq C] [Fintype V] (cube : V → C)
  (ψ ψb : V × s → G)

/-- **The remainder is complex-linear in the family**: `R(𝓔 - 𝓔') = R𝓔 - R𝓔'`, the extracted
coefficients being linear in the zero-connection activity. -/
theorem remainderFamily_sub [Fintype G] [Fintype s] (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (ζ₀ : D)
    (E E' : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ (E - E') =
      remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E - remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E' := by
  funext X ζ
  simp only [remainderFamily, remainder, Pi.sub_apply]
  split_ifs
  · have hv : vacuumCoeff cube ν (fun Y ↦ E Y ζ₀ - E' Y ζ₀) X =
        vacuumCoeff cube ν (fun Y ↦ E Y ζ₀) X - vacuumCoeff cube ν (fun Y ↦ E' Y ζ₀) X := by
      simp only [vacuumCoeff, map_sub, mul_sub]
    have hm : massCoeff cube ψ ψb ν σ (fun Y ↦ E Y ζ₀ - E' Y ζ₀) X =
        massCoeff cube ψ ψb ν σ (fun Y ↦ E Y ζ₀) X -
          massCoeff cube ψ ψb ν σ (fun Y ↦ E' Y ζ₀) X := by
      ext β β'
      simp only [massCoeff, map_sub, mul_sub, sum_sub_distrib, Matrix.sub_apply, Matrix.of_apply]
    have hd (A A' : Matrix s s ℂ) : diagBilin cube ψ ψb ν (A - A') X =
        diagBilin cube ψ ψb ν A X - diagBilin cube ψ ψb ν A' X := by
      simp only [diagBilin, Matrix.sub_apply, mul_sub, sub_smul, sum_sub_distrib]
    rw [hv, hm, hd, sub_mul, sub_smul]
    abel
  · rfl

/-- **The mass counterterm is complex-linear**: `M(𝓔 - 𝓔') = M(𝓔) - M(𝓔')`. -/
theorem massCounterterm_sub [Finite G] (𝒮 : Finset (Finset C)) (ν : ℝ) (σ : Finset C → V → ℂ)
    (E₀ E₀' : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) :
    massCounterterm cube ψ ψb 𝒮 ν σ (E₀ - E₀') q =
      massCounterterm cube ψ ψb 𝒮 ν σ E₀ q - massCounterterm cube ψ ψb 𝒮 ν σ E₀' q := by
  ext β β'
  simp only [massCounterterm, massCoeff, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib,
    Matrix.neg_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply]
  abel

/-- **Witness of the scalar extraction** `M(𝓔) = m(𝓔) 1`: the zero activity has `m(0) = 0`. -/
theorem massCounterterm_zero [Finite G] [DecidableEq s] (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (q : C) :
    massCounterterm cube ψ ψb 𝒮 ν σ 0 q = (0 : ℂ) • 1 := by
  ext β β'
  simp [massCounterterm, massCoeff]

/-- **The diagonal bilinear is even.** -/
theorem diagBilin_mem_even [Finite G] [Fintype s] (ν : ℝ) (A : Matrix s s ℂ) (X : Finset C) :
    diagBilin cube ψ ψb ν A X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := by
  rw [diagBilin]
  exact Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.sum_mem _ fun β _ ↦
    Subalgebra.sum_mem _ fun β' _ ↦ Subalgebra.smul_mem _ (ι_mul_ι_mem_even _ _) _

/-- **The remainder of an even family is even**: it subtracts a multiple of `1` and a diagonal
bilinear. -/
theorem remainderFamily_mem_even [Fintype G] [Fintype s] (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ)
    (ζ₀ : D) {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ))) (X : Finset C)
    (ζ : D) :
    remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E X ζ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := by
  simp only [remainderFamily, remainder]
  split_ifs
  · exact Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (hE X ζ)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)) (diagBilin_mem_even cube ψ ψb ν _ X)
  · exact hE X ζ

end IncomingData

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

section IncomingChamber

/-- **The mass form is complex-linear in the mass**:
`I[m₁, 0](X) - I[m₂, 0](X) = I[m₁ - m₂, 0](X)` for the local interaction terms without activity,
i.e. `y = -m ⟨ψ̄, ψ⟩_□` is linear in `m`. -/
theorem localInteraction_zero_sub {G C V s : Type*} [Finite G] [LinearOrder G] [DecidableEq C]
    [Fintype V] [Fintype s] [DecidableEq s] (cube : V → C) (ψ ψb : V × s → G) (ν : ℝ)
    (m₁ m₂ : ℂ) (X : Finset C) :
    localInteraction cube ψ ψb ν m₁ 0 X - localInteraction cube ψ ψb ν m₂ 0 X =
      localInteraction cube ψ ψb ν (m₁ - m₂) 0 X := by
  simp only [localInteraction, Pi.zero_apply, zero_sub]
  split_ifs
  · rw [sub_smul]
    abel
  · simp

/-- **The mass form has its value only on single cubes.** -/
theorem exists_eq_singleton_of_localInteraction_zero_ne_zero {G C V s : Type*} [Finite G]
    [LinearOrder G] [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s] (cube : V → C)
    (ψ ψb : V × s → G) (ν : ℝ) (m : ℂ) (X : Finset C)
    (hX : localInteraction cube ψ ψb ν m 0 X ≠ 0) : ∃ c, X = {c} := by
  by_contra h
  refine hX ?_
  have h1 : X.card ≠ 1 := fun h1 ↦ h (Finset.card_eq_one.1 h1)
  simp only [localInteraction, Pi.zero_apply, h1, ite_false, sub_zero]

/-- **The chamber volume of a polymer is at least `M³`**: on the fine torus `(ℤ/N)³`,
`N = s_c K`, with site measure `ν · 48 s_c³ = M³`, a nonempty polymer contains a cube of exactly
`48 s_c³` chamber sites (`card_filter_cubeIndex_eq`). -/
theorem le_polymerVolume_cubeIndex {N sc K : ℕ} [NeZero N] (hNK : sc * K = N) {ν M : ℝ}
    (hν : 0 ≤ ν) (hvol : ν * (48 * sc ^ 3) = M ^ 3) {X : Finset (Fin 3 → ZMod K)}
    (hX : X.Nonempty) :
    M ^ 3 ≤ polymerVolume (fun x : ChamberSite N ↦ cubeIndex sc K x.1) ν X := by
  subst hNK
  obtain ⟨c, hc⟩ := hX
  have e : sitesOver (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1) {c} =
      (univ.filter fun y : Fin 3 → ZMod (sc * K) ↦ cubeIndex sc K y = c) ×ˢ
        (univ : Finset (SignedPerm (Fin 3))) := by
    ext ⟨y, g⟩
    simp [sitesOver]
  have h2 : Fintype.card (SignedPerm (Fin 3)) = 48 := by
    rw [← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hsub : sitesOver (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1) {c} ⊆
      sitesOver (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1) X := fun v hv ↦ by
    simp only [sitesOver, mem_filter, mem_univ, true_and, mem_singleton] at hv ⊢
    exact hv ▸ hc
  have hcard := card_le_card hsub
  rw [e, card_product, card_univ, h2, card_filter_cubeIndex_eq, Fintype.card_fin] at hcard
  rw [← hvol, polymerVolume]
  refine mul_le_mul_of_nonneg_left ?_ hν
  have h' : ((sc ^ 3 * 48 : ℕ) : ℝ) ≤ (#(sitesOver (fun x : ChamberSite (sc * K) ↦
      cubeIndex sc K x.1) X) : ℝ) := by exact_mod_cast hcard
  push_cast at h'
  linarith

/-- **The mass form bound on the incoming data** (NLM1, proof of Proposition 5.4,
`‖⟨ψ̄, ψ⟩_□‖_h = 4 M³ h_{k,1}²`): with ordinary generators of weight `h_{k,1} = e^{-1/4}`, the
chamber volume `ν · 48 s_c³ = M³` and at most four spins, `|m| ≤ c · 2 e^{3/4-8ε}` gives
`‖-m ⟨ψ̄, ψ⟩_□‖ ≤ c · 8 M³ e^{1/4-8ε}` on every polymer. -/
theorem weightedCoeffNorm_localInteraction_zero_le {N sc K : ℕ} [NeZero N] {s B₁ : Type*}
    [Fintype s] [DecidableEq s] [Fintype B₁] [LinearOrder (FirstLeg N sc s B₁)]
    (hNK : sc * K = N) {e ε CT ν M c : ℝ} (he : 0 < e) (hCT : 0 ≤ CT) (hν : 0 ≤ ν)
    (hvol : ν * (48 * sc ^ 3) = M ^ 3) (hs4 : Fintype.card s ≤ 4) (hc : 0 ≤ c) {m : ℂ}
    (hm : ‖m‖ ≤ c * (2 * e ^ (3 / 4 - 8 * ε))) (X : Finset (Fin 3 → ZMod K)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
        (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1) (ordinaryGen N sc s B₁ 0)
          (ordinaryGen N sc s B₁ 1) ν m 0 X) ≤ c * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) := by
  have he' : ∀ x : ℝ, 0 ≤ e ^ x := fun x ↦ (Real.rpow_pos_of_pos he x).le
  refine (weightedCoeffNorm_localInteraction_le
    (cube := fun x : ChamberSite N ↦ cubeIndex sc K x.1)
    (ψ := ordinaryGen N sc s B₁ 0) (ψb := ordinaryGen N sc s B₁ 1)
    (legWeight_nonneg (mul_nonneg hCT (he' _)) (he' _) (he' _)) (h := e ^ (-1 / 4 : ℝ))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hν m 0 X).trans ?_
  rw [Pi.zero_apply, weightedCoeffNorm_zero, zero_add]
  have hM3 : 0 ≤ M ^ 3 := by rw [← hvol]; positivity
  have h8 := he' (1 / 4 - 8 * ε)
  have h0 : 0 ≤ c * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) := by positivity
  split_ifs with hX1
  · obtain ⟨c', rfl⟩ := Finset.card_eq_one.1 hX1
    have hsq : (e ^ (-1 / 4 : ℝ)) ^ 2 * e ^ (3 / 4 - 8 * ε) = e ^ (1 / 4 - 8 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
      congr 1
      push_cast
      ring
    have hV := polymerVolume_cubeIndex_singleton_le hNK hν hvol c'
    have hV0 : 0 ≤ polymerVolume (fun x : ChamberSite N ↦ cubeIndex sc K x.1) ν {c'} :=
      mul_nonneg hν (Nat.cast_nonneg _)
    have hs4' : (Fintype.card s : ℝ) ≤ 4 := by exact_mod_cast hs4
    have h4 := he' (-1 / 4 : ℝ)
    have h34 := he' (3 / 4 - 8 * ε)
    calc ‖m‖ * (polymerVolume (fun x : ChamberSite N ↦ cubeIndex sc K x.1) ν {c'} *
          (e ^ (-1 / 4 : ℝ)) ^ 2 * Fintype.card s)
        ≤ c * (2 * e ^ (3 / 4 - 8 * ε)) * (M ^ 3 * (e ^ (-1 / 4 : ℝ)) ^ 2 * 4) :=
          mul_le_mul hm (mul_le_mul (mul_le_mul_of_nonneg_right hV (sq_nonneg _)) hs4'
            (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = c * (8 * M ^ 3 * ((e ^ (-1 / 4 : ℝ)) ^ 2 * e ^ (3 / 4 - 8 * ε))) := by ring
      _ = c * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) := by rw [hsq]
  · exact h0

/-- **The scalar mass extraction bound at the chamber generators** ([RN1,
eq:rg-counterterm-bounds], `|m(𝓔)| ≤ K_pol M^{-3} e_k^{1/2} ‖𝓔‖_k^x`): if the mass counterterm
of `𝓔` at `ζ₀` is `m₀ 1` (RN1's `M(𝓔) = m(𝓔) 1`, prop:rg-scalar-counterterms) and `‖𝓔‖ ≤ B` on
a domain containing `ζ₀`, over wall-connected polymers and signs of modulus one, with ordinary
generators of weight `h_{k,1} = e^{-1/4}` and chamber volume `ν · 48 s_c³ = M³`, then
`‖m₀‖ ≤ K_pol B / (M³ h_{k,1}²)` (`sum_norm_massCounterterm_le_count₀`, `Vol(X) ≥ M³`). -/
theorem norm_le_of_massCounterterm_eq_smul_one {N sc K : ℕ} [NeZero N] {s B₁ D : Type*}
    [Fintype s] [DecidableEq s] [Nonempty s] [Fintype B₁] [LinearOrder (FirstLeg N sc s B₁)]
    (hNK : sc * K = N) {e ε CT ν M κ B : ℝ} (he : 0 < e) (hCT : 0 ≤ CT) (hν : 0 ≤ ν)
    (hvol : ν * (48 * sc ^ 3) = M ^ 3) (hM : 0 < M) (hκ : Polymer.decay₀ ≤ κ) (hB : 0 ≤ B)
    {𝒮 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒮 : ∀ X ∈ 𝒮, ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite N → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    {dom : Set D} {ζ₀ : D} (hζ₀ : ζ₀ ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod K) → D → ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)}
    (h𝓔 : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κ (Polymer.size K) dom 𝓔 ≤ ENNReal.ofReal B) {m₀ : ℂ} (q : Fin 3 → ZMod K)
    (hm₀ : massCounterterm (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (ordinaryGen N sc s B₁ 0) (ordinaryGen N sc s B₁ 1) 𝒮 ν σ (fun X ↦ 𝓔 X ζ₀) q = m₀ • 1) :
    ‖m₀‖ ≤ Polymer.count₀ * B / (M ^ 3 * (e ^ (-1 / 4 : ℝ)) ^ 2) := by
  have hM3 : 0 < M ^ 3 := pow_pos hM 3
  have hνpos : 0 < ν := lt_of_le_of_ne hν fun h ↦ by
    rw [← h, zero_mul] at hvol
    exact hM3.ne hvol
  have hvolX : ∀ X ∈ 𝒮, M ^ 3 ≤ polymerVolume (fun x : ChamberSite N ↦ cubeIndex sc K x.1) ν X :=
    fun X hX ↦ le_polymerVolume_cubeIndex hNK hν hvol
      (let ⟨x⟩ := (h𝒮 X hX).nonempty; ⟨x.1, x.2⟩)
  have hne : ∀ X ∈ 𝒮, (sitesOver (fun x : ChamberSite N ↦ cubeIndex sc K x.1) X).Nonempty := by
    intro X hX
    refine Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    have := hvolX X hX
    rw [polymerVolume, h0, Nat.cast_zero, mul_zero] at this
    linarith
  have he' : ∀ x : ℝ, 0 ≤ e ^ x := fun x ↦ (Real.rpow_pos_of_pos he x).le
  have hsum := sum_norm_massCounterterm_le_count₀ (ordinaryGen_injective 0)
    (ordinaryGen_injective 1) ordinaryGen_one_ne_zero
    (legWeight_nonneg (mul_nonneg hCT (he' _)) (he' _) (he' _)) (h := e ^ (-1 / 4 : ℝ))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (Real.rpow_pos_of_pos he _) h𝒮 hνpos σ hσ (fun X ↦ 𝓔 X ζ₀) hne
    hM3 hvolX (fun X _ ↦ (activityNorm_le_iff hB).1 h𝓔 X ζ₀ hζ₀) hB hκ q
  generalize massCounterterm (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
    (ordinaryGen N sc s B₁ 0) (ordinaryGen N sc s B₁ 1) 𝒮 ν σ (fun X ↦ 𝓔 X ζ₀) q = Mq at hm₀ hsum
  subst hm₀
  obtain ⟨β₀⟩ := ‹Nonempty s›
  refine le_trans ?_ hsum
  calc ‖m₀‖ = ‖(m₀ • (1 : Matrix s s ℂ)) β₀ β₀‖ := by simp
    _ ≤ ∑ β', ‖(m₀ • (1 : Matrix s s ℂ)) β₀ β'‖ :=
        single_le_sum (f := fun β' ↦ ‖(m₀ • (1 : Matrix s s ℂ)) β₀ β'‖)
          (fun _ _ ↦ norm_nonneg _) (mem_univ β₀)
    _ ≤ ∑ β, ∑ β', ‖(m₀ • (1 : Matrix s s ℂ)) β β'‖ :=
        single_le_sum (f := fun β ↦ ∑ β', ‖(m₀ • (1 : Matrix s s ℂ)) β β'‖)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ β₀)

/-- **The mass window against the activity window**: if `K_pol e^ε ≤ M³`, then
`K_pol B / (M³ h_{k,1}²) ≤ w_k^m (B / w_k^E)` with `h_{k,1} = e^{-1/4}`,
`w_k^m = e^{3/4-8ε}`, `w_k^E = e^{1/4-7ε}` (eq:rg-windows). -/
theorem mul_div_le_mul_div_of_mul_rpow_le {e ε M c B : ℝ} (he : 0 < e) (hM : 0 < M)
    (hB : 0 ≤ B) (hc : c * e ^ ε ≤ M ^ 3) :
    c * B / (M ^ 3 * (e ^ (-1 / 4 : ℝ)) ^ 2) ≤
      e ^ (3 / 4 - 8 * ε) * (B / e ^ (1 / 4 - 7 * ε)) := by
  have hM3 : 0 < M ^ 3 := pow_pos hM 3
  have h1 : (e ^ (-1 / 4 : ℝ)) ^ 2 = (e ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_neg he.le]
    norm_num
  have h2 : e ^ (3 / 4 - 8 * ε) = e ^ (1 / 2 : ℝ) * e ^ (1 / 4 - 7 * ε) * (e ^ ε)⁻¹ := by
    rw [← Real.rpow_neg he.le, ← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  have ha := Real.rpow_pos_of_pos he (1 / 2 : ℝ)
  have hb := Real.rpow_pos_of_pos he (1 / 4 - 7 * ε)
  have hε := Real.rpow_pos_of_pos he ε
  rw [h1, h2]
  have lhs : c * B / (M ^ 3 * (e ^ (1 / 2 : ℝ))⁻¹) = c / M ^ 3 * (B * e ^ (1 / 2 : ℝ)) := by
    field_simp
  have rhs : e ^ (1 / 2 : ℝ) * e ^ (1 / 4 - 7 * ε) * (e ^ ε)⁻¹ * (B / e ^ (1 / 4 - 7 * ε)) =
      (e ^ ε)⁻¹ * (B * e ^ (1 / 2 : ℝ)) := by
    field_simp
  rw [lhs, rhs]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB ha.le)
  rw [div_le_iff₀ hM3, inv_mul_eq_div, le_div_iff₀ hε]
  exact hc

/-- **`K_pol e^ε ≤ M³`** from NLM1's smallness `c_S L³ e^ε ≤ 1`
(`10⁵ c_X⁵ K_pol⁵ e^{6κ} L³ e^ε ≤ 1`, `c_X K_pol ≥ 1`) for `M ≥ 1`. -/
theorem count₀_mul_rpow_le_pow_of_small {e ε κd L M : ℝ} (he : 0 < e) (hκd : 0 ≤ κd)
    (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hcSL : 10 ^ 5 * Polymer.sizeConst ^ 5 * Polymer.count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 *
      e ^ ε ≤ 1) :
    Polymer.count₀ * e ^ ε ≤ M ^ 3 := by
  have hX := Polymer.one_le_sizeConst_mul_count₀
  have hc0 : 0 ≤ Polymer.count₀ := div_nonneg (Real.exp_pos _).le (by norm_num)
  have hs : Polymer.sizeConst = 54 := rfl
  have h1 : Polymer.count₀ ≤ Polymer.sizeConst * Polymer.count₀ := by rw [hs]; linarith
  have h2 : Polymer.sizeConst * Polymer.count₀ ≤ (Polymer.sizeConst * Polymer.count₀) ^ 5 :=
    le_self_pow₀ hX (by norm_num)
  have hE : 1 ≤ Real.exp (6 * κd) := Real.one_le_exp (by linarith)
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hp : 0 ≤ Polymer.sizeConst ^ 5 * Polymer.count₀ ^ 5 := by rw [hs]; positivity
  have h3 : (Polymer.sizeConst * Polymer.count₀) ^ 5 ≤
      10 ^ 5 * Polymer.sizeConst ^ 5 * Polymer.count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 := by
    rw [mul_pow]
    calc Polymer.sizeConst ^ 5 * Polymer.count₀ ^ 5
        = 1 * (Polymer.sizeConst ^ 5 * Polymer.count₀ ^ 5) * 1 * 1 := by ring
      _ ≤ 10 ^ 5 * (Polymer.sizeConst ^ 5 * Polymer.count₀ ^ 5) * Real.exp (6 * κd) * L ^ 3 := by
          gcongr
          norm_num
      _ = _ := by ring
  have hε := (Real.rpow_pos_of_pos he ε).le
  calc Polymer.count₀ * e ^ ε
      ≤ 10 ^ 5 * Polymer.sizeConst ^ 5 * Polymer.count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 *
          e ^ ε := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3)) hε
    _ ≤ 1 := hcSL
    _ ≤ M ^ 3 := one_le_pow₀ hM

end IncomingChamber

end AbelianGauge

/-! ### The Lipschitz clause at the chamber objects -/

namespace AbelianGauge

section ChamberLipschitz

open Metric Parametrix ChamberDirac Localization Extraction Polymer SimpleGraph MeasureTheory
  EuclideanSpace ExteriorAlgebra.WeightedEven

variable {M : ℕ} {L k Kc K' sc : ℕ} [NeZero L] [NeZero M] [NeZero Kc] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B Bc : Type*}
  [DecidableEq B] [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **Reduction of [NL1, eq:rgnl-coupling-Lipschitz] at the chamber objects**
(prop:rgnl-scaled-correction, QED3.tex:12533–12538 at 31a47c5) to the data of
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains`, at two incoming data
`dᵢ = (m'ᵢ, 𝓔ᵢ, yᵢ)` of the localized fluctuation activity and `0 ≤ θ`: if `d₁` lies in the
quarter `‖m'‖ ≤ 2 e^{3/4-8ε}`, `‖𝓔‖ ≤ 3 e^{1/4-7ε}`, `‖y‖ ≤ 8 M³ e^{1/4-8ε}` of the four-fold
ball of that theorem and `d₂ - d₁` is within `δ` times these radii, `0 ≤ δ < 3`, then
`‖E^*(d₂) - E^*(d₁)‖_{k+1} ≤ e^{1/4-6ε} (2δ/3)`. On the disc `‖t‖ δ < 3` the data
`lineMap d₁ d₂ t` lie in the four-fold ball, the local terms are `lineMap V₁ V₂ t`
(`liftContinuous_chamberFiniteActivity_lineMap`, the endpoint lifts from
`val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`) and obey eq:rgnl-F-bound
(`weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le`), so
`activityNorm_sub_reblockFamily_fluctuationActivity_le` applies. The families are at the fine and
coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` of a frame `τ = τ_f + τ_c ∘ β₁` (`τ_c` real of length
`Λ_c`); `ρ_c = e^{|q| Λ_c θ₁}` enters `hG₁` (`ρ_c²`), `hsJ` and `hCW` (`ρ_c`) only (Divergences
DEF-CHAMBER-HK-PHASE; `smallCharge_of_uniform` derives them from the printed conditions). The form
in the incoming `(m, 𝓔) ∈ Ball_k^x(1)` is
`activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_ball`. -/
theorem activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m₁ m₂ : ℂ)
    (E₁ E₂ : Finset (Fin 3 → ZMod (L * Kc)) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y₁ y₂ : Finset (Fin 3 → ZMod (L * Kc)) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * Kc))
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    {dom' : Set D'}
    (hsK : sc * (L * Kc) = L ^ k * (L * (M * K')))
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hL : Odd L) (hMK : M * (L * Kc) = L * (M * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ)
    {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
      SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K'))) (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r) (hℓ₁ : ℓ₁ = L ^ k)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
      K')))} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
      ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ}
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) {e ε CT θ : ℝ} (he : 0 < e) (he1 : e ≤
      1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hZbox : ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * Kc)) ⊕ (Fin 3 → ZMod K') → ℂ,
        (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
          (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (weakenedBasisFluctuation (L ^ k) L M (L *
            Kc) M K' k bE z σ'))
    (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 3) (hθ : 0 ≤ θ)
    (hE₁ : IsAnalyticOn U E₁) (hE₂ : IsAnalyticOn U E₂)
    (hnorm₁ : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        (L * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E₁ ≤ ENNReal.ofReal (3 * e ^ (1 / 4 - 7 * ε)))
    (hnorm₂₁ : activityNorm
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        (L * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (E₂ - E₁) ≤
      ENNReal.ofReal (δ * (3 * e ^ (1 / 4 - 7 * ε))))
    (hy₁ : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y₁ X) ≤
        8 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy₂₁ : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y₂ X - y₁ X) ≤
        δ * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)))
    (hy1₁ : ∀ X, y₁ X ≠ 0 → ∃ c, X = {c}) (hy1₂ : ∀ X, y₂ X ≠ 0 → ∃ c, X = {c})
    (hEe₁ : ∀ X ζ, E₁ X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hEe₂ : ∀ X ζ, E₂ X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hye₁ : ∀ X, y₁ X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hye₂ : ∀ X, y₂ X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hwW7 : wW ≤ 7)
    (hwl : wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4))
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    (hν' : 0 ≤ ν') (hvol : ν' * (48 * sc ^ 3) = M ^ 3)
    (hm₁ : ‖m₁‖ ≤ 2 * e ^ (3 / 4 - 8 * ε)) (hm₂₁ : ‖m₂ - m₁‖ ≤ δ * (2 * e ^ (3 / 4 - 8 * ε)))
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL1 : 1 < L)
    (hLM : L ^ 2 ≤ M) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (hκ : 7 * decay₀ + 7 ≤ κd)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (hΛp : ∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {J : Type*} [Fintype J] [LinearOrder J]
    (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (J → ℂ))
    {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1)
    (hdom : ∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :
    activityNorm w' κd (size Kc) dom'
      (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
            c' V V' bT μT hT ν' m₂ E₂ y₂ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ) -
        reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
            c' V V' bT μT hT ν' m₁ E₁ y₁ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3)) := by
  have hwW0 : 0 < wW := zero_lt_one.trans_le hwW
  have hd0 : (0 : ℝ) ≤ decay₀ := decay₀_nonneg
  have hκd : 0 ≤ κd := by linarith only [hκ, hd0]
  have hκ' : decay₀ ≤ κd - decay₀ - 1 := by linarith only [hκ, hd0]
  have hsc0 : 0 < sc := lt_of_le_of_lt (Nat.zero_le _) hsc
  have hLK : L * K' = L * Kc := by
    have h := hMK
    rw [Nat.mul_left_comm L M K'] at h
    exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) h).symm
  have hwl0 : 0 ≤ wl := fun j ↦ ((Fact.out : ∀ j, 0 < wl j) j).le
  have hL2 : 2 ≤ L := hL1
  have hL3 : 3 ≤ L :=
    lt_of_le_of_ne hL2 fun h : 2 = L ↦ Nat.not_even_iff_odd.2 (h ▸ hL : Odd 2) even_two
  have hR : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ (L : ℝ) * M :=
    halo_div_le_mul (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ₁))
      (by exact_mod_cast hL3) (by exact_mod_cast hLM) hscM
  have hr : 1 ≤ r := by
    have := Real.exp_pos ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst))
    linarith only [this, hR', hR'r]
  have hν : ∀ t : (Fin 3 → ZMod (L * (M * K'))) × s,
      ‖((((1 : (Fin 3 → ZMod (L * (M * K'))) × s → ℂˣ) t)⁻¹ :
      ℂˣ) : ℂ)‖ ≤ wW ^ 2 := fun t ↦ by
    simp only [Pi.one_apply, inv_one, Units.val_one, norm_one]
    exact one_le_pow₀ hwW
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κd - 2 * decay₀ - 2) * size (L * Kc) Y) := fun Y ↦
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg he.le _)) (Real.exp_pos _).le
  have hCT0 : 0 ≤ CT := hCTdef ▸ (reconstructionRowConstant_pos L hb₀).le
  have hlw : 0 ≤ legWeight (N := L ^ k * (L * (M * K'))) (sc := sc) (s := s)
      (B₁ := Fin 3 → ZMod (L * (M * K'))) (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε)) :=
    legWeight_nonneg (mul_nonneg hCT0 (Real.rpow_nonneg he.le _)) (Real.rpow_nonneg he.le _)
      (Real.rpow_nonneg he.le _)
  refine activityNorm_sub_reblockFamily_fluctuationActivity_le wl wW (fun _ ↦ 1)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) scale (by linarith) hν blk lblk
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod (L * Kc))))
    (V₁ := fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
        m₁ E₁ y₁ 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
    (V₂ := fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
        m₂ E₂ y₂ 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective
    (fun ζ _ t ↦ liftContinuous_mem_fieldLocal _ wl wW blk lblk t.1
      (fun _ ↦ chamberFiniteActivity_mem_localSubalgebra γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a
        b' α ℓ₁ hsK hsc0
        blk hblk c' V V' bT μT hT ν' m₁ E₁ y₁ 𝒳 _ (scale ζ) t.1)
      (dependsOn_chamberFiniteActivity_box γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
        c' V V' bT μT hT ν' m₁
        E₁ y₁ 𝒳 hL rfl hMK (NeZero.pos M) bE p₀ lblk hlblk (scale ζ) t.1))
    (fun ζ _ t ↦ liftContinuous_mem_fieldLocal _ wl wW blk lblk t.1
      (fun _ ↦ chamberFiniteActivity_mem_localSubalgebra γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a
        b' α ℓ₁ hsK hsc0
        blk hblk c' V V' bT μT hT ν' m₂ E₂ y₂ 𝒳 _ (scale ζ) t.1)
      (dependsOn_chamberFiniteActivity_box γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
        c' V V' bT μT hT ν' m₂
        E₂ y₂ 𝒳 hL rfl hMK (NeZero.pos M) bE p₀ lblk hlblk (scale ζ) t.1))
    hκ he hcS hδ0 hδ ?_ hΛp h𝒳' f hw' hf hLκ hcSL
  intro ζ hζ z hz t
  have hlift : ∀ (m' : ℂ) {E : Finset (Fin 3 → ZMod (L * Kc)) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
      {y : Finset (Fin 3 → ZMod (L * Kc)) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}, IsAnalyticOn U E →
      (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      ∀ x : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
            Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (WeightedEven.liftContinuous
          (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
            Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (fun x : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
            Set.Icc (-p₀) p₀) ↦ chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
              ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k
                bE fun c ↦ (x c : ℝ)) (scale ζ) t.1) x) =
        chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (x c : ℝ))
          (scale ζ) t.1 := fun m' E y hE hEe hye x ↦
    val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation
      (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π)
      (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (hbd := hbd) (hp := hp) (hβt := hβt)
      (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy)
      (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1)
      (hNK := hsK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3) (hsc := hsc) (hr := hr)
      (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr)
      (hτb := hτb) (τf := τf) (τc := τc) (hfr := hfr) (hey := hey) (hei := hei) (h1 := h1)
      (hvG := hvG) (hrq := hrq) (hd := hd)
      (htri := htri) (hπ := hπ) (he := he) (he1 := he1) (hε := hε) (hε' := hε')
      (hsmall := hsmall) (hq := hq) (hscM := hscM) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ)
      (hθ₁ℓ := hθ₁ℓ) (hcharge := hcharge) (hA := (hdom ζ hζ).1) (hCc := (hdom ζ hζ).2)
      (hθ := hθ) (hR := hR) (bE := bE) (hZbox := hZbox) (V := V) (V' := V') (hdomU := hdomU)
      (hE := hE) (hEe := hEe) (hye := hye) (bT := bT) (μT := μT) (hT := hT) (ν' := ν')
      (m' := m') (𝒳 := 𝒳) (Y := t.1) (bN := _) (wv := _) (z := x)
  have key := liftContinuous_chamberFiniteActivity_lineMap γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q
    a b' α ℓ₁ c' V V' bT μT hT ν' 𝒳
    (fun x : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) ↦ weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE
        fun c ↦ (x c : ℝ)) (scale ζ) t.1 _ _ (hlift m₁ hE₁ hEe₁ hye₁) (hlift m₂ hE₂ hEe₂ hye₂) z
  refine (le_of_eq (congrArg norm key.symm)).trans (norm_liftContinuous_le (hH t.1) fun x ↦ ?_)
  exact weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le
    (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π)
    (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (hα0 := hα0) (hα1 := hα1) (hC := hC)
    (hbd := hbd) (hcov := hcov) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ)
    (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi)
    (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hsK) (hdvd := hdvd)
    (hodd := hodd) (hN3 := hN3) (hsc := hsc) (hκd := hκd) (hκ₀ := hκ₀) (hrκ := hrκ)
    (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr)
    (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb)
    (hτb := hτb) (hey := hey) (hei := hei) (h1 := h1) (hvG := hvG) (hrq := hrq) (hd := hd)
    (htri := htri) (hπ := hπ) (hcγ := hcγ) (hcubeβ := hcubeβ) (he := he) (he1 := he1)
    (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq) (hscM := hscM) (hΛL := hΛL)
    (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard := hcard) (hs4 := hs4) (hG₁ := hG₁)
    (hsJ := hsJ)
    (hcharge := hcharge) (hA := (hdom ζ hζ).1) (hCc := (hdom ζ hζ).2) (bE := bE)
    (hZbox := hZbox) (hV := hV) (hV' := hV') (hdomU := hdomU) (hE := hE₁.lineMap hE₂ z)
    (hnorm := (activityNorm_lineMap_le_of_le hlw (by positivity) hδ0 hnorm₁ hnorm₂₁
      hz.le).trans_eq (congrArg ENNReal.ofReal (by ring)))
    (hy := fun X ↦ by
      rw [AffineMap.pi_lineMap_apply]
      exact (weightedCoeffNorm_lineMap_le_of_le hlw (by positivity) (hy₁ X) (hy₂₁ X)
        hz.le).trans_eq (by ring))
    (hy1 := fun X hX ↦ by
      by_cases h₁ : y₁ X = 0
      · by_cases h₂ : y₂ X = 0
        · exact (hX (by rw [AffineMap.pi_lineMap_apply, h₁, h₂, AffineMap.lineMap_same_apply])).elim
        · exact hy1₂ X h₂
      · exact hy1₁ X h₁)
    (hEe := fun X ζ' ↦ by
      rw [AffineMap.pi_lineMap_apply, AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hEe₁ X ζ') _)
        (Subalgebra.smul_mem _ (hEe₂ X ζ') _))
    (hye := fun X ↦ by
      rw [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module]
      exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (hye₁ X) _)
        (Subalgebra.smul_mem _ (hye₂ X) _))
    (hLK := hLK) (𝒳 := 𝒳) (h𝒳 := h𝒳)
    (hR'r := hR'r) (hR' := hR') (hκ := hκ') (hwW := hwW0) (hwW7 := hwW7) (hwl0 := hwl0)
    (hwl := hwl) (hCW := hCW)
    (hν' := hν') (hvol := hvol)
    (hm' := (norm_lineMap_le_of_le (by positivity) hm₁ hm₂₁ hz.le).trans_eq (by ring))
    (hw := hw) (hγ := hγ)
    (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1 := hL1) (hR := hR) (hb₀ := hb₀)
    (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT) (hCTdef := hCTdef) (Y := t.1)
    (hY := h𝒴 t.1 t.2) (z := x)

/-- **Reading a family at a translated first connection does not increase its activity norm**
(home: `ChamberFluctuationLogarithmHolomorphy`, after `Extraction.activityNorm_comp_le_of_mapsTo`):
if `(𝒜, 𝒞) ↦ (𝒜 - c, 𝒞)` maps `dom` into itself, `‖E(· - c, ·)‖_dom ≤ ‖E‖_dom`. -/
theorem Extraction.activityNorm_comp_sub_fst_le {C G D₁ D₂ : Type*} [Fintype G] [LinearOrder G]
    [Sub D₁] {wt : G → ℝ} {κ₁ : ℝ} {d : Finset C → ℝ} {dom : Set (D₁ × D₂)} (c : D₁)
    (hc : ∀ ζ ∈ dom, (ζ.1 - c, ζ.2) ∈ dom) (E : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm wt κ₁ d dom (fun X ζ ↦ E X (ζ.1 - c, ζ.2)) ≤ activityNorm wt κ₁ d dom E :=
  Extraction.activityNorm_comp_le_of_mapsTo (f := fun ζ : D₁ × D₂ ↦ (ζ.1 - c, ζ.2))
    (fun ζ hζ ↦ hc ζ hζ) E

/-- `Extraction.activityNorm_comp_sub_fst_le` for a difference of two families read at the
translated first connection. -/
theorem Extraction.activityNorm_comp_sub_fst_sub_le {C G D₁ D₂ : Type*} [Fintype G]
    [LinearOrder G] [Sub D₁] {wt : G → ℝ} {κ₁ : ℝ} {d : Finset C → ℝ} {dom : Set (D₁ × D₂)}
    (c : D₁) (hc : ∀ ζ ∈ dom, (ζ.1 - c, ζ.2) ∈ dom)
    (E₁ E₂ : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm wt κ₁ d dom ((fun X ζ ↦ E₁ X (ζ.1 - c, ζ.2)) - fun X ζ ↦ E₂ X (ζ.1 - c, ζ.2)) ≤
      activityNorm wt κ₁ d dom (E₁ - E₂) :=
  Extraction.activityNorm_comp_sub_fst_le c hc (E₁ - E₂)

/-- **Reduction of [NL1, eq:rgnl-coupling-Lipschitz] at the chamber objects to the scalar mass
extraction** (prop:rgnl-scaled-correction, QED3.tex:12533–12538 at 31a47c5): the printed bound
for two incoming data `(mᵢ, 𝓔ᵢ)` in `Ball_k^x(1)`
(eq:rg-windows: `|mᵢ| ≤ w_k^m = e^{3/4-8ε}`, `‖𝓔ᵢ‖_k^x ≤ w_k^E = e^{1/4-7ε}`):
`‖E_k^*(m₁, 𝓔₁) - E_k^*(m₂, 𝓔₂)‖_{k+1}^x ≤ e^{1/4-6ε} (|m₁ - m₂| / w_k^m + ‖𝓔₁ - 𝓔₂‖_k^x / w_k^E)`.
`E_k^*(m, 𝓔)` is the reblocked `E_k^#` at NLM1's incoming data (QED3.tex:11532–11533)
`m' = m + m(𝓔)`, `𝓔^r = R𝓔` (`remainderFamily` at the zero connection) and the mass form
`y = -m' ⟨ψ̄, ψ⟩_□` (`localInteraction … m' 0`), where `m(𝓔) = m₀ᵢ` is RN1's scalar mass
extraction, `M(𝓔) = m(𝓔) 1` (`hm₀ᵢ`; prop:rg-scalar-counterterms) on the small polymers `𝒮`
with lift signs `σ`. The data of the norm clause are those of
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains` with `0 ≤ θ`.
Proof (the paper's, with `D = max(|m₁ - m₂| / w_k^m, ‖𝓔₁ - 𝓔₂‖ / w_k^E) ≤ 2`):
`|m(𝓔)| ≤ K_pol M^{-3} e^{1/2} ‖𝓔‖ ≤ w_k^m ‖𝓔‖ / w_k^E` (`norm_le_of_massCounterterm_eq_smul_one`,
`K_pol e^ε ≤ M³` from `c_S L³ e^ε ≤ 1`), `‖R𝓔‖ ≤ 2 ‖𝓔‖` and the linearity of `m(·)`, `R` and `y`
put `(m'₂, 𝓔₂^r, y₂)` in the quarter ball and the differences within `D` times its radii, so
`activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains` gives
`e^{1/4-6ε} (2D/3) ≤ e^{1/4-6ε} D`. The families are at the frame of
`activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains` (`τ = τ_f + τ_c ∘ β₁`,
`ρ_c` in `hG₁`, `hsJ`, `hCW`). Owed: `hm₀ᵢ`, RN1's prop:rg-scalar-counterterms at the
generators of the first localization, with `𝓔 ∈ K_k^{x,ℂ}` there (AUDIT-2 M3); `k = 0`,
`𝒞 = 0` and real data (C9 lane plan (b3), (b4), (b1)). Both remainders are read at the translated
first connection `(𝒜 - c, 𝒞)` as in
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_ball` (the bound is in the
untranslated `‖𝓔₁ - 𝓔₂‖`). -/
theorem activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_ball
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m₁ m₂ : ℂ)
    (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * Kc)) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * Kc))
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    {dom' : Set D'}
    (hsK : sc * (L * Kc) = L ^ k * (L * (M * K')))
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hL : Odd L) (hMK : M * (L * Kc) = L * (M * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ)
    {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
      SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K'))) (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r) (hℓ₁ : ℓ₁ = L ^ k)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
      K')))} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
      ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ}
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) {e ε CT θ : ℝ} (he : 0 < e) (he1 : e ≤
      1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hZbox : ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * Kc)) ⊕ (Fin 3 → ZMod K') → ℂ,
        (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
          (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (weakenedBasisFluctuation (L ^ k) L M (L *
            Kc) M K' k bE z σ'))
    (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hθ : 0 ≤ θ)
    (hE₁ : IsAnalyticOn U 𝓔₁) (hE₂ : IsAnalyticOn U 𝓔₂)
    (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (hc : ∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M (L * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (h𝓔₁ : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        (L * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)))
    (h𝓔₂ : activityNorm
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        (L * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)))
    (hEe₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hEe₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒮 : ∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    (σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (hσ : ∀ X v, ‖σ X v‖ = 1) {m₀₁ m₀₂ : ℂ}
    (hm₀₁ : ∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦ 𝓔₁ X 0) c = m₀₁ • 1)
    (hm₀₂ : ∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦ 𝓔₂ X 0) c = m₀₂ • 1)
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hwW7 : wW ≤ 7)
    (hwl : wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4))
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    (hν' : 0 ≤ ν') (hvol : ν' * (48 * sc ^ 3) = M ^ 3)
    (hm₁ : ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε)) (hm₂ : ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε))
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL1 : 1 < L)
    (hLM : L ^ 2 ≤ M) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (hκ : 7 * decay₀ + 7 ≤ κd)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (hΛp : ∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {J : Type*} [Fintype J] [LinearOrder J]
    (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (J → ℂ))
    {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1)
    (hdom : ∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :
    activityNorm w' κd (size Kc) dom'
      (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c'
            V V' bT μT hT ν' (m₁ + m₀₁)
            (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₁ X (ζ.1 - c, ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ) -
        reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c'
            V V' bT μT hT ν' (m₂ + m₀₂)
            (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₂ X (ζ.1 - c, ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) +
        (activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
          (e ^ (-1 / 4 + ε))) κd (Polymer.size (L * Kc))
          (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (𝓔₁ - 𝓔₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  have hd0 : (0 : ℝ) ≤ decay₀ := decay₀_nonneg
  have hκd : 0 ≤ κd := by linarith only [hκ, hd0]
  have hκ0 : decay₀ ≤ κd := by linarith only [hκ, hd0]
  have hCT0 : 0 ≤ CT := hCTdef ▸ (reconstructionRowConstant_pos L hb₀).le
  have he' : ∀ x : ℝ, 0 < e ^ x := fun x ↦ Real.rpow_pos_of_pos he x
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hK := count₀_mul_rpow_le_pow_of_small he hκd hL1' hM1 hcSL
  have hlw : 0 ≤ legWeight (N := L ^ k * (L * (M * K'))) (sc := sc) (s := s)
      (B₁ := Fin 3 → ZMod (L * (M * K'))) (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε)) :=
    legWeight_nonneg (mul_nonneg hCT0 (he' _).le) (he' _).le (he' _).le
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain _ _ (connectionThreshold_pos he 1) (connectionThreshold_pos he 2)
      (connectionThreshold_pos he 3) (he' _) (he' _)
  have hνpos : 0 < ν' := lt_of_le_of_ne hν' fun h ↦ by
    rw [← h, zero_mul] at hvol
    exact (pow_pos hM0 3).ne hvol
  have hne : ∀ X ∈ 𝒮, (sitesOver (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) X).Nonempty := fun X hX ↦
    Finset.card_pos.1 (Nat.pos_of_ne_zero fun hc ↦ by
      have hv := le_polymerVolume_cubeIndex hsK hν' hvol
        (let ⟨x⟩ := (h𝒮 X hX).nonempty; ⟨x.1, x.2⟩)
      rw [polymerVolume, hc, Nat.cast_zero, mul_zero] at hv
      exact absurd hv (not_le.2 (pow_pos hM0 3)))
  -- the difference of the incoming activities
  have hΔ : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε))) κd (Polymer.size (L * Kc))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (𝓔₁ - 𝓔₂) ≤ ENNReal.ofReal (2 * e ^ (1 / 4 - 7 * ε)) := by
    refine (activityNorm_le_iff (mul_nonneg zero_le_two (he' _).le)).2 fun X ζ hζ ↦ ?_
    have h₁ := (activityNorm_le_iff (he' _).le).1 h𝓔₁ X ζ hζ
    have h₂ := (activityNorm_le_iff (he' _).le).1 h𝓔₂ X ζ hζ
    rw [Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg]
    refine (weightedCoeffNorm_add_le hlw _ _).trans ?_
    rw [weightedCoeffNorm_neg]
    calc _ ≤ e ^ (1 / 4 - 7 * ε) * Real.exp (-κd * Polymer.size (L * Kc) X) +
          e ^ (1 / 4 - 7 * ε) * Real.exp (-κd * Polymer.size (L * Kc) X) := add_le_add h₁ h₂
      _ = _ := by ring
  have hΔt := ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two (he' _).le) hΔ
  have hΔo := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΔ)).ge
  -- the scalar mass extractions
  have hm01 := (norm_le_of_massCounterterm_eq_smul_one hsK he hCT0 hν' hvol hM0 hκ0 (he' _).le
    h𝒮 σ hσ h0 h𝓔₁ 0 (hm₀₁ 0)).trans (mul_div_le_mul_div_of_mul_rpow_le he hM0 (he' _).le hK)
  have hm02 := (norm_le_of_massCounterterm_eq_smul_one hsK he hCT0 hν' hvol hM0 hκ0 (he' _).le
    h𝒮 σ hσ h0 h𝓔₂ 0 (hm₀₂ 0)).trans (mul_div_le_mul_div_of_mul_rpow_le he hM0 (he' _).le hK)
  rw [div_self (he' _).ne', mul_one] at hm01 hm02
  have hmd := massCounterterm_sub (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
    cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
    (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
    (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦ 𝓔₁ X 0) (fun X ↦ 𝓔₂ X 0) 0
  rw [hm₀₁, hm₀₂, ← sub_smul] at hmd
  have hm0d := (norm_le_of_massCounterterm_eq_smul_one hsK he hCT0 hν' hvol hM0 hκ0
    ENNReal.toReal_nonneg h𝒮 σ hσ h0 hΔo 0 hmd).trans
    (mul_div_le_mul_div_of_mul_rpow_le he hM0 ENNReal.toReal_nonneg hK)
  -- the remainders
  have hR₂ := activityNorm_remainderFamily_le (ordinaryGen_injective 0) (ordinaryGen_injective 1)
    ordinaryGen_one_ne_zero hlw (h := e ^ (-1 / 4 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ rfl) hνpos σ hσ
    hne (κ := κd) (Polymer.size (L * Kc)) h0 𝓔₂
  have hR₁₂ := activityNorm_remainderFamily_le (ordinaryGen_injective 0)
    (ordinaryGen_injective 1) ordinaryGen_one_ne_zero hlw (h := e ^ (-1 / 4 : ℝ)) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hνpos σ hσ hne (κ := κd) (Polymer.size (L * Kc)) h0 (𝓔₁ - 𝓔₂)
  rw [remainderFamily_sub] at hR₁₂
  have hR₁₂' := hR₁₂.trans (mul_le_mul_right hΔo 2)
  generalize hA : (activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε))) κd (Polymer.size (L * Kc))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (𝓔₁ - 𝓔₂)).toReal = Δ at hΔt hm0d hR₁₂' ⊢
  have hΔ0 : 0 ≤ Δ := hA ▸ ENNReal.toReal_nonneg
  have hwm := he' (3 / 4 - 8 * ε)
  have hwE := he' (1 / 4 - 7 * ε)
  have hm₁₂n : ‖m₁ - m₂‖ ≤ 2 * e ^ (3 / 4 - 8 * ε) :=
    (norm_sub_le _ _).trans (by linarith only [hm₁, hm₂])
  -- the paper's `D = max (|m₁ - m₂| / w^m, ‖𝓔₁ - 𝓔₂‖ / w^E) ≤ 2`
  refine (show ∃ D : ℝ, ‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) ≤ D ∧ Δ / e ^ (1 / 4 - 7 * ε) ≤ D ∧
      0 ≤ D ∧ D ≤ 2 ∧ D ≤ ‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) + Δ / e ^ (1 / 4 - 7 * ε) from
    ⟨_, le_max_left _ _, le_max_right _ _,
      le_max_of_le_left (div_nonneg (norm_nonneg _) hwm.le),
      max_le ((div_le_iff₀ hwm).2 (by linarith only [hm₁₂n]))
        ((div_le_iff₀ hwE).2 (by linarith only [hΔt])),
      max_le_add_of_nonneg (div_nonneg (norm_nonneg _) hwm.le) (div_nonneg hΔ0 hwE.le)⟩).elim
    fun D ⟨hDm, hDE, hD0, hD2, hDs⟩ ↦ ?_
  have hDm' : ‖m₁ - m₂‖ ≤ D * e ^ (3 / 4 - 8 * ε) := (div_le_iff₀ hwm).1 hDm
  have hDE' : Δ ≤ D * e ^ (1 / 4 - 7 * ε) := (div_le_iff₀ hwE).1 hDE
  have hm0d' : ‖m₀₁ - m₀₂‖ ≤ D * e ^ (3 / 4 - 8 * ε) :=
    hm0d.trans ((mul_le_mul_of_nonneg_left hDE hwm.le).trans_eq (mul_comm _ _))
  have hm₂' : ‖m₂ + m₀₂‖ ≤ 2 * e ^ (3 / 4 - 8 * ε) :=
    (norm_add_le _ _).trans (by linarith only [hm₂, hm02])
  have hm₁₂' : ‖m₁ + m₀₁ - (m₂ + m₀₂)‖ ≤ D * (2 * e ^ (3 / 4 - 8 * ε)) := by
    rw [show m₁ + m₀₁ - (m₂ + m₀₂) = (m₁ - m₂) + (m₀₁ - m₀₂) by ring]
    exact (norm_add_le _ _).trans (by linarith only [hDm', hm0d'])
  have h2 : ∀ x : ℝ, (2 : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun x ↦ by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hn₁ := hR₂.trans ((mul_le_mul_right h𝓔₂ 2).trans ((h2 _).trans_le
    (ENNReal.ofReal_le_ofReal (show 2 * e ^ (1 / 4 - 7 * ε) ≤ 3 * e ^ (1 / 4 - 7 * ε) by
      linarith only [hwE]))))
  have hDw : 0 ≤ D * e ^ (1 / 4 - 7 * ε) := mul_nonneg hD0 hwE.le
  have hn₂₁ := hR₁₂'.trans ((h2 Δ).trans_le (ENNReal.ofReal_le_ofReal
    (show 2 * Δ ≤ D * (3 * e ^ (1 / 4 - 7 * ε)) by linarith only [hDE', hDw])))
  have hD3 : D < 3 := hD2.trans_lt (by norm_num)
  have hY₁₂ : ∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0 X -
      localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0 X) ≤
      D * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) := fun X ↦ by
    rw [localInteraction_zero_sub]
    exact weightedCoeffNorm_localInteraction_zero_le hsK he hCT0 hν' hvol hs4 hD0 hm₁₂' X
  refine (activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains
      γ w ρ p β β₁ m Γ τ π q a b' α ℓ₁ c' V V' bT μT hT ν' (m₂ + m₀₂) (m₁ + m₀₁) (fun X ζ ↦
      remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^
      k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₂ X (ζ.1 - c, ζ.2))
      (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc
      (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₁ X
      (ζ.1 - c, ζ.2)) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M *
      K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₂ +
      m₀₂) 0) (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L *
      Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳
      bE p₀ wW wl hwW blk lblk h𝒴 scale hsK hblk hL hMK hlblk hα0 hα1 hC hbd hcov hp hβt hβ₁t hL₁ hΓ
      hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hsc hκ₀ hrκ hℓ₁ hQPQ hΛ hctr hτd hτr
      hτb τf τc Λc hfr hτcr hτcb hey hei h1 hvG hrq hd htri hπ hcγ hcubeβ he he1 hε hε' hsmall hq
      hscM hΛL h160 hθ₀ℓ hθ₁ℓ
      hcard hs4 hG₁ hsJ hcharge hZbox hV hV' (U := {p | (p.1 - c, p.2) ∈ U})
      (fun ζ hζ ↦ hdomU (hc ζ hζ)) hD0 hD3 hθ ((isAnalyticOn_remainderFamily hE₂).comp_sub_fst c)
      ((isAnalyticOn_remainderFamily hE₁).comp_sub_fst c)
      ((Extraction.activityNorm_comp_sub_fst_le c hc _).trans hn₁)
      ((Extraction.activityNorm_comp_sub_fst_sub_le c hc _ _).trans hn₂₁)
      (fun X ↦
      (weightedCoeffNorm_localInteraction_zero_le hsK he hCT0 hν' hvol hs4 zero_le_one
      (hm₂'.trans_eq (one_mul _).symm) X).trans_eq (one_mul _)) hY₁₂
      (fun X hX ↦ exists_eq_singleton_of_localInteraction_zero_ne_zero _ _ _ _
      _ X hX) (fun X hX ↦ exists_eq_singleton_of_localInteraction_zero_ne_zero _ _ _ _ _ X hX)
      (fun X ζ ↦ remainderFamily_mem_even _ _ _ 𝒮 ν' σ 0 hEe₂ X (ζ.1 - c, ζ.2))
      (fun X ζ ↦ remainderFamily_mem_even _ _ _ 𝒮 ν' σ 0 hEe₁ X (ζ.1 - c, ζ.2))
      (fun X ↦ localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) (m₂ + m₀₂) X) (fun X ↦
      localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) (m₁ + m₀₁) X) h𝒳 hR'r hR' hwW7 hwl
      hCW hν' hvol hm₂' hm₁₂' hw hγ hγγ hw3 hρ1 hL1 hLM hb₀ hbT hμ0 hμ1 hhT hCTdef hκ hcS hΛp h𝒳' f
      hw' hf hLκ hcSL hdom
    ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by linarith only [hD0, hDs]) (he' _).le))

/-- **Reduction of the norm clause of [NL1, prop:rgnl-scaled-correction] at the chamber objects to
the scalar mass extraction** (QED3.tex:12526–12530 at 31a47c5): for incoming data `(mₖ, 𝓔)` in
`Ball_k^x(4)` (eq:rg-windows: `|mₖ| ≤ 4 e^{3/4-8ε}`, `‖𝓔‖_k^x ≤ 4 e^{1/4-7ε}`), the reblocked
`E_k^#` at NLM1's data `m' = mₖ + m(𝓔)`, `𝓔^r = R𝓔`, `y = -m' ⟨ψ̄, ψ⟩_□` (QED3.tex:11532–11533)
has `‖E_k^*(mₖ, 𝓔)‖_{k+1}^x ≤ e^{1/4-6ε}`. Here `m(𝓔) = m₀` with `M(𝓔) = m₀ 1` (`hm₀`; RN1
prop:rg-scalar-counterterms) on the small polymers `𝒮` with lift signs `σ`, and the data of the
norm clause are those of `activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains`:
`|m(𝓔)| ≤ K_pol M^{-3} e^{1/2} ‖𝓔‖ ≤ 4 e^{3/4-8ε}` (`norm_le_of_massCounterterm_eq_smul_one`),
`‖R𝓔‖ ≤ 2 ‖𝓔‖ ≤ 12 e^{1/4-7ε}` and `‖y‖ ≤ |m'| 4 M³ e^{-1/2} ≤ 32 M³ e^{1/4-8ε}`. The remainder is
read at the translated first connection, `𝓔^r(X; 𝒜 - c, 𝒞)`, for every `c` with
`(𝒜, 𝒞) ↦ (𝒜 - c, 𝒞)` mapping `R̃_k × 𝔛_k` into itself (`c = 0`: the periodic fermions; `c = A_χ`
the seam connection of the boundary character, the source's antiperiodic `E_k^#`, as in
`chamberScaledCorrection`): the norm and the analyticity are carried along the translation
(`Extraction.activityNorm_comp_le_of_mapsTo`, `IsAnalyticOn.comp_sub_fst`). The families are
at the fine and coarse phases of a frame `τ = τ_f + τ_c ∘ β₁` (`ρ_c` in `hG₁`, `hsJ`, `hCW`, as in
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains`). Owed: `hm₀` at
the generators of the first localization (with `𝓔 ∈ K_k^{x,ℂ}` there, AUDIT-2 M3). -/
theorem activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_ball
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (mₖ : ℂ)
    (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * Kc))
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    {dom' : Set D'}
    (hsK : sc * (L * Kc) = L ^ k * (L * (M * K')))
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hL : Odd L) (hMK : M * (L * Kc) = L * (M * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ)
    {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
      SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K'))) (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r) (hℓ₁ : ℓ₁ = L ^ k)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
      K')))} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
      ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ}
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) {e ε CT θ : ℝ} (he : 0 < e) (he1 : e ≤
      1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hZbox : ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * Kc)) ⊕ (Fin 3 → ZMod K') → ℂ,
        (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
          (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (weakenedBasisFluctuation (L ^ k) L M (L *
            Kc) M K' k bE z σ'))
    (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hE : IsAnalyticOn U 𝓔)
    (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (hc : ∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M (L * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (h𝓔 : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        (L * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)))
    (hEe : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒮 : ∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    (σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (hσ : ∀ X v, ‖σ X v‖ = 1) {m₀ : ℂ}
    (hm₀ : ∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
        (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦ 𝓔 X 0) c = m₀ • 1)
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hwW7 : wW ≤ 7)
    (hwl : wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4))
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    (hν' : 0 ≤ ν') (hvol : ν' * (48 * sc ^ 3) = M ^ 3)
    (hm : ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε))
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL1 : 1 < L)
    (hLM : L ^ 2 ≤ M) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (hκ : 7 * decay₀ + 7 ≤ κd)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (hΛp : ∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {J : Type*} [Fintype J] [LinearOrder J]
    (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (J → ℂ))
    {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1)
    (hdom : ∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :
    activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
      scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
        c' V V' bT μT hT ν' (mₖ + m₀)
        (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔 X (ζ.1 - c, ζ.2))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
        𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hd0 : (0 : ℝ) ≤ decay₀ := decay₀_nonneg
  have hκd : 0 ≤ κd := by linarith only [hκ, hd0]
  have hκ0 : decay₀ ≤ κd := by linarith only [hκ, hd0]
  have hCT0 : 0 ≤ CT := hCTdef ▸ (reconstructionRowConstant_pos L hb₀).le
  have he' : ∀ x : ℝ, 0 < e ^ x := fun x ↦ Real.rpow_pos_of_pos he x
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hK := count₀_mul_rpow_le_pow_of_small he hκd hL1' hM1 hcSL
  have hlw : 0 ≤ legWeight (N := L ^ k * (L * (M * K'))) (sc := sc) (s := s)
      (B₁ := Fin 3 → ZMod (L * (M * K'))) (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ))
      (e ^ (-1 / 4 + ε)) :=
    legWeight_nonneg (mul_nonneg hCT0 (he' _).le) (he' _).le (he' _).le
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain _ _ (connectionThreshold_pos he 1) (connectionThreshold_pos he 2)
      (connectionThreshold_pos he 3) (he' _) (he' _)
  have hνpos : 0 < ν' := lt_of_le_of_ne hν' fun h ↦ by
    rw [← h, zero_mul] at hvol
    exact (pow_pos hM0 3).ne hvol
  have hne : ∀ X ∈ 𝒮, (sitesOver (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex sc (L * Kc) x.1) X).Nonempty := fun X hX ↦
    Finset.card_pos.1 (Nat.pos_of_ne_zero fun hc ↦ by
      have hv := le_polymerVolume_cubeIndex hsK hν' hvol
        (let ⟨x⟩ := (h𝒮 X hX).nonempty; ⟨x.1, x.2⟩)
      rw [polymerVolume, hc, Nat.cast_zero, mul_zero] at hv
      exact absurd hv (not_le.2 (pow_pos hM0 3)))
  have hwm := he' (3 / 4 - 8 * ε)
  have hwE := he' (1 / 4 - 7 * ε)
  have hmx := (norm_le_of_massCounterterm_eq_smul_one hsK he hCT0 hν' hvol hM0 hκ0
    (mul_nonneg zero_le_four hwE.le) h𝒮 σ hσ h0 h𝓔 0 (hm₀ 0)).trans
    (mul_div_le_mul_div_of_mul_rpow_le he hM0 (mul_nonneg zero_le_four hwE.le) hK)
  rw [mul_div_assoc, div_self hwE.ne', mul_one] at hmx
  have hm' : ‖mₖ + m₀‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) :=
    (norm_add_le _ _).trans (by linarith only [hm, hmx])
  have hR := activityNorm_remainderFamily_le (ordinaryGen_injective 0) (ordinaryGen_injective 1)
    ordinaryGen_one_ne_zero hlw (h := e ^ (-1 / 4 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ rfl) hνpos σ hσ
    hne (κ := κd) (Polymer.size (L * Kc)) h0 𝓔
  have h2 : (2 : ENNReal) * ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) =
      ENNReal.ofReal (2 * (4 * e ^ (1 / 4 - 7 * ε))) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hn := hR.trans ((mul_le_mul_right h𝓔 2).trans (h2.trans_le (ENNReal.ofReal_le_ofReal
    (show 2 * (4 * e ^ (1 / 4 - 7 * ε)) ≤ 12 * e ^ (1 / 4 - 7 * ε) by linarith only [hwE]))))
  have hY := fun X ↦ (weightedCoeffNorm_localInteraction_zero_le (B₁ := Fin 3 → ZMod (L * (M * K')))
    hsK he hCT0 hν' hvol hs4
    zero_le_four (show ‖mₖ + m₀‖ ≤ 4 * (2 * e ^ (3 / 4 - 8 * ε)) by linarith only [hm']) X).trans_eq
    (show (4 : ℝ) * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) = 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) by ring)
  exact activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains
      γ w ρ p β β₁ m Γ τ π q a b' α ℓ₁ c' V V' bT μT hT ν' (mₖ + m₀) (fun X ζ ↦ remainderFamily
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k
      * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K')))
      sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔 X (ζ.1 - c, ζ.2))
      (localInteraction (fun x : ChamberSite (L ^ k *
      (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3
      → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M *
      K'))) 1) ν' (mₖ + m₀) 0) 𝒳 bE p₀ wW wl hwW blk lblk h𝒴 scale hsK hblk hL hMK hlblk hα0 hα1 hC
      hbd hcov hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hsc hκ₀
      hrκ hℓ₁ hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hey hei h1 hvG hrq hd htri
      hπ hcγ hcubeβ he he1 hε hε' hsmall
      hq hscM hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4
      hG₁ hsJ hcharge hZbox hV hV' (U := {p | (p.1 - c, p.2) ∈ U}) (fun ζ hζ ↦ hdomU (hc ζ hζ))
      ((isAnalyticOn_remainderFamily hE).comp_sub_fst c)
      ((Extraction.activityNorm_comp_sub_fst_le c hc _).trans hn)
      hY (fun X hX ↦
      exists_eq_singleton_of_localInteraction_zero_ne_zero _ _ _ _ _ X hX) (fun X ζ ↦
      remainderFamily_mem_even _ _ _ 𝒮 ν' σ 0 hEe X (ζ.1 - c, ζ.2)) (fun X ↦
      localInteraction_mem_even (fun _ ↦ Subalgebra.zero_mem _) (mₖ + m₀) X) h𝒳 hR'r hR' hwW7 hwl
      hCW hν' hvol hm' hw hγ hγγ hw3
      hρ1 hL1 hLM hb₀ hbT hμ0 hμ1 hhT
      hCTdef hκ hcS hΛp h𝒳' f hw' hf hLκ hcSL hdom

end ChamberLipschitz

end AbelianGauge

/-! ### The norm and Lipschitz clauses at the constants

The constant chain of prop:ordered-constants (QED3.tex:20899–20923, 21138–21149 at 31a47c5),
proved once for both clauses of prop:rgnl-scaled-correction: the FBM1 and photon constants, the
ordered constants, and the block maps of the torus. -/

namespace AbelianGauge

open ZMod

section ScaledCorrectionConstants

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven

/-- **[NL1, prop:rgnl-scaled-correction] at the FBM1 and photon constants** (reduction of the norm
clause `‖E_k^*(m, 𝓔)‖_{k+1}^x ≤ e^{1/4-6ε}` on `Ball_k^x(4)` and of eq:rgnl-coupling-Lipschitz on
`Ball_k^x(1)`, QED3.tex:12525–12538 at 31a47c5, to the structural data and the scalar mass
extraction): after `L` (odd, `L > 1`) and the chamber data, the fermion constants
`(ϑ, C, C_V, C_C)` of `exists_weakenedFamiliesC_covariance_spec_of_gauge`, the rate with the
printed `ϑ L ≤ 1/6` (QED3.tex:7776–7777 at 31a47c5), and the photon constants
`(C_P, γ_P)` of `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation` are fixed ("no
dependence on `M` at this stage", QED3.tex:20900–20906). For every `M` with `M ≥ L²`, `M > 4L`,
`M ≥ (128 C_C C)²`, `804 α₀ log M ≤ γ_P M` and `M^{α₀} ≥ 1 + e^{κ̂}` (eq:constants-M,
`α₀ = 1/54`, the radius `r = M^{α₀}` and the enlargement `R = L M`), every scale `k`, cubes of
side `s_c = M L^k`, `κ₀ = decay₀`, block diameters `D = D_c ℓ₁`, `C_w, c_γ ≥ 1` with `C_w` above
the fermion, covariance and photon constants (`C_w ≥ 116 C_P M^{402 α₀}`), and a charge
satisfying the printed conditions of eq:rgnl-fixed-smallness and eq:photon-domain-small-charge
together with the FBM1 conditions `2 C_V C (1 + 3L) e^ε ≤ 1`,
`128 M^{27α₀} C (144 e^ϑ + 720 b L e^{3ϑL}) e^ε ≤ 1` (the instances of `T(6L, 0, ε) ≤ 1`,
`T(4 C_V a', 0, ε) ≤ 1` of eq:constants-running-inventory at these constants), both clauses hold
for the small polymers `𝒮` with lift signs `σ` and incoming data with scalar mass extraction
`M(𝓔) = m₀ 1`. The families are at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` of any
frame `τ = τ_f + τ_c ∘ β₁` with `τ_c` real of length `Λ_c`, `2 Λ_c ≤ 3 L ℓ₁` (at the source data
`τ_f = τ_k`, `τ_c = τ(z', z)`, `Λ_c = 3 L^k ⌊L/2⌋`:
`AffineSignedPerm.coarseTransportMap_frame_conditions`,
`two_mul_coarseTransportLength_le`); the smallness conditions are the printed ones
(QED3.tex:11255–11259) and the frame factor `ρ_c = e^{|q| Λ_c θ₁}` is bounded by
`smallCharge_of_uniform` (`|q| (Λ + Λ_c) θ₁ ≤ 1/2`: the rows carry `e^{1/2}` for one phase and the
printed `exp(1)` for two, QED3.tex:7773–7792). The constant conditions
(`smallCharge_of_uniform`, the photon box bound, the radius `e^{κ̂} ≤ r`) are derived once and
consumed by
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_ball` and
`activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_ball`. No smallness condition
depends on `k`. The first clause is the box-coordinate continuity of the local terms at these
constants: for even `E` analytic on `U` and even `y`, at every `ζ ∈ R̃_k^- × 𝔛_k` the continuous
lift of `F(z, Y)` has the value `F(z, Y)`
(`val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation`; the premise `hV` of the
charge symmetry `isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`). The scalar extraction
`hm₀` (RN1 prop:rg-scalar-counterterms at the generators of the first localization) is a premise
here, discharged by `…_le_chamber` (ChamberScaledCorrection). The second clause is the
holomorphy of `E_k^#` on `R̃_k^- × 𝔛_k` at these constants, for every family `E` with the norm
and parity premises of the first localization and every mass term `y` (QED3.tex 31a47c5 l.12528
with l.8612–8613): `isAnalyticOn_chamberFluctuationLogarithm` with its premises `hFb`, `hFv`,
`hFd` discharged by `weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le`, the
first clause and `differentiableOn_repr_chamberFiniteActivity_splitGaugeDomain`. The third and
fourth clauses are the norm clause and eq:rgnl-coupling-Lipschitz for EVERY incoming datum
`(m', E, y)` of the localized fluctuation activity at these constants, under the premises of the
holomorphy clause (the Lipschitz clause in the quarter ball, the differences within `δ < 3` times
its radii): `activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains`,
`activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains`. The last two clauses
are the instances at NLM1's data `(m + m(𝓔), R𝓔, -m'⟨ψ̄, ψ⟩_□)` with the remainder read at a
translated first connection `(𝒜 - c, 𝒞)`, for every `c` keeping `R̃_k × 𝔛_k` (`c = A_χ`, the seam
connection: the source's antiperiodic fermions). Owed: the
structural premises at the concrete QED objects; the remaining clauses of
`E_k^* ∈ K_{k+1}^{x,ℂ}`; real data; `k = 0`; `𝒞 = 0`. -/
theorem exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ * L ≤ 1 / 6 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∀ {M k Kc K' sc : ℕ} [NeZero M] [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B]
          [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ) (V V' : Matrix s s ℂ)
          (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      ∀ (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
          (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Fin 3 → ZMod (L * Kc)) {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
          (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'},
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) →
      M * (L * Kc) = L * (M * K') →
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      0 < b' →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      ∀ {κd : ℝ},
      ℓ₁ = L ^ k →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ} {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ}
          {Dc : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ {Rπ : ℝ},
      (∀ z z', π z = π z' → dY z z' ≤ Rπ) →
      ∀ {cγ : ℝ},
      (∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) →
      ∀ {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)},
      (∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) →
      ∀ {e ε CT : ℝ},
      0 < e →
      e ≤
        1 →
      0 ≤ ε →
      ε ≤ 1 / 200 →
      88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      |q| = e →
      Λ ≤ 3 * (L * ℓ₁) →
      160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 →
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ (M : ℝ) ^ (1 / 54 : ℝ) -
        1 →
      wW ≤ 7 →
      wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      L ^ 2 ≤ M →
      ∀ {b₀ : ℝ},
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      7 * decay₀ + 7 ≤ κd →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (X : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {J : Type*} [Fintype J] [LinearOrder J]
          (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)
            →ₗ[ℂ]
            (J → ℂ)) {w' : J → ℝ},
      0 ≤ w' →
      (∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
          →
      κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1 →
      (∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
        (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      sc = M * ℓ₁ →
      4 * L < M →
      ∀ {Cw γw : ℝ},
      1 ≤ Cw →
      1 ≤ cγ →
      b * Real.exp (1 / 2) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * (640 + 32 * Real.pi) * C ≤ Cw →
      b * b' * Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C) * Real.exp (ϑ * Dc) *
        (Real.exp (κd + decay₀ + 3))⁻¹ ≤ Cw →
      2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 :
        ℝ)) ^ 27 * C)) * Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Cw →
      116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402 ≤ Cw →
      0 < γw →
      γw ≤ γP / 2 →
      (∀ x : Fin 3 → ZMod (L * (M * K')), ∑ j : LatticeLink (Fin 3 → ZMod (L * (M * K'))) (Fin 3),
        Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) →
      (∀ Υ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'), ∑ Υ' : (Fin 3 → ZMod
        (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'), Real.exp (-γw * setTorusSupDist
        (sliceBasisSites L (M * K') Υ) (sliceBasisSites L (M * K') Υ')) ≤ cγ) →
      (128 * CC * C) ^ 2 ≤ M →
      804 * (1 / 54 : ℝ) * Real.log M ≤ γP * M →
      2 * CV * C * (1 + 3 * L) * e ^ ε ≤ 1 →
      128 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C * (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 *
        L))) * e ^ ε ≤ 1 →
      32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1 →
      16 * sizeConst * cγ * Cw * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1 →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 →
      2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      ∀ σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ,
      (∀ X v, ‖σ X v‖ = 1) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * Kc)))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous
            (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
              hT ν'
                m' E y
                𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E
            y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c'
            V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      (∀ (δ : ℝ) (m₁ m₂ : ℂ) (E₁ E₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L
        ^ k * (L * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'))))
        (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L *
        (M * K'))) ×ₗ Fin 2 → ℂ)) (y₁ y₂ : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        0 ≤ δ → δ < 3 → IsAnalyticOn U E₁ → IsAnalyticOn U E₂ →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E₁ ≤ ENNReal.ofReal (3 * e ^ (1 / 4 - 7 * ε)) →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (E₂ - E₁) ≤ ENNReal.ofReal (δ * (3 * e ^ (1 / 4 - 7 *
          ε))) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₁ X) ≤ 8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₂ X - y₁ X) ≤ δ * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε))) →
        (∀ X, y₁ X ≠ 0 → ∃ c, X = {c}) → (∀ X, y₂ X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X ζ, E₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y₁ X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc
          s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) → (∀ X, y₂ X ∈ CliffordAlgebra.even (0 :
          QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))) →
        ‖m₁‖ ≤ 2 * e ^ (3 / 4 - 8 * ε) → ‖m₂ - m₁‖ ≤ δ * (2 * e ^ (3 / 4 - 8 * ε)) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c' V V' bT μT hT ν' m₂ E₂ y₂ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ) - reblockFamily 𝒳' (fun X ↦
          X.image (torusCoarse L Kc)) f scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ
          τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁ y₁ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3))) ∧
      (∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold
          e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1
          + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M)
          θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
        ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M
        * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ},
        IsAnalyticOn U 𝓔 →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X
          ↦ 𝓔 X 0) c = m₀ • 1) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c'
            V V' bT μT
          hT ν' (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex
          sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
          0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔
          X (ζ.1 - c, ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀)
          0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      ∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold e
        ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3
        * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      ∀ (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L
        * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
        ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
        ×ₗ Fin 2 → ℂ)) {m₀₁ m₀₂ : ℂ},
      IsAnalyticOn U 𝓔₁ →
      IsAnalyticOn U 𝓔₂ →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₁ X 0) c = m₀₁ • 1) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₂ X 0) c = m₀₂ • 1) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
        scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
        ℓ₁ c' V
          V' bT μT hT
        ν' (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex sc
        (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₁ X
        (ζ.1 - c, ζ.2))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L
        ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴
        Λp X ζ) -
        reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale (fun X ζ ↦
          chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
          hT ν'
            (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L
          * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₂ X
          (ζ.1 - c, ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂)
          0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) +
        (activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (𝓔₁ - 𝓔₂)).toReal /
        e ^ (1 / 4 - 7 * ε))) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨ϑ, hϑ, hϑ6, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_covariance_spec_of_gauge γ w ρ hγ hγγ hw hρ hw0 L hb hκpos hα0 hα1
      (6 * L : ℝ)⁻¹ (inv_pos.2 (mul_pos (by norm_num) hL0))
  have hϑL : ϑ * L ≤ 1 / 6 :=
    calc ϑ * L ≤ (6 * L : ℝ)⁻¹ * L := mul_le_mul_of_nonneg_right hϑ6 hL0.le
      _ = 1 / 6 := by field_simp
  obtain ⟨CP, γP, hCP, hγP, hγP1, -, -, -, -, hW⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hθ0 hθ1 L hL bE
  refine ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, ?_⟩
  intro M k Kc K' sc _ _ _ B Bc _ _ p β β₁ m Γ τ π q a b' ℓ₁ _ _ _ c' V V' bT μT hT ν' 𝒳 p₀ _
    wW wl _ _ hwW blk lblk 𝒴 h𝒴 D' _ _ scale dom' hsK hblk hMK hlblk hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc'
    hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 κd hℓ₁ hQPQ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr
    hτcr
    hτcb hΛcL θ₀ θ₁ dY Dc
    hd htri Rπ hπ cγ hcγ cube hcubeβ e ε CT he he1 hε hε' hsmall hq hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4
    hcharge hV hV' U hdomU h𝒳 hR' hwW7 hwl hν' hvol hLM b₀ hb₀ hbT hμ0
    hμ1 hhT hCTdef hκ hcS Λp hΛp 𝒳' h𝒳' J _ _ f w' hw' hf hLκ hcSL hdom hscℓ hM4L Cw γw hCw1 hcγ1
    hCwJ hCwG hCwΓ hCwP hγw hγwP hrow hbas hMF hMlog hFV hFH hsJ hG₁ hCW hph hp₀
  have hℓ1 : (1 : ℝ) ≤ ℓ₁ := Nat.one_le_cast.2 NeZero.one_le
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hR1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hL3 : 3 ≤ L := by rcases hL with ⟨j, hj⟩; omega
  have hM9 : 9 ≤ M := le_trans (by norm_num) ((Nat.pow_le_pow_left hL3 2).trans hLM)
  have hscR : (sc : ℝ) = M * ℓ₁ := by rw [hscℓ, Nat.cast_mul]
  have hcs := card_mul_weight_le (Nat.cast_nonneg (Fintype.card s)) (by exact_mod_cast hs4) hw3 hρ1
  -- the coarse frame: `Λ_c ≥ 0`
  have hΛc0 : 0 ≤ Λc := by
    have h := hτcb 0 0 1 (fun _ ↦ by simp)
    simpa using h
  have hU := smallCharge_of_uniform (c := blockPenaltyCoeffs a b' c' 0)
    (S' := (1 + (Fintype.card s : ℝ)) / 2) (X₀ := sizeConst) (W := κd + decay₀ + 3) (CC := CC)
    (Dc := Dc) (Rπ := Rπ) he he1 hε hℓ1 hq hθ₀ℓ hθ₁ℓ hΛ hΛL hΛc0 hΛcL h160 hL1' hb
    hdy hdi hfi
    hb' hCV hC hϑ.le hcs.1 hcs.2.1 hcs.2.2 (one_le_pow₀ hR1) (rpow_one_div_fiftyFour_pow_sq hM0.le)
    hscR (by norm_num [sizeConst]) (hCTdef ▸ (reconstructionRowConstant_pos L hb₀).le) hcγ1 hCw1
    hMF hFV hFH hCwJ hCwG hCwΓ hsJ hG₁ hCW
  have hlog : 2 * 402 * Real.log ((M : ℝ) ^ (1 / 54 : ℝ)) ≤ γP * M := by
    rw [Real.log_rpow hM0]; linarith only [hMlog]
  have hZbox := hW (L ^ k) (M * K') M (L * Kc) M K' k hL.pow hMK hM9
    (le_trans (by omega) (Nat.le_mul_of_pos_right L (NeZero.pos Kc))) rfl hM9
    ((M : ℝ) ^ (1 / 54 : ℝ)) hR1 hlog hlog hCwP hγw hγwP hrow hbas he (Fact.out : 0 < p₀).le hp₀ hph
  intro _ 𝒮 h𝒮 σ hσ
  have hR : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ (L : ℝ) * M :=
    halo_div_le_mul hℓ1 (by exact_mod_cast hL3) (by exact_mod_cast hLM) hscR.le
  refine ⟨fun m' E y hE hEe hye ζ h₁ h₂ Y z ↦ ?_, fun m' E y hE hn hy hy1 hEe hye hm' ↦ ?_,
    fun m' E y hE hn hy hy1 hEe hye hm' ↦ ?_, fun δ m₁ m₂ E₁ E₂ y₁ y₂ hδ0 hδ hE₁ hE₂ hn₁ hn₂₁ hy₁
      hy₂₁ hy1₁ hy1₂ hEe₁ hEe₂ hye₁ hye₂ hm₁ hm₂₁ ↦ ?_, ?_, ?_⟩
  · exact val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation (γ := γ) (w := w)
      (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a)
      (b' := b') (α := α) (ℓ₁ := ℓ₁) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1)
      (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb')
      (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci)
      (hm0 := hm0) (hm1 := hm1) (hNK := hsK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3)
      (hsc := four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ) (hr := hR1) (hℓ₁ := hℓ₁)
      (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb)
      (τf := τf) (τc := τc) (hfr := hfr) (e₀ := b / ℓ₁) (hey := hU.1) (hei := hU.2.1) (h1 :=
      hU.2.2.1) (hvG := hU.2.2.2.1)
      (hrq := hU.2.2.2.2.1) (D := Dc * ℓ₁) (hd := hd) (htri := htri) (hπ := hπ) (he := he)
      (he1 := he1) (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq) (hscM := hscR.le)
      (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcharge := hcharge) (hA := h₁)
      (hCc := h₂) (hθ := hθ0) (hR := hR) (bE := bE) (hZbox := hZbox) (V := V) (V' := V')
      (hdomU := hdomU) (hE := hE) (hEe := hEe) (hye := hye) (bT := bT) (μT := μT) (hT := hT)
      (ν' := ν') (m' := m') (𝒳 := 𝒳) (Y := Y) (bN := _) (wv := _) (z := z)
  · have hθ₁0 : 0 ≤ θ₁ := le_of_mul_le_mul_right (by rw [zero_mul, hθ₁ℓ]; positivity)
      (zero_lt_one.trans_le hℓ1)
    obtain ⟨hr₁, h2⟩ := one_lt_contourRadius₁_and_transport_le he he1 hε hε' hM1 hsmall hL1.le
      h160 hq hθ₀ℓ.le hθ₁0 hθ₁ℓ.le hscR.le hΛL
    have hLK : L * K' = L * Kc := by
      have h := hMK
      rw [Nat.mul_left_comm L M K'] at h
      exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) h).symm
    exact isAnalyticOn_chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
      ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl hwW h𝒴
      ((Extraction.isOpen_splitGaugeDomain hθ0).prod Extraction.isOpen_differenceDomain) hκ he hcS
      (fun ζ hζ Y hY z ↦ weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le
        (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ)
        (π := π) (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (hα0 := hα0) (hα1 := hα1)
        (hC := hC) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1)
        (hcov := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).2) (hp := hp) (hβt := hβt)
        (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc')
        (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci)
        (hm0 := hm0) (hm1 := hm1) (hNK := hsK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3)
        (hsc := four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ)
        (hκd := by linarith only [hκ, decay₀_nonneg]) (hκ₀ := decay₀_nonneg)
        (hrκ := exp_add_decay₀_le_of_parameterRadius hL1' hκ hR') (hℓ₁ := hℓ₁) (hQPQ := hQPQ)
        (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb) (τf := τf) (τc := τc)
        (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb) (e₀ := b / ℓ₁) (hey := hU.1)
        (hei := hU.2.1) (h1 := hU.2.2.1) (hvG := hU.2.2.2.1) (hrq := hU.2.2.2.2.1)
        (D := Dc * ℓ₁) (hd := hd) (htri := htri) (hπ := hπ) (hcγ := hcγ) (hcubeβ := hcubeβ)
        (he := he) (he1 := he1) (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq)
        (hscM := hscR.le) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ)
        (hcard := hcard) (hs4 := hs4) (hG₁ := hU.2.2.2.2.2.1) (hsJ := hU.2.2.2.2.2.2.1)
        (hcharge := hcharge) (hA := hζ.1) (hCc := hζ.2) (bE := bE) (hZbox := hZbox) (hV := hV)
        (hV' := hV') (hdomU := hdomU) (hE := hE) (hnorm := hn) (hy := hy) (hy1 := hy1)
        (hEe := hEe) (hye := hye) (hLK := hLK) (𝒳 := 𝒳) (h𝒳 := h𝒳) (hR'r := le_rfl)
        (hR' := hR') (hκ := by linarith only [hκ, decay₀_nonneg])
        (hwW := zero_lt_one.trans_le hwW) (hwW7 := hwW7)
        (hwl0 := fun j ↦ ((Fact.out : ∀ j, 0 < wl j) j).le) (hwl := hwl)
        (hCW := hU.2.2.2.2.2.2.2) (hν' := hν') (hvol := hvol) (hm' := hm') (hw := hw)
        (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1 := hL1) (hR := hR)
        (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT) (hCTdef := hCTdef)
        (Y := Y) (hY := h𝒴 Y hY) (z := z))
      (fun ζ hζ Y _ z ↦
        val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation (γ := γ) (w := w)
          (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π) (q := q)
          (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁)
          (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1)
          (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb')
          (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci)
          (hm0 := hm0) (hm1 := hm1) (hNK := hsK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3)
          (hsc := four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ) (hr := hR1) (hℓ₁ := hℓ₁)
          (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb)
          (τf := τf) (τc := τc) (hfr := hfr) (e₀ := b / ℓ₁) (hey := hU.1) (hei := hU.2.1) (h1 :=
          hU.2.2.1) (hvG := hU.2.2.2.1)
          (hrq := hU.2.2.2.2.1) (D := Dc * ℓ₁) (hd := hd) (htri := htri) (hπ := hπ) (he := he)
          (he1 := he1) (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq) (hscM := hscR.le)
          (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcharge := hcharge)
          (hA := hζ.1) (hCc := hζ.2) (hθ := hθ0) (hR := hR) (bE := bE) (hZbox := hZbox) (V := V)
          (V' := V')
          (hdomU := hdomU) (hE := hE) (hEe := hEe) (hye := hye) (bT := bT) (μT := μT) (hT := hT)
          (ν' := ν') (m' := m') (𝒳 := 𝒳) (Y := Y) (bN := _) (wv := _) (z := z))
      (fun Y _ z S ↦ by
        subst hℓ₁
        exact differentiableOn_repr_chamberFiniteActivity_splitGaugeDomain γ w ρ p β β₁ m Γ τ π q
          a b' α (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1
          (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).2 hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy
          hcy hdi hfi hci hm0 hm1 hsK hdvd hodd hN3
          (four_mul_mul_lt_of_eq (NeZero.pos _) hM4L hscℓ) hR1 hQPQ hΛ hctr hτd hτr hτb τf τc hfr
          hθ₀ℓ.ge hθ₁ℓ.ge hU.1 hU.2.1 hU.2.2.1 h2 hU.2.2.2.1 hU.2.2.2.2.1 hd htri hπ he he1 hε
          hcharge hr₁ hθ0 (NeZero.pos M) hR V V' _
          (fun σ' hσ' ↦ hZbox (fun c ↦ (z c : ℝ)) (fun c ↦ abs_le.2 (z c).2) σ' fun i ↦ by
            rcases hσ' i with h | h <;> rw [h]
            · simpa using zero_le_one.trans hR1
            · simpa using hR1)
          hdomU hE y _ 𝒳 bT μT hT ν' m' Y S)
      hΛp
  · exact activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains (M := M) (L := L) (k
  :=
      k) (Kc := Kc) (K' := K') (sc := sc) (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m
      := m) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (c' := c')
      (V := V) (V' := V') (bT := bT) (μT := μT) (hT := hT) (ν' := ν') (𝒳 := 𝒳) (κb := κb) (bE := bE)
      (p₀ := p₀) (wW := wW) (wl := wl) (hwW := hwW) (blk := blk) (lblk := lblk) (𝒴 := 𝒴) (h𝒴 := h𝒴)
      (D' := D') (scale := scale) (dom' := dom') (hsK := hsK) (hblk := hblk) (hL := hL) (hMK := hMK)
      (hlblk := hlblk) (b := b) (κ := κ) (ϑ := ϑ) (C := C) (CV := CV) (CC := CC) (hα0 := hα0) (hα1
      := hα1) (hC := hC) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1) (hcov := (hspec (B₁
      := Fin 3 → ZMod (L * (M * K')))).2) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ :=
      hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi)
      (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3)
      (hsc := (four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ)) (κd := κd) (κ₀ := decay₀) (r := ((M
      : ℝ) ^ (1 / 54 : ℝ))) (hκ₀ := decay₀_nonneg) (hrκ := (exp_add_decay₀_le_of_parameterRadius
      hL1' hκ hR')) (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (ctr := ctr) (Λ := Λ) (hΛ := hΛ) (hctr := hctr) (hτd
      := hτd) (hτr := hτr) (hτb := hτb) (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr)
      (hτcb := hτcb) (θ₀ := θ₀) (θ₁ := θ₁) (e₀ := (b / ℓ₁)) (hey := hU.1) (hei :=
      hU.2.1) (h1 := hU.2.2.1) (hvG := hU.2.2.2.1) (hrq := hU.2.2.2.2.1) (dY := dY) (D := (Dc * ℓ₁))
      (hd := hd) (htri := htri) (Rπ := Rπ) (hπ := hπ) (cγ := cγ) (hcγ := hcγ) (cube := cube) (hcubeβ
      := hcubeβ) (e := e) (ε := ε) (CT := CT) (θ := θ) (he := he) (he1 := he1) (hε := hε) (hε' :=
      hε') (hsmall := hsmall) (hq := hq) (hscM := hscR.le) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ :=
      hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard := hcard) (hs4 := hs4) (hG₁ := hU.2.2.2.2.2.1) (hsJ :=
      hU.2.2.2.2.2.2.1) (hcharge := hcharge) (hZbox := hZbox) (hV := hV) (hV' := hV') (U := U)
      (hdomU := hdomU) (h𝒳 := h𝒳) (R' := ((M : ℝ) ^ (1 / 54 : ℝ))) (hR'r := le_rfl) (hR' := hR')
      (hwW7 := hwW7) (hwl := hwl) (hCW := hU.2.2.2.2.2.2.2) (hν' := hν') (hvol := hvol) (hw := hw)
      (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL1 := hL1) (hLM := hLM) (b₀ := b₀) (hb₀ :=
      hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT) (hCTdef := hCTdef) (hκ := hκ) (hcS :=
      hcS) (Λp := Λp) (hΛp := hΛp) (𝒳' := 𝒳') (h𝒳' := h𝒳') (J := J) (f := f) (w' := w') (hw' := hw')
      (hf := hf) (hLκ := hLκ) (hcSL := hcSL) (hdom := hdom) (m' := m') (E := E) (y := y) (hE := hE)
      (hnorm := hn) (hy := hy) (hy1 := hy1) (hEe := hEe) (hye := hye) (hm' := hm')
  · exact activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_domains (M := M)
      (L := L) (k := k) (Kc := Kc) (K' := K') (sc := sc) (γ := γ) (w := w) (ρ := ρ) (p := p) (β :=
      β) (β₁ := β₁)
      (m := m) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (c' :=
      c') (V := V) (V' := V') (bT := bT) (μT := μT) (hT := hT) (ν' := ν') (𝒳 := 𝒳) (κb := κb) (bE :=
      bE) (p₀ := p₀) (wW := wW) (wl := wl) (hwW := hwW) (blk := blk) (lblk := lblk) (𝒴 := 𝒴) (h𝒴 :=
      h𝒴) (D' := D') (scale := scale) (dom' := dom') (hsK := hsK) (hblk := hblk) (hL := hL) (hMK :=
      hMK) (hlblk := hlblk) (b := b) (κ := κ) (ϑ := ϑ) (C := C) (CV := CV) (CC := CC) (hα0 := hα0)
      (hα1 := hα1) (hC := hC) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1) (hcov := (hspec
      (B₁ := Fin 3 → ZMod (L * (M * K')))).2) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁)
      (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi
      := hdi) (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hdvd := hdvd) (hodd := hodd) (hN3
      := hN3) (hsc := (four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ)) (κd := κd) (κ₀ := decay₀)
      (r := ((M : ℝ) ^ (1 / 54 : ℝ))) (hκ₀ := decay₀_nonneg) (hrκ :=
      (exp_add_decay₀_le_of_parameterRadius hL1' hκ hR')) (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (ctr := ctr)
      (Λ := Λ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb) (τf := τf) (τc :=
      τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb) (θ₀ := θ₀) (θ₁ :=
      θ₁) (e₀ := (b / ℓ₁)) (hey := hU.1) (hei := hU.2.1) (h1 := hU.2.2.1) (hvG := hU.2.2.2.1) (hrq
      := hU.2.2.2.2.1) (dY := dY) (D := (Dc * ℓ₁)) (hd := hd) (htri := htri) (Rπ := Rπ) (hπ := hπ)
      (cγ := cγ) (hcγ := hcγ) (cube := cube) (hcubeβ := hcubeβ) (e := e) (ε := ε) (CT := CT) (θ :=
      θ) (he := he) (he1 := he1) (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq) (hscM :=
      hscR.le) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard := hcard) (hs4 :=
      hs4) (hG₁ := hU.2.2.2.2.2.1) (hsJ := hU.2.2.2.2.2.2.1) (hcharge := hcharge) (hZbox := hZbox)
      (hV := hV) (hV' := hV') (U := U) (hdomU := hdomU) (h𝒳 := h𝒳) (R' := ((M : ℝ) ^ (1 / 54 : ℝ)))
      (hR'r := le_rfl) (hR' := hR') (hwW7 := hwW7) (hwl := hwl) (hCW := hU.2.2.2.2.2.2.2) (hν' :=
      hν') (hvol := hvol) (hw := hw) (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL1 := hL1)
      (hLM := hLM) (b₀ := b₀) (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT)
      (hCTdef := hCTdef) (hκ := hκ) (hcS := hcS) (Λp := Λp) (hΛp := hΛp) (𝒳' := 𝒳') (h𝒳' := h𝒳') (J
      := J) (f := f) (w' := w') (hw' := hw') (hf := hf) (hLκ := hLκ) (hcSL := hcSL) (hdom := hdom)
      (m₁ := m₁) (m₂ := m₂) (E₁ := E₁) (E₂ := E₂) (y₁ := y₁) (y₂ := y₂) (hθ := hθ0) (hδ0 := hδ0) (hδ
      := hδ) (hE₁ := hE₁) (hE₂ := hE₂) (hnorm₁ := hn₁) (hnorm₂₁ := hn₂₁) (hy₁ := hy₁) (hy₂₁ := hy₂₁)
      (hy1₁ := hy1₁) (hy1₂ := hy1₂) (hEe₁ := hEe₁) (hEe₂ := hEe₂) (hye₁ := hye₁) (hye₂ := hye₂) (hm₁
      := hm₁) (hm₂₁ := hm₂₁)
  · intro c hc mₖ 𝓔 m₀ hE h𝓔 hEe hm₀ hm
    exact activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_ball (M := M) (L := L) (k :=
      k) (Kc := Kc) (K' := K') (sc := sc) (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m
      := m) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (c' := c')
      (V := V) (V' := V') (bT := bT) (μT := μT) (hT := hT) (ν' := ν') (𝒳 := 𝒳) (κb := κb) (bE := bE)
      (p₀ := p₀) (wW := wW) (wl := wl) (hwW := hwW) (blk := blk) (lblk := lblk) (𝒴 := 𝒴) (h𝒴 := h𝒴)
      (D' := D') (scale := scale) (dom' := dom') (hsK := hsK) (hblk := hblk) (hL := hL) (hMK := hMK)
      (hlblk := hlblk) (b := b) (κ := κ) (ϑ := ϑ) (C := C) (CV := CV) (CC := CC) (hα0 := hα0) (hα1
      := hα1) (hC := hC) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1) (hcov := (hspec (B₁
      := Fin 3 → ZMod (L * (M * K')))).2) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ :=
      hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi)
      (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3)
      (hsc := (four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ)) (κd := κd) (κ₀ := decay₀) (r := ((M
      : ℝ) ^ (1 / 54 : ℝ))) (hκ₀ := decay₀_nonneg) (hrκ := (exp_add_decay₀_le_of_parameterRadius
      hL1' hκ hR')) (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (ctr := ctr) (Λ := Λ) (hΛ := hΛ) (hctr := hctr) (hτd
      := hτd) (hτr := hτr) (hτb := hτb) (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr)
      (hτcb := hτcb) (θ₀ := θ₀) (θ₁ := θ₁) (e₀ := (b / ℓ₁)) (hey := hU.1) (hei :=
      hU.2.1) (h1 := hU.2.2.1) (hvG := hU.2.2.2.1) (hrq := hU.2.2.2.2.1) (dY := dY) (D := (Dc * ℓ₁))
      (hd := hd) (htri := htri) (Rπ := Rπ) (hπ := hπ) (cγ := cγ) (hcγ := hcγ) (cube := cube) (hcubeβ
      := hcubeβ) (e := e) (ε := ε) (CT := CT) (θ := θ) (he := he) (he1 := he1) (hε := hε) (hε' :=
      hε') (hsmall := hsmall) (hq := hq) (hscM := hscR.le) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ :=
      hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard := hcard) (hs4 := hs4) (hG₁ := hU.2.2.2.2.2.1) (hsJ :=
      hU.2.2.2.2.2.2.1) (hcharge := hcharge) (hZbox := hZbox) (hV := hV) (hV' := hV') (U := U)
      (hdomU := hdomU) (h𝒳 := h𝒳) (R' := ((M : ℝ) ^ (1 / 54 : ℝ))) (hR'r := le_rfl) (hR' := hR')
      (hwW7 := hwW7) (hwl := hwl) (hCW := hU.2.2.2.2.2.2.2) (hν' := hν') (hvol := hvol) (hw := hw)
      (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL1 := hL1) (hLM := hLM) (b₀ := b₀) (hb₀ :=
      hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT) (hCTdef := hCTdef) (hκ := hκ) (hcS :=
      hcS) (Λp := Λp) (hΛp := hΛp) (𝒳' := 𝒳') (h𝒳' := h𝒳') (J := J) (f := f) (w' := w') (hw' := hw')
      (hf := hf) (hLκ := hLκ) (hcSL := hcSL) (hdom := hdom) (mₖ := mₖ) (𝓔 := 𝓔) (hE := hE) (h𝓔 :=
      h𝓔) (hEe := hEe) (𝒮 := 𝒮) (h𝒮 := h𝒮) (σ := σ) (hσ := hσ) (m₀ := m₀) (hm₀ := hm₀) (hm := hm) (c
      := c) (hc := hc)
  · intro c hc m₁ m₂ 𝓔₁ 𝓔₂ m₀₁ m₀₂ hE₁ hE₂ h𝓔₁ h𝓔₂ hEe₁ hEe₂ hm₀₁ hm₀₂ hm₁ hm₂
    exact activityNorm_sub_reblockFamily_chamberFluctuationLogarithm_le_of_ball (M := M) (L := L) (k
      := k) (Kc := Kc) (K' := K') (sc := sc) (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁)
      (m := m) (Γ := Γ) (τ := τ) (π := π) (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (c' :=
      c') (V := V) (V' := V') (bT := bT) (μT := μT) (hT := hT) (ν' := ν') (𝒳 := 𝒳) (κb := κb) (bE :=
      bE) (p₀ := p₀) (wW := wW) (wl := wl) (hwW := hwW) (blk := blk) (lblk := lblk) (𝒴 := 𝒴) (h𝒴 :=
      h𝒴) (D' := D') (scale := scale) (dom' := dom') (hsK := hsK) (hblk := hblk) (hL := hL) (hMK :=
      hMK) (hlblk := hlblk) (b := b) (κ := κ) (ϑ := ϑ) (C := C) (CV := CV) (CC := CC) (hα0 := hα0)
      (hα1 := hα1) (hC := hC) (hbd := (hspec (B₁ := Fin 3 → ZMod (L * (M * K')))).1) (hcov := (hspec
      (B₁ := Fin 3 → ZMod (L * (M * K')))).2) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁)
      (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi
      := hdi) (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hdvd := hdvd) (hodd := hodd) (hN3
      := hN3) (hsc := (four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ)) (κd := κd) (κ₀ := decay₀)
      (r := ((M : ℝ) ^ (1 / 54 : ℝ))) (hκ₀ := decay₀_nonneg) (hrκ :=
      (exp_add_decay₀_le_of_parameterRadius hL1' hκ hR')) (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (ctr := ctr)
      (Λ := Λ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb) (τf := τf) (τc :=
      τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb) (θ₀ := θ₀) (θ₁ :=
      θ₁) (e₀ := (b / ℓ₁)) (hey := hU.1) (hei := hU.2.1) (h1 := hU.2.2.1) (hvG := hU.2.2.2.1) (hrq
      := hU.2.2.2.2.1) (dY := dY) (D := (Dc * ℓ₁)) (hd := hd) (htri := htri) (Rπ := Rπ) (hπ := hπ)
      (cγ := cγ) (hcγ := hcγ) (cube := cube) (hcubeβ := hcubeβ) (e := e) (ε := ε) (CT := CT) (θ :=
      θ) (he := he) (he1 := he1) (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq) (hscM :=
      hscR.le) (hΛL := hΛL) (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard := hcard) (hs4 :=
      hs4) (hG₁ := hU.2.2.2.2.2.1) (hsJ := hU.2.2.2.2.2.2.1) (hcharge := hcharge) (hZbox := hZbox)
      (hV := hV) (hV' := hV') (U := U) (hdomU := hdomU) (h𝒳 := h𝒳) (R' := ((M : ℝ) ^ (1 / 54 : ℝ)))
      (hR'r := le_rfl) (hR' := hR') (hwW7 := hwW7) (hwl := hwl) (hCW := hU.2.2.2.2.2.2.2) (hν' :=
      hν') (hvol := hvol) (hw := hw) (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL1 := hL1)
      (hLM := hLM) (b₀ := b₀) (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT)
      (hCTdef := hCTdef) (hκ := hκ) (hcS := hcS) (Λp := Λp) (hΛp := hΛp) (𝒳' := 𝒳') (h𝒳' := h𝒳') (J
      := J) (f := f) (w' := w') (hw' := hw') (hf := hf) (hLκ := hLκ) (hcSL := hcSL) (hdom := hdom)
      (m₁ := m₁) (m₂ := m₂) (𝓔₁ := 𝓔₁) (𝓔₂ := 𝓔₂) (hθ := hθ0) (hE₁ := hE₁) (hE₂ := hE₂) (h𝓔₁ := h𝓔₁)
      (h𝓔₂ := h𝓔₂) (hEe₁ := hEe₁) (hEe₂ := hEe₂) (𝒮 := 𝒮) (h𝒮 := h𝒮) (σ := σ) (hσ := hσ) (m₀₁ :=
      m₀₁) (m₀₂ := m₀₂) (hm₀₁ := hm₀₁) (hm₀₂ := hm₀₂) (hm₁ := hm₁) (hm₂ := hm₂) (c := c) (hc := hc)

end ScaledCorrectionConstants

section ScaledCorrectionOrdered

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter

/-- **[NL1, prop:rgnl-scaled-correction] at the ordered constants** (reduction of the norm
clause on `Ball_k^x(4)` and of eq:rgnl-coupling-Lipschitz on `Ball_k^x(1)`, QED3.tex:12525–12538
at 31a47c5, to the structural data and the scalar mass extraction): in the order of
prop:ordered-constants (QED3.tex:20899–20923, 21138–21149), after `L` (odd, `L > 1`) and the
chamber data there are the fermion constants `(ϑ, C, C_V, C_C)`, the photon constants `(C_P, γ_P)`
and a polymer decay rate `κ` with eq:rg-contraction-polymer-parameters such that, for every
sufficiently large power `M` of `L`, all `D_c, R_π, b₀` and `0 < ε ≤ 1/200`, there is a charge
ceiling `ē > 0` below which both clauses hold at every scale `k`, every charge `0 < e ≤ ē` and
every fine penalty `b' ∈ [1 - L⁻¹, 1]`, the range of FBM1's `b_k` (QED3.tex:6893–6894), so that
the ceiling does not depend on the scale through `b_k`.
The smallness conditions of
`exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` are discharged by
`exists_pow_chargeCeiling_activityNorm_conditions` at the printed weight
`C_w = 64 K_pol max{C^F, 116 C_P M^{402α₀}, 4 e^{2γ_w} M^{27α₀}}` (`topConst`,
eq:rgcov-top-constants, QED3.tex:12900–12905), with `C^F` the printed constant of
eq:constants-fermion-calibration (QED3.tex:20966–20984: `C_By = (1 + 2e)√2 max(1, b_-⁻¹)`,
`C_Γ`, `C_1`, `b_- = 1 - L⁻¹`) at `a' = 2 C`, the printed `κ' = κ_w + κ₀` with `κ_w = κ + κ₀ + 3`
(QED3.tex:7513, 8242), `M^{α₀} = M^{1/54}`
(`2 C ℓ₁` bounds the local inverses, `exists_holderParametrix_blockedChamberDirac`, in the role of
eq:zero-row-bounds, QED3.tex:7156–7159; at this `a'` twice the carrier's `H`, `δH`, `Γ` and `M`
constants (the Euclidean spinor norm) are below the printed displays of
prop:coarse-local-family-bounds, `weakenedFamilyRows_le_printedFamilyBounds`)
(`fermionRows_le_printedFermionConstant`; `b ≤ 1`, the source keeps `b = 1`, QED3.tex:20963),
and the printed rate `γ_w = min(γ^F, γ_P / 2)` (`topRate`) at the carrier's fermion rate
`γ^F = ϑ` with the printed `ϑ L ≤ 1/6` (QED3.tex:7776–7777; block data `D_c, R_π ≥ 0`,
`D_c + 2 R_π ≤ 6 L`, `fermionRate_conditions_of_mul_le`). The carrier's `2 C` is NOT yet shown
to be the printed `a' = max(C_5, C_00) Σ_n e^{-γ|n|_∞}` (QED3.tex:7151–7154; Divergences
DEF-CHAMBER-HK-PHASE). Its row sums by
`exists_summabilityConstant` at `γ_w` (the printed conditions; the families at any frame
`τ = τ_f + τ_c ∘ β₁` with `2 Λ_c ≤ 3 L ℓ₁`, the
frame factor bounded as in `exists_constants_…`), with `d_Y` the torus
distance of the coarse lattice and `C_T` the reconstruction
constant at `b₀`. The remaining premises are the structural premises on the data and the printed
hypotheses (`|q| = e`, `p_{0,k} ≤ e^{-ε/4}`, the balls of the two clauses). The first clause
(the lift values of `F` on `R̃_k^- × 𝔛_k`) is that of `exists_constants_…`. The scalar extraction
`hm₀` (RN1 prop:rg-scalar-counterterms at the generators of the first localization) is a premise
here, discharged by `…_le_chamber` (ChamberScaledCorrection). The second clause is the holomorphy
of `E_k^#` on `R̃_k^- × 𝔛_k`, the third and fourth the norm and Lipschitz clauses for every
incoming datum `(m', E, y)`, the last two their instances at NLM1's data with the remainder read at
a translated first connection `(𝒜 - c, 𝒞)`, all of
`exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` at these constants.
Owed: the structural premises at the concrete QED objects; the remaining clauses of
`E_k^* ∈ K_{k+1}^{x,ℂ}`; real data; `k = 0`; `𝒞 = 0`. -/
theorem exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ b₀ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (b' c' : ℝ) (V V' : Matrix s s ℂ)
          (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      ∀ (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
          (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Fin 3 → ZMod (L * Kc)) {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
          (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'},
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) →
      M * (L * Kc) = L * (M * K') →
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      b' ≤ 1 →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      ℓ₁ = L ^ k →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      ∀ {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)},
      (∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) →
      ∀ {CT : ℝ},
      |q| = e →
      Λ ≤ 3 * (L * ℓ₁) →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      wW ≤ 7 →
      wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (X : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {J : Type*} [Fintype J] [LinearOrder J]
          (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)
            →ₗ[ℂ]
            (J → ℂ)) {w' : J → ℝ},
      0 ≤ w' →
      (∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
          →
      (∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
        (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      sc = M * ℓ₁ →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      ∀ σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ,
      (∀ X v, ‖σ X v‖ = 1) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * Kc)))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous
            (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
              hT ν'
                m' E y
                𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E
            y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c'
            V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      (∀ (δ : ℝ) (m₁ m₂ : ℂ) (E₁ E₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L
        ^ k * (L * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'))))
        (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L *
        (M * K'))) ×ₗ Fin 2 → ℂ)) (y₁ y₂ : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        0 ≤ δ → δ < 3 → IsAnalyticOn U E₁ → IsAnalyticOn U E₂ →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E₁ ≤ ENNReal.ofReal (3 * e ^ (1 / 4 - 7 * ε)) →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (E₂ - E₁) ≤ ENNReal.ofReal (δ * (3 * e ^ (1 / 4 - 7 *
          ε))) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₁ X) ≤ 8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₂ X - y₁ X) ≤ δ * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε))) →
        (∀ X, y₁ X ≠ 0 → ∃ c, X = {c}) → (∀ X, y₂ X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X ζ, E₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y₁ X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc
          s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) → (∀ X, y₂ X ∈ CliffordAlgebra.even (0 :
          QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))) →
        ‖m₁‖ ≤ 2 * e ^ (3 / 4 - 8 * ε) → ‖m₂ - m₁‖ ≤ δ * (2 * e ^ (3 / 4 - 8 * ε)) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c' V V' bT μT hT ν' m₂ E₂ y₂ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ) - reblockFamily 𝒳' (fun X ↦
          X.image (torusCoarse L Kc)) f scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ
          τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁ y₁ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3))) ∧
      (∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold
          e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1
          + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M)
          θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
        ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M
        * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ},
        IsAnalyticOn U 𝓔 →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X
          ↦ 𝓔 X 0) c = m₀ • 1) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c'
            V V' bT μT
          hT ν' (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex
          sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
          0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔
          X (ζ.1 - c, ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀)
          0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      ∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold e
        ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3
        * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      ∀ (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L
        * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
        ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
        ×ₗ Fin 2 → ℂ)) {m₀₁ m₀₂ : ℂ},
      IsAnalyticOn U 𝓔₁ →
      IsAnalyticOn U 𝓔₂ →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₁ X 0) c = m₀₁ • 1) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₂ X 0) c = m₀₂ • 1) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
        scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
        ℓ₁ c' V
          V' bT μT hT
        ν' (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex sc
        (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₁ X
        (ζ.1 - c, ζ.2))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L
        ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴
        Λp X ζ) -
        reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale (fun X ζ ↦
          chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
          hT ν'
            (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L
          * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₂ X
          (ζ.1 - c, ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂)
          0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) +
        (activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (𝓔₁ - 𝓔₂)).toReal /
        e ^ (1 / 4 - 7 * ε))) := by
  obtain ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, hinst⟩ :=
    exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le γ w ρ hγ hγγ hw hρ
      hw0 hw3 hρ1 L hL hL1 hb hκpos hα0 hα1 hθ0 hθ1 bE
  obtain ⟨κd, hκ, hLκ, hev⟩ :=
    exists_pow_chargeCeiling_activityNorm_conditions L hL hL1 b ϑ C CV CC CP hγP
  have hγw : 0 < topRate ϑ γP := lt_min hϑ (half_pos hγP)
  obtain ⟨cγ, hcγ1, hrows⟩ := exists_summabilityConstant L κb hγw hϑ
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    hev.mono fun M hM ↦ ?_⟩
  intro _ Dc Rπ b₀ ε hε hε' hDc hRπ hDR
  obtain ⟨hLM, hM4L, hMF, -, hMlog, hR', hCw⟩ := hM
  -- the printed `C^F` of eq:constants-fermion-calibration at `a' = 2 C`, `κ' = κ_w + κ₀`
  have hrate := fermionRate_conditions_of_mul_le hϑ.le hϑL hDc hRπ hDR
    (by linarith [decay₀_nonneg] : (0 : ℝ) ≤ κd)
  have hr : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 54 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 NeZero.one_le) (by norm_num)
  obtain ⟨CΓ, hCΓ⟩ : ∃ CΓ : ℝ, CΓ = 2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
      128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C) := ⟨_, rfl⟩
  obtain ⟨CF, hCF⟩ : ∃ CF : ℝ, CF = 2 * max (max (304 * Real.exp 1 * max 1 b * (2 * C) *
      ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) (max (CΓ * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27)
        (32 * Real.exp 1 * max 1 (b ^ 2) * (2 * C) * Real.exp (27 * (κd + decay₀ + 3 + decay₀)))))
      (max ((1 + 2 * Real.exp 1) * Real.sqrt 2 * max 1 (1 - (L : ℝ)⁻¹)⁻¹)
        (max (304 * Real.exp 1 * max 1 b * (2 * C))
          (max CΓ (Real.exp 1 * b ^ 2 * (32 * (2 * C)) ^ 2)))) :=
    ⟨_, rfl⟩
  obtain ⟨hCFJ, hCFGΓ⟩ := fermionRows_le_printedFermionConstant (L := L) (by omega) hb hb1 hC
    (le_mul_of_one_le_left hC one_le_two) hr hrate.1 hrate.2.1 hrate.2.2 CΓ CF hCΓ hCF
  obtain ⟨Cw, hCwdef⟩ : ∃ Cw : ℝ,
      Cw = topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) (topRate ϑ γP) M := ⟨_, rfl⟩
  obtain ⟨hCw1, hCwJ, hCwGΓ, hCwP, hch⟩ := hCw Dc Rπ _ CF hγw.le hCFJ hCFGΓ Cw hCwdef
  obtain ⟨ē, hē, hē'⟩ := hch cγ (reconstructionRowConstant L b₀) ε hε hε'
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  obtain ⟨he1, hsmall, h160, hcharge, hcS, hcSL, hFV, hFH, hsJ, hG₁, hCW, hph⟩ := hē' e he heē
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m Γ τ π q a ℓ₁ _ _ _ b' c' V V' bT μT hT ν' 𝒳 p₀ _ wW wl
    _ _ hwW blk lblk 𝒴 h𝒴 D' _ _ scale dom' hsK hblk hMK hlblk hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1 hb'2 hc'
    hdy
    hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hℓ₁ hQPQ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr
    hτcb hΛcL θ₀ θ₁ hd hπ
    cube
    hcubeβ CT hq hΛL hθ₀ℓ hθ₁ℓ hcard hs4 hV hV' U hdomU h𝒳 hwW7 hwl hν' hvol hb₀ hbT hμ0 hμ1 hhT
    hCTdef Λp hΛp 𝒳' h𝒳' J _ _ f w' hw' hf hdom hscℓ hp₀
  obtain ⟨hrow, hbas, hcγ⟩ := hrows (M * K')
  obtain ⟨hCwG, hCwΓ⟩ := hCwGΓ b' hb'1 hb'2
  have hb' : 0 < b' := (sub_pos.2 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hL1))).trans_le hb'1
  subst hCTdef
  intro _
  exact hinst (M := M) (κd := κd) (dY := torusDist) (Dc := Dc) (Rπ := Rπ) (cγ := cγ) (e := e) (ε :=
    ε) (b₀ := b₀) (Cw := Cw) (γw := topRate ϑ γP) p β β₁ m Γ τ π q a b' ℓ₁ c' V V' bT μT hT ν' 𝒳 p₀
    wW wl hwW blk lblk h𝒴 scale hsK hblk hMK hlblk hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi
    hfi hci hm0 hm1 hdvd hodd hN3 hℓ₁ hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hΛcL hd
    torusDist_triangle hπ hcγ hcubeβ
    he he1 hε.le hε' hsmall hq hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hcharge hV hV' hdomU h𝒳 hR' hwW7 hwl hν'
    hvol hLM hb₀ hbT hμ0 hμ1 hhT rfl hκ hcS hΛp h𝒳' f hw' hf hLκ hcSL
    hdom hscℓ hM4L hCw1 hcγ1 hCwJ hCwG hCwΓ hCwP hγw (topRate_le_right ϑ γP) hrow hbas hMF hMlog
    hFV hFH hsJ hG₁ hCW hph hp₀

/-- **The second fermion condition of `M_F` from the first** (eq:constants-M, QED3.tex:20907–20910
at 31a47c5, in the carrier's forms `M ≥ (128 C_C C)²` and `M ≥ 128 C_C C e^{27κ'}`): for
`X = 128 C_C C`, `X² ≤ M` and `e^{κ'} ≤ M^{α₀}`, `α₀ = 1/54`, give `X e^{27κ'} ≤ M`
(`X ≤ √M` and `e^{27κ'} ≤ M^{27α₀} = √M`). -/
theorem mul_exp_le_of_sq_le_of_exp_le_rpow {X κ' M : ℝ} (hM : 0 ≤ M)
    (hXM : X ^ 2 ≤ M) (hκ : Real.exp κ' ≤ M ^ (1 / 54 : ℝ)) :
    X * Real.exp (27 * κ') ≤ M := by
  have h27 : Real.exp κ' ^ 27 = Real.exp (27 * κ') := by
    rw [← Real.exp_nat_mul]; norm_num
  have hP : Real.exp (27 * κ') ≤ (M ^ (1 / 54 : ℝ)) ^ 27 :=
    h27 ▸ pow_le_pow_left₀ (Real.exp_pos _).le hκ 27
  have hsq := rpow_one_div_fiftyFour_pow_sq hM
  have hP0 : 0 ≤ (M ^ (1 / 54 : ℝ)) ^ 27 := pow_nonneg (Real.rpow_nonneg hM _) _
  have hXP : X ≤ (M ^ (1 / 54 : ℝ)) ^ 27 :=
    le_of_pow_le_pow_left₀ two_ne_zero hP0 (hXM.trans_eq hsq.symm)
  calc X * Real.exp (27 * κ') ≤ (M ^ (1 / 54 : ℝ)) ^ 27 * (M ^ (1 / 54 : ℝ)) ^ 27 :=
        mul_le_mul hXP hP (Real.exp_pos _).le hP0
    _ = M := by rw [← sq, hsq]

/-- **The short-pair smallness in charge units**: `|q| θ₀ ℓ₁ ≤ e^ε`, `|q| θ₁ ℓ₁ ≤ 3 e^ε` and
NLM1's charge condition `3 M e^ε ≤ 1` at `M ≥ 8` give `6 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` (the conclusion of
`six_mul_abs_mul_referenceDistance_le` at any reference distances in these bounds). -/
theorem six_mul_abs_mul_add_le {q e ε ℓ₁ θ₀ θ₁ M : ℝ} (he : 0 < e)
    (h0 : |q| * θ₀ * ℓ₁ ≤ e ^ ε) (h1 : |q| * θ₁ * ℓ₁ ≤ 3 * e ^ ε) (hM : 8 ≤ M)
    (h3M : 3 * M * e ^ ε ≤ 1) : 6 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1 := by
  have hε0 : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he ε).le
  have h24 : 24 * e ^ ε ≤ 3 * M * e ^ ε :=
    mul_le_mul_of_nonneg_right (by linarith only [hM]) hε0
  have hx : |q| * (ℓ₁ * (θ₀ + θ₁)) = |q| * θ₀ * ℓ₁ + |q| * θ₁ * ℓ₁ := by ring
  rw [hx]
  linarith only [h0, h1, h24, h3M]

/-- **prop:coarse-local-family-bounds at the ordered constants, with the reference distances in
charge units** (reduction, NOT the source statement: `a' = 2 C` is the carrier's row constant,
not yet the printed `a' = max(C_5, C_00) Σ_n e^{-γ|n|_∞}` of QED3.tex:7150–7154 at 31a47c5,
Divergences DEF-W111-SCALE (13); and the domain is the local form below, at any reference
distances). The common proof of the sub-domain corollary
`exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds` and of the `G̃_k` corollary
`exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_isLocallyGaugeBounded`.
The reference distances `θ₀, θ₁ ≥ 0` enter only through `|q| θ₀ ℓ₁ ≤ e^ε` and
`|q| θ₁ ℓ₁ ≤ 3 e^ε`; the domain is every `A` within `θ₁` of a real `A₀`, with `A₀` within `θ₀`
of `dν_j` on the links based within `3 L ℓ₁` of the three cubes around `j`. The constants, the
consumed conditions and the four displays are those described at the sub-domain corollary; the
charge ceiling also has `ē ≤ 1`. -/
theorem exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_chargeDistance
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ * L ≤ 1 / 6 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ē ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (b' c' : ℝ),
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      sc = M * ℓ₁ →
      a * ℓ₁ = 1 →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      Λ ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      |q| = e →
      0 ≤ θ₀ → 0 ≤ θ₁ → |q| * θ₀ * ℓ₁ ≤ e ^ ε → |q| * θ₁ * ℓ₁ ≤ 3 * e ^ ε →
      Fintype.card s ≤ 4 →
      ∀ {A₀ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ}
        {ν : (Fin 3 → ZMod (L * Kc)) → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ},
      (∀ j x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧
          x' ∈ cubeSites sc (L * Kc) (cubeNeighbours j)) →
        |A₀ (linkEquiv (x, μ)) - (ν j (x + p (Pi.single μ 1)) - ν j x)| ≤ θ₀) →
      ∀ {A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
          cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
          32 * Real.exp 1 * b' * (2 * C) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ (Q : Type) [Fintype Q]
          (fst snd : Q → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)),
        (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) →
        ∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (Matrix.holderQuotient (s := s) fst snd
            (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α)
            (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
              (fst q').1 (snd q').1) *
          weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
          304 * Real.exp 1 * b' * (2 * C) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) s s ℂ).symm
            (weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a
              b' c' (expLinkC q A) (expPhaseC q τ A) t) y y'‖) ≤
          (2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
            128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C)) *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * Real.exp (-(ϑ * torusDist y y'))) ∧
      ∀ Z : Finset (Fin 3 → ZMod (L * Kc)),
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Z : Set (Fin 3 → ZMod (L * Kc)))).Connected → ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) s s ℂ).symm
            (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1
              a b' (expLinkC q A) (expPhaseC q τ A) Z) y y'‖) ≤
          32 * Real.exp 1 * b' ^ 2 * (2 * C) * Real.exp (27 * (κd + decay₀ + 3 + decay₀)) *
            Real.exp (-(ϑ * torusDist y y') - (κd + decay₀ + 3 + decay₀) *
              (EuclideanSpace.torusTreeLength (L * Kc) Z).toReal) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨ϑ, hϑ, hϑ6, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_covariance_spec_of_gauge γ w ρ hγ hγγ hw hρ hw0 L hb hκpos hα0 hα1
      (6 * L : ℝ)⁻¹ (inv_pos.2 (mul_pos (by norm_num) hL0))
  have hϑL : ϑ * L ≤ 1 / 6 :=
    calc ϑ * L ≤ (6 * L : ℝ)⁻¹ * L := mul_le_mul_of_nonneg_right hϑ6 hL0.le
      _ = 1 / 6 := by field_simp
  obtain ⟨κd, hκ, hLκ, hev⟩ :=
    exists_pow_chargeCeiling_activityNorm_conditions L hL hL1 b ϑ C CV CC 0 one_pos
  refine ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, κd, hκ, hLκ, hev.mono fun M hM ↦ ?_⟩
  intro _ Dc Rπ ε hε hε' hDc hRπ hDR
  obtain ⟨hLM, hM4L, hMF, -, -, hR', -⟩ := hM
  obtain ⟨ē, hē, hē'⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (((eventually_le_nhds (one_pos : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and <|
      (eventually_mul_rpow_le (160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M) one_pos hε).and <|
      (eventually_mul_rpow_le (2 * CV * C * (1 + 3 * L)) one_pos hε).and <|
      eventually_mul_rpow_le (128 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C *
        (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 * L)))) one_pos hε)
  refine ⟨ē, hē, (hē' ē hē le_rfl).1, fun e he heē ↦ ?_⟩
  obtain ⟨-, h160, hFV, hFH⟩ := hē' e he heē
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m Γ τ π q a ℓ₁ _ b' c' hsK hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1
    hc' hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hscℓ ha hQPQ ctr Λ hΛ hctr hτd hτr hτb hΛL
    θ₀ θ₁ hd hπ hq hθ₀ hθ₁ hq0 hq1 hs4 A₀ ν hA₀ A hA
  have hℓ1 : (1 : ℝ) ≤ ℓ₁ := Nat.one_le_cast.2 NeZero.one_le
  have hℓ0 : (0 : ℝ) < ℓ₁ := lt_of_lt_of_le one_pos hℓ1
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hL3 : 3 ≤ L := by rcases hL with ⟨j, hj⟩; omega
  have hM9 : 9 ≤ M := le_trans (by norm_num) ((Nat.pow_le_pow_left hL3 2).trans hLM)
  have hM8 : (8 : ℝ) ≤ M := by exact_mod_cast (by omega : 8 ≤ M)
  have hLMr : (L : ℝ) ≤ M := by
    exact_mod_cast (Nat.le_self_pow two_ne_zero L).trans hLM
  have hscR : (sc : ℝ) = M * ℓ₁ := by rw [hscℓ, Nat.cast_mul]
  have hr : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hPM := rpow_one_div_fiftyFour_pow_sq (zero_le_one.trans hM1)
  have hcs := card_mul_weight_le (Nat.cast_nonneg (Fintype.card s)) (by exact_mod_cast hs4) hw3
    hρ1
  have hΛθ9 : |q| * (Λ * θ₁) ≤ 9 * L * e ^ ε := by
    have h := mul_le_mul_of_nonneg_left hΛL (mul_nonneg (abs_nonneg q) hθ₁)
    have h' := mul_le_mul_of_nonneg_left hq1 (by linarith only [hL1'] : (0 : ℝ) ≤ 3 * L)
    linarith only [h, h']
  have hB : 0 ≤ b / ℓ₁ := div_nonneg hb hℓ0.le
  have hK : 0 ≤ 144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 * L)) := by positivity
  have hrow := connectionRow_of_uniform hℓ0 hC (one_le_pow₀ hr) hPM hscR hK he
    (connectionRow_mul_le hϑ.le hℓ1 hb hcs.1 hcs.2.1 hcs.2.2 hθ₁ (zero_le_one.trans hΛ) he hq1
      hΛθ9) hMF hFH
  have hfr := abs_mul_frameLength_le (Λc := 0) hθ₁ hq1 hΛL (by rw [mul_zero]; positivity) h160
    hL1' hLMr he hε.le
  rw [add_zero] at hfr
  have hΛθ : |q| * (Λ * θ₁) ≤ 1 / 12 := hfr.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    linarith only [this])
  have hrate := fermionRate_conditions_of_mul_le hϑ.le hϑL hDc hRπ hDR
    (by linarith [decay₀_nonneg] : (0 : ℝ) ≤ κd)
  have hϑD : ϑ / ℓ₁ * (Dc * ℓ₁) = ϑ * Dc := by field_simp
  have h3M : 3 * M * e ^ ε ≤ 1 := by
    have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
      Real.one_le_rpow hL1' (by linarith only [hε])
    have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
    have hMe : 0 ≤ (M : ℝ) * e ^ ε := mul_nonneg (zero_le_one.trans hM1) hea.le
    have : 3 * M * e ^ ε ≤ 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by
      have h := mul_le_mul_of_nonneg_right hLp hMe
      linarith only [h, hMe]
    linarith only [this, h160]
  have hbm : (0 : ℝ) < 1 - (L : ℝ)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hL1))
  exact weakenedFamilies_euclidean_le_printedFamilyBounds
    (hspec (B := B) (B₁ := Fin 3 → ZMod (L * (M * K'))) (Bc := Bc)).1
    (hspec (B := B) (B₁ := Fin 3 → ZMod (L * (M * K'))) (Bc := Bc)).2 hC hs4
    (N := L ^ k * (L * (M * K'))) p hp hβt hβ₁t hL₁ hΓ hΓΓ (hbm.trans_le hb'1) hc' hdy hfy hcy
    hdi hfi hci hm0 hm1 (K := L * Kc) hsK hdvd hodd hN3
    (four_mul_mul_lt_of_eq (NeZero.pos ℓ₁) hM4L hscℓ) (r := (M : ℝ) ^ (1 / 54 : ℝ)) hr hQPQ hΛ
    hctr hτd hτr hτb hθ₀ hA₀ (smallConnection_of_uniform hCV hC hL0.le hθ₀ hΛL hq0 hFV)
    (by linarith only [hΛθ]) (e := b / ℓ₁) (norm_le_of_sq_le_mul_re hB hdy)
    (abs_le_of_sq_le_mul hB hfi hdi) (le_of_eq_of_le (by norm_num) hrow.1)
    (le_of_eq_of_le (by norm_num) hrow.2)
    (dY := torusDist) (D := Dc * ℓ₁) hd
    torusDist_triangle (R := Rπ) hπ ha (bm := 1 - (L : ℝ)⁻¹) hbm hb'1 hΛθ
    (by rw [hϑD]; exact hrate.1)
    (by rw [hϑD]; exact le_of_eq_of_le (by ring) hrate.2.1) (κ' := κd + decay₀ + 3 + decay₀)
    (by rw [hϑD]; linarith only [hrate.2.2, decay₀_nonneg])
    (exp_fermionPolymerRate_le_of_parameterRadius hL1' hκ hR')
    (six_mul_abs_mul_add_le he hq0 hq1 hM8 h3M) hα1.le hA

/-- **prop:coarse-local-family-bounds at the ordered constants, on the RG's sub-domain**
(reduction on a sub-domain — NOT the source statement, for two reasons. (1) The constant:
`a' = 2 C` is the carrier's row constant, not yet the printed
`a' = max(C_5, C_00) Σ_n e^{-γ|n|_∞}` of QED3.tex:7150–7154 at 31a47c5. (2) The domain: the
reference-domain hypotheses, `A` within `θ₁` of a real `A₀` and `A₀` within `θ₀` of `dν_j` near
the enlarged cubes at `θ₀ ℓ₁ = e^{-3/4+ε}`, `θ₁ ℓ₁ = e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`, are
narrower in radius than `G̃_k` (QED3.tex:7213–7218, radius `e^{-1+ε}`), the domain that
prop:coarse-local-family-bounds reads (l.7794–7810: its families eq:local-coarse-families,
l.7746–7755, are built from prop:weakened-polymer-propagators, "For `A ∈ G̃_k`", l.7522–7523).
These radii are the RG's consumption domain `R̃_k + 𝔛_k` with its analytic margin: the threshold
`θ_1 = e^{-3/4+ε}` of `R_k` (l.9494–9498), the radius `e^{-1+2ε}` of `𝔛_k` (l.8420–8424) and the
margin `‖tZ‖ ≤ e^{-3/4+4ε}/4` (l.11355–11357), inside `G̃_k` by eq:rg-total-domain-inclusion
(l.8742). The `G̃_k` version is
`exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_isLocallyGaugeBounded`.
Divergences DEF-W111-SCALE (13).) The chain-level instance of
`weakenedFamilies_euclidean_le_printedFamilyBounds`: every premise of that theorem is discharged
at the chain's constants. After `L` (odd, `L > 1`) and the chamber data there are FBM1's
`(ϑ, C, C_V, C_C)` (`exists_weakenedFamiliesC_covariance_spec_of_gauge`, the printed
`ϑ L ≤ 1/6`, QED3.tex:7776–7777) and the polymer rate `κ` of eq:rg-contraction-polymer-parameters
(`exists_pow_chargeCeiling_activityNorm_conditions`) such that, for every sufficiently large power
`M` of `L`, all block data `D_c, R_π ≥ 0` with `D_c + 2 R_π ≤ 6 L` and `0 < ε ≤ 1/200`, there is
a charge ceiling `ē > 0` with: for every charge `|q| = e ≤ ē`, cubes of side `s_c = M ℓ₁`, the
source's `a = η_k = 1/ℓ₁`, a fine penalty `b' ≥ b_- = 1 - L⁻¹` (FBM1's `b_k`, QED3.tex:6893–6894),
the reference distances `θ₀, θ₁` above, every `A` within `θ₁` of `A₀` and `A₀`
within `θ₀` of `dν_k` near the enlarged cubes, the four displays of
prop:coarse-local-family-bounds (QED3.tex:7797–7806) hold at the chain's radius `r = M^{α₀}`,
`α₀ = 1/54`, with `b_-` in the printed `C_Γ`, the torus distance `d_Y`, and the polymer display at
the printed `κ' = κ_w + κ₀`, `κ_w = κ + κ₀ + 3` (QED3.tex:7513, 8242). Consumed: `M ≥ L²`,
`M > 4L`, `M ≥ (128 C_C C)²`, `M^{α₀} ≥ 1 + e^{κ̂}` (eq:constants-M), `e ≤ 1`, the printed
`160 L^{1+3ε/2} M e^ε ≤ 1` (eq:nlm-normalization-hypotheses: the phase bound
`|q| Λ θ₁ ≤ 1/(4L) ≤ 1/12`, `abs_mul_frameLength_le`, and `3 M e^ε ≤ 1`,
`six_mul_abs_mul_add_le`) and FBM1's `2 C_V C (1 + 3L) e^ε ≤ 1`,
`128 M^{27α₀} C (144 e^ϑ + 720 b L e^{3ϑL}) e^ε ≤ 1` (`smallConnection_of_uniform`,
`connectionRow_of_uniform`). The second fermion condition `M ≥ 128 C_C C e^{27κ'}` of `M_F` is not
consumed: the polymer premise at `e^{κ'}` follows from the one at `r ≥ e^{κ'}`
(`mul_le_half_of_le_radius`), and the condition itself follows from the consumed ones
(`mul_exp_le_of_sq_le_of_exp_le_rpow`). The proof is `…_of_chargeDistance` at
`|q| θ₀ ℓ₁ ≤ e^ε`, `|q| θ₁ ℓ₁ ≤ 3 e^ε` (`abs_mul_referenceDistance_le`). -/
theorem exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ * L ≤ 1 / 6 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (b' c' : ℝ),
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      sc = M * ℓ₁ →
      a * ℓ₁ = 1 →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      Λ ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      |q| = e →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      Fintype.card s ≤ 4 →
      ∀ {A₀ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ}
        {ν : (Fin 3 → ZMod (L * Kc)) → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ},
      (∀ j x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧
          x' ∈ cubeSites sc (L * Kc) (cubeNeighbours j)) →
        |A₀ (linkEquiv (x, μ)) - (ν j (x + p (Pi.single μ 1)) - ν j x)| ≤ θ₀) →
      ∀ {A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
          cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
          32 * Real.exp 1 * b' * (2 * C) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ (Q : Type) [Fintype Q]
          (fst snd : Q → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)),
        (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) →
        ∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (Matrix.holderQuotient (s := s) fst snd
            (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α)
            (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
              (fst q').1 (snd q').1) *
          weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
          304 * Real.exp 1 * b' * (2 * C) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) s s ℂ).symm
            (weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a
              b' c' (expLinkC q A) (expPhaseC q τ A) t) y y'‖) ≤
          (2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
            128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C)) *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * Real.exp (-(ϑ * torusDist y y'))) ∧
      ∀ Z : Finset (Fin 3 → ZMod (L * Kc)),
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Z : Set (Fin 3 → ZMod (L * Kc)))).Connected → ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) s s ℂ).symm
            (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1
              a b' (expLinkC q A) (expPhaseC q τ A) Z) y y'‖) ≤
          32 * Real.exp 1 * b' ^ 2 * (2 * C) * Real.exp (27 * (κd + decay₀ + 3 + decay₀)) *
            Real.exp (-(ϑ * torusDist y y') - (κd + decay₀ + 3 + decay₀) *
              (EuclideanSpace.torusTreeLength (L * Kc) Z).toReal) := by
  obtain ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_chargeDistance γ w ρ
      hγ hγγ hw hρ hw0 hw3 hρ1 L hL hL1 hb hκpos hα0 hα1
  refine ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, κd, hκ, hLκ, hev.mono fun M hM ↦ ?_⟩
  intro _ Dc Rπ ε hε hε' hDc hRπ hDR
  obtain ⟨ē, hē, hē1, hē'⟩ := hM Dc Rπ ε hε hε' hDc hRπ hDR
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m Γ τ π q a ℓ₁ _ b' c' hsK hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1
    hc' hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hscℓ ha hQPQ ctr Λ hΛ hctr hτd hτr hτb hΛL
    θ₀ θ₁ hd hπ hq hθ₀ℓ hθ₁ℓ hs4 A₀ ν hA₀ A hA
  obtain ⟨hθ₀, hθ₁, hq0, hq1, -, -⟩ := abs_mul_referenceDistance_le he (heē.trans hē1) hε.le
    (Nat.cast_pos.2 (NeZero.pos ℓ₁)) hq hθ₀ℓ hθ₁ℓ
  exact hē' e he heē p β β₁ m Γ τ π q a ℓ₁ b' c' hsK hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1 hc' hdy hfy
    hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hscℓ ha hQPQ hΛ hctr hτd hτr hτb hΛL hd hπ hq hθ₀ hθ₁
    hq0 hq1 hs4 hA₀ hA

open LatticeGauge LatticeGauge.Abelian in
/-- **The local gauges of `G̃_k` near the enlarged parametrix cubes** (QED3.tex 31a47c5
l.7213–7218; the analogue on the total-connection domain of
`IsSplitGaugeRegular.exists_cellReference`): on the torus of side `n N = s_c K`, a cell
connection `A` of `IsLocallyGaugeBounded n N M R t` whose enlargement is at least
`R ≥ (3 s_c / 2 + ℓ + n + 1) / n` blocks has a real part `A₀` with `|A - A₀| ≤ t / n` on every
cell and, for every cube `k`, a real potential `ν_k` with `|A₀ - dν_k| ≤ t / n` on the links based
within `ℓ` of a site of the three cubes around `k`: the hypotheses `hA₀`, `hA` of
`exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_chargeDistance` at
`θ₀ = θ₁ = t / n`. The potential of cube `k` is that of the enlarged cube about the block of its
centre `s_c k + ⌊s_c/2⌋` (`mem_torusBlockBall_cubeCorner`). -/
theorem _root_.LatticeGauge.Abelian.IsLocallyGaugeBounded.exists_cellReference
    {n N M d sc K : ℕ} [NeZero n] [NeZero N] [NeZero K] {R t ℓ : ℝ}
    {A : CubicalCell (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1)) 1 → ℂ}
    (hA : IsLocallyGaugeBounded n N M R t fun l ↦ A (LatticeLink.equivCubicalCell l))
    (hM : 0 < M) (hNK : sc * K = n * N) (hR : (3 * sc / 2 + ℓ + n + 1) / n ≤ R)
    (p : (Fin (d + 1) → ℤ) →+ (Fin (d + 1) → ZMod (n * N)))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) :
    ∃ (A₀ : CubicalCell (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1)) 1 → ℝ)
      (ν : (Fin (d + 1) → ZMod K) → (Fin (d + 1) → ZMod (n * N)) → ℝ),
      (∀ k x μ, (∃ x', torusDist x x' ≤ ℓ ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ t / n) ∧
      ∀ c, ‖A c - A₀ c‖ ≤ t / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := hA
  have hB₀ : ∀ l, B₀ l = ((B₀ l).re : ℂ) := fun l ↦ Complex.ext (by simp) (by simp [hre l])
  choose ν hν using h₀
  refine ⟨fun c ↦ (B₀ (LatticeLink.equivCubicalCell.symm c)).re,
    fun k ↦ ν (torusBlockIndex n N fun σ ↦
      cubeCorner sc (n * N) (k σ) + ((sc / 2 : ℕ) : ZMod (n * N))),
    fun k x μ ⟨x', hxx', hx'⟩ ↦ ?_, fun c ↦ ?_⟩
  · have h := hν _ x (torusBlockBall_subset_enlargedCube hM _
      (mem_torusBlockBall_cubeCorner hNK hx' hxx' hR)) μ (torusBlockBall_subset_enlargedCube hM _
      (add_single_mem_torusBlockBall_cubeCorner hNK hx' hxx' hR μ))
    rw [LatticeGauge.Abelian.gradient_apply, hB₀ ⟨x, μ⟩, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    simp only [LatticeLink.target] at h
    dsimp only
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv, hp, le_div_iff₀ hn, mul_comm]
    exact h
  · have e := congrFun hB (LatticeLink.equivCubicalCell.symm c)
    simp only [Equiv.apply_symm_apply, Pi.add_apply] at e
    rw [e, ← hB₀, add_sub_cancel_left, le_div_iff₀ hn, mul_comm]
    exact hB₁ _

/-- **prop:coarse-local-family-bounds at the ordered constants, on `G̃_k`** (reduction, NOT the
source statement, through the constant only: `a' = 2 C` is the carrier's row constant, not yet
the printed `a' = max(C_5, C_00) Σ_n e^{-γ|n|_∞}` of QED3.tex:7150–7154 at 31a47c5; Divergences
DEF-W111-SCALE (13)). The domain is the source's: every cell connection `A` of `G̃_k`
(QED3.tex:7213–7218: `A = A₀ + A₁`, `A₀` real, `‖A₁‖_∞ < e^{-1+ε}`, and on every `11 M`
enlargement of an `M`-cube `A₀ = B₀ + dλ` with `‖B₀‖_∞ < e^{-1+ε}`), which is the carrier's
`IsLocallyGaugeBounded ℓ₁ (L M K') M (5 M) e^{-1+ε}` on the fine torus with `ℓ₁ = L^k` sites per
unit block (closed bounds; a fine field carries `ℓ₁⁻¹` times the physical field). This is the
domain prop:coarse-local-family-bounds reads (l.7794–7810, through
prop:weakened-polymer-propagators, "For `A ∈ G̃_k`", l.7522–7523). The constants `(ϑ, C, C_V,
C_C, κ)`, the filter in `M`, the charge ceiling `ē` and the four displays are those of the
sub-domain corollary `exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds`: no
smallness condition changes, because the chain consumes the reference distances only through
`|q| θ₀ ℓ₁ ≤ e^ε`, `|q| θ₁ ℓ₁ ≤ 3 e^ε` (`…_of_chargeDistance`), and at the `G̃_k` radius
`θ₀ = θ₁ = e^{-1+ε} / ℓ₁` both products are `e · e^{-1+ε} = e^ε`. The local gauges come from
`IsLocallyGaugeBounded.exists_cellReference`: the `11 M` enlargements contain the links based
within `3 L ℓ₁` of the three cubes around each cube (`3 M / 2 + 3 L + 2 ≤ 5 M` for `M ≥ 2 L`).
Added hypothesis `ℓ₁ = L^k`: forced (QED3.tex:6878, `a = η_k = L^{-k}`; the unit blocks have side
`L^k` fine sites, l.6881–6887). -/
theorem
    exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_isLocallyGaugeBounded
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ * L ≤ 1 / 6 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (b' c' : ℝ),
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      sc = M * ℓ₁ →
      a * ℓ₁ = 1 →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      Λ ≤ 3 * (L * ℓ₁) →
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      |q| = e →
      ℓ₁ = L ^ k →
      Fintype.card s ≤ 4 →
      ∀ {A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ},
      LatticeGauge.Abelian.IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M
        ((5 * M : ℕ) : ℝ) (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
          cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
          32 * Real.exp 1 * b' * (2 * C) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ (Q : Type) [Fintype Q]
          (fst snd : Q → (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3)),
        (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) →
        ∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ‖Matrix.toPiEuclideanCLM (Matrix.holderQuotient (s := s) fst snd
            (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α)
            (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
              (fst q').1 (snd q').1) *
          weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
          304 * Real.exp 1 * b' * (2 * C) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) ∧
      (∀ t : (Fin 3 → ZMod (L * Kc)) → ℂ, (∀ i, ‖t i‖ ≤ (M : ℝ) ^ (1 / 54 : ℝ)) →
        ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) s s ℂ).symm
            (weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a
              b' c' (expLinkC q A) (expPhaseC q τ A) t) y y'‖) ≤
          (2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
            128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C)) *
            ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * Real.exp (-(ϑ * torusDist y y'))) ∧
      ∀ Z : Finset (Fin 3 → ZMod (L * Kc)),
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
          (Z : Set (Fin 3 → ZMod (L * Kc)))).Connected → ∀ y y' : Fin 3 → ZMod (L * (M * K')),
        (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
          ‖(Matrix.comp (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) s s ℂ).symm
            (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1
              a b' (expLinkC q A) (expPhaseC q τ A) Z) y y'‖) ≤
          32 * Real.exp 1 * b' ^ 2 * (2 * C) * Real.exp (27 * (κd + decay₀ + 3 + decay₀)) *
            Real.exp (-(ϑ * torusDist y y') - (κd + decay₀ + 3 + decay₀) *
              (EuclideanSpace.torusTreeLength (L * Kc) Z).toReal) := by
  obtain ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_weakenedFamilies_euclidean_le_printedFamilyBounds_of_chargeDistance γ w ρ
      hγ hγγ hw hρ hw0 hw3 hρ1 L hL hL1 hb hκpos hα0 hα1
  have hbig : ∀ᶠ M in Filter.map (L ^ ·) atTop, 2 * L ≤ M :=
    Filter.eventually_map.2 ((tendsto_pow_atTop_atTop_of_one_lt hL1).eventually_ge_atTop _)
  refine ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, κd, hκ, hLκ,
    (hev.and hbig).mono fun M hMM ↦ ?_⟩
  intro _ Dc Rπ ε hε hε' hDc hRπ hDR
  obtain ⟨ē, hē, -, hē'⟩ := hMM.1 Dc Rπ ε hε hε' hDc hRπ hDR
  have hM2 := hMM.2
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m Γ τ π q a ℓ₁ _ b' c' hsK hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1
    hc' hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hscℓ ha hQPQ ctr Λ hΛ hctr hτd hτr hτb hΛL
    hd hπ hq hℓk hs4 A hG
  subst hℓk
  have hx1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.one_le_cast.2 NeZero.one_le
  have hx0 : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := zero_lt_one.trans_le hx1
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hM2' : 2 * (L : ℝ) ≤ M := by exact_mod_cast hM2
  have hscR : (sc : ℝ) = M * ((L ^ k : ℕ) : ℝ) := by rw [hscℓ, Nat.cast_mul]
  have hR : (3 * (sc : ℝ) / 2 + 3 * ((L : ℝ) * ((L ^ k : ℕ) : ℝ)) + ((L ^ k : ℕ) : ℝ) + 1) /
      ((L ^ k : ℕ) : ℝ) ≤ ((5 * M : ℕ) : ℝ) := by
    rw [div_le_iff₀ hx0, hscR]
    have h1 : 2 * (L : ℝ) * ((L ^ k : ℕ) : ℝ) ≤ M * ((L ^ k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hM2' hx0.le
    have h2 : ((L ^ k : ℕ) : ℝ) ≤ L * ((L ^ k : ℕ) : ℝ) := le_mul_of_one_le_left hx0.le hL1'
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h1, h2, hx1]
  obtain ⟨A₀, ν, hA₀, hA⟩ := hG.exists_cellReference (NeZero.pos M) hsK hR p hp
  have hθ : 0 ≤ e ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ) :=
    div_nonneg (Real.rpow_pos_of_pos he _).le hx0.le
  have hqθ : |q| * (e ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ)) * ((L ^ k : ℕ) : ℝ) = e ^ ε := by
    rw [mul_assoc, div_mul_cancel₀ _ hx0.ne', hq]
    calc e * e ^ (-1 + ε) = e ^ ((1 : ℝ) + (-1 + ε)) := by
          rw [Real.rpow_add he 1 (-1 + ε), Real.rpow_one]
      _ = e ^ ε := by congr 1; ring
  have hqθ3 : |q| * (e ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ)) * ((L ^ k : ℕ) : ℝ) ≤ 3 * e ^ ε := by
    rw [hqθ]
    linarith only [Real.rpow_pos_of_pos he ε]
  exact hē' e he heē p β β₁ m Γ τ π q a (L ^ k) b' c' hsK hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1 hc' hdy hfy
    hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hscℓ ha hQPQ hΛ hctr hτd hτr hτb hΛL hd hπ hq hθ hθ
    hqθ.le hqθ3 hs4 hA₀ hA

end ScaledCorrectionOrdered

section ScaledCorrectionTorusBlocks

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter

/-- **[NL1, prop:rgnl-scaled-correction] at the ordered constants and the torus blocks**
(reduction of the norm clause on `Ball_k^x(4)` and of eq:rgnl-coupling-Lipschitz on
`Ball_k^x(1)`, QED3.tex:12525–12538 at 31a47c5, to the structural data and the scalar mass
extraction): `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` with
the block maps the coarse-graining maps of the torus, `β₁ = ⌊· / L^k⌋`, `π = ⌊· / L⌋` and
`β = π ∘ β₁`. Their alignment, the nesting identities `Π⁰_L Π⁰₁ = Π⁰_L` and
`𝒬♯(ψ) Π_π(1) 𝒬(ψ) = Π_{π∘β₁}(ψ)`, the block-diameter bound at `D_c = 3` and the coarse radius
`R_π = 3 (L - 1)` are discharged (with `3 + 2 · 3 (L - 1) ≤ 6 L`), so the charge ceiling
depends on `b₀, ε` only (uniform in the fine penalty `b' ∈ [1 - L⁻¹, 1]`). The families are at
any frame `τ = τ_f + τ_c ∘ β₁` with
`2 Λ_c ≤ 3 L ℓ₁` (printed conditions; source frame:
`AffineSignedPerm.coarseTransportMap_frame_conditions`). The first clause (the lift values of `F` on
`R̃_k^- × 𝔛_k`) is passed on. The scalar
extraction `hm₀` (RN1 prop:rg-scalar-counterterms at the generators of the first localization) is
a premise here, discharged by `…_le_chamber` (ChamberScaledCorrection). The second clause is the
holomorphy of `E_k^#` on `R̃_k^- × 𝔛_k`, the third and fourth the norm and Lipschitz clauses for
every incoming datum, the last two their instances at NLM1's data with the remainder read at a
translated first connection (all those of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`). Owed: the
remaining structural premises at the concrete QED objects; the remaining clauses of
`E_k^* ∈ K_{k+1}^{x,ℂ}`; real data; `k = 0`; `𝒞 = 0`. -/
theorem exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (b₀ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K']
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K'))))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (b' c' : ℝ) (V V' : Matrix s s ℂ)
          (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      ∀ (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
          (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Fin 3 → ZMod (L * Kc)) {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
          (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'},
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ v d, torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) d) =
        torusBlockIndex L (M * K') v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) →
      M * (L * Kc) = L * (M * K') →
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      b' ≤ 1 →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      ℓ₁ = L ^ k →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x) =
        torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x') → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) y) =
          torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) v.1) →
          ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)},
      (∀ x, cube (torusBlockIndex (L ^ k) (L * (M * K')) x) = cubeIndex sc (L * Kc) x) →
      ∀ {CT : ℝ},
      |q| = e →
      Λ ≤ 3 * (L * ℓ₁) →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      wW ≤ 7 →
      wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (X : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {J : Type*} [Fintype J] [LinearOrder J]
          (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)
            →ₗ[ℂ]
            (J → ℂ)) {w' : J → ℝ},
      0 ≤ w' →
      (∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
          →
      (∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
        (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      sc = M * ℓ₁ →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      ∀ σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ,
      (∀ X v, ‖σ X v‖ = 1) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * Kc)))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous
            (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τf
                (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
                𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m
            Γ τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m'
            E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p (torusBlockIndex (L ^ k) (L * (M *
          K'))) m Γ τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      (∀ (δ : ℝ) (m₁ m₂ : ℂ) (E₁ E₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L
        ^ k * (L * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'))))
        (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L *
        (M * K'))) ×ₗ Fin 2 → ℂ)) (y₁ y₂ : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        0 ≤ δ → δ < 3 → IsAnalyticOn U E₁ → IsAnalyticOn U E₂ →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E₁ ≤ ENNReal.ofReal (3 * e ^ (1 / 4 - 7 * ε)) →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (E₂ - E₁) ≤ ENNReal.ofReal (δ * (3 * e ^ (1 / 4 - 7 *
          ε))) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₁ X) ≤ 8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₂ X - y₁ X) ≤ δ * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε))) →
        (∀ X, y₁ X ≠ 0 → ∃ c, X = {c}) → (∀ X, y₂ X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X ζ, E₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y₁ X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc
          s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) → (∀ X, y₂ X ∈ CliffordAlgebra.even (0 :
          QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))) →
        ‖m₁‖ ≤ 2 * e ^ (3 / 4 - 8 * ε) → ‖m₂ - m₁‖ ≤ δ * (2 * e ^ (3 / 4 - 8 * ε)) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p (torusBlockIndex (L ^ k) (L * (M *
          K'))) m Γ τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m₂ E₂ y₂ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ) - reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p (torusBlockIndex (L ^ k) (L * (M *
          K'))) m Γ τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m₁ E₁ y₁ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3))) ∧
      (∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold
          e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1
          + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M)
          θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
        ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M
        * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ},
        IsAnalyticOn U 𝓔 →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X
          ↦ 𝓔 X 0) c = m₀ • 1) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p (torusBlockIndex (L ^ k) (L * (M *
          K'))) m Γ τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          (mₖ +
            m₀)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L
          * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔 X
          (ζ.1 - c, ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀)
          0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      ∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold e
        ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3
        * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      ∀ (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L
        * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
        ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
        ×ₗ Fin 2 → ℂ)) {m₀₁ m₀₂ : ℂ},
      IsAnalyticOn U 𝓔₁ →
      IsAnalyticOn U 𝓔₂ →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₁ X 0) c = m₀₁ • 1) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₂ X 0) c = m₀₂ • 1) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
        scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p (torusBlockIndex (L ^ k) (L * (M *
        K'))) m Γ τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
        (m₁ +
          m₀₁)
        (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L *
        Kc) x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L
        ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₁ X (ζ.1 - c, ζ.2))
        (localInteraction
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^
        k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M *
        K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ) -
        reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale (fun X ζ ↦
          chamberFluctuationLogarithm γ w ρ p (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τf
          (torusBlockIndex L (M * K')) (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' (m₂ + m₀₂)
            (fun X ζ ↦ remainderFamily
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1) (ordinaryGen (L
          ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M
          * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₂ X (ζ.1 - c, ζ.2))
          (localInteraction (fun x :
          ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L
          * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) +
        (activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (𝓔₁ - 𝓔₂)).toReal /
        e ^ (1 / 4 - 7 * ε))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le γ w ρ hγ hγγ hw
      hρ hw0 hw3 hρ1 L hL hL1 hb hb1 hκpos hα0 hα1 hθ0 hθ1 bE
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    hev.mono fun M hM ↦ ?_⟩
  intro _ b₀ ε hε hε'
  have hL1' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
  obtain ⟨ē, hē, hē'⟩ := hM (Fintype.card (Fin 3)) (Fintype.card (Fin 3) * ((L : ℝ) - 1)) b₀ ε
    hε hε' (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (by simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith)
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  intro k Kc K' sc _ _ p m Γ τ q a ℓ₁ _ _ _ b' c' V V' bT μT hT ν' 𝒳 p₀ _ wW wl _ _ hwW blk
    lblk 𝒴 h𝒴 D' _ _ scale dom' hsK hblk hMK hlblk hp hΓ hΓΓ hb'1 hb'2 hc' hdy hfy hcy hdi hfi hci
    hm0
    hm1 hdvd hodd hN3 hℓ₁ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hΛcL θ₀ θ₁ cube
    hcubeβ
  subst hℓ₁
  exact hē' e he heē p
    (fun x ↦ torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x))
    (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) q a (L ^ k) b' c'
    V V' bT μT hT ν' 𝒳 p₀ wW wl hwW blk lblk h𝒴 scale hsK hblk hMK hlblk hp
    (isTorusBlocks_torusBlockIndex_comp (L ^ k) L (M * K'))
    (isTorusBlocks_torusBlockIndex (L ^ k) (L * (M * K')))
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) (torusBlockIndex L (M * K')))
    hΓ hΓΓ hb'1 hb'2 hc' hdy hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 rfl
    (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits (s := s)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) card_filter_torusBlockIndex_fst_eq
      (torusBlockIndex L (M * K')) ψ)
    hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hΛcL mul_torusDist_torusBlockIndex_le_add_card_mul
    (fun _ _ h ↦ torusDist_le_of_torusBlockIndex_eq h) hcubeβ

end ScaledCorrectionTorusBlocks

end AbelianGauge
