/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldObjects
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeInputsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFrameClosedConditionsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailProbeSets
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelActivityLegBlocks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseBridge
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianTreeLog

/-!
# The stop's free logarithm and field objects at the leaf's data

QED3.tex 31a47c5: inputs of the reference-root frame
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog` that are not
rows of its tail, proved at the leaf's data or at the defined objects of
`ReferenceStopFieldObjects`:

* the free logarithm vanishes at zero and at the zero source
  (`chamberStopFreeLog_zero`, `chamberStopFreeLog_zero_source`), and is analytic on `|t| < t_x^+`
  with `t_x/2 < t_x^+` at the leaf's data
  (`exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData`);
* the closed condition `16 M₁ ≤ 3` below a charge ceiling
  (`exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData`);
* the positions of admissible generators lie in `X^+`
  (`chamberLegPosition_mem_polymerUnitNeighbourhood`);
* the unit-block supports of the cell sources are nonempty on the nonzero-probe branch
  (`unitBlockSupport_nonempty_of_referenceCellForm`).
* the tree logarithm of the stop in the Gaussian form
  (`tsum_connectedTree_gaussianForm_eq_barredRows`, `chamberStopTreeLog_eq_gaussianForm`).

## References

* QED3.tex 31a47c5: l.13338-13342, l.13484-13491, l.17346-17349, l.17963-17964,
  l.18195-18200, l.18210-18215, l.18499-18505, l.18553-18559, l.18792-18800.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian CubicalCell CubicalCochain EuclideanSpace MeasureTheory
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer

/-- **The free logarithm vanishes where the marked field vanishes** (QED3.tex 31a47c5
eq:interacting-one-cell-free-log l.18195-18198), a THEOREM: if `s ĉ = 0`, then
`ℓ_0(s) = ∑_X 𝔓_*(X, 0) + g_D^0 = 0`: the accumulated activities vanish at the zero connection
(l.17963-17964, `accumulatedDeterminant_flow_apply_zero`) and every term of the logarithm series is
the trace of a power of the zero matrix, divided by its index (the term of index `0` is
`tr 1 / 0 = 0`, see `chamberStopFreeLog`). -/
theorem chamberStopFreeLog_eq_zero_of_mul_eq_zero (ρ : ℝ) (L : ℕ) [NeZero L] (m T K k : ℕ)
    (μ : ℝ) (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ) (s : ℂ) (hs : (fun l ↦ s * (ĉ l : ℂ)) = 0) :
    chamberStopFreeLog ρ L m T K k μ q αχ ĉ s = 0 := by
  have hP : ∀ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
      chamberFlowAccumulatedDeterminant ρ L m T K μ q αχ k X 0 = 0 := fun X _ ↦ by
    rw [chamberFlowAccumulatedDeterminant_def]
    exact accumulatedDeterminant_flow_apply_zero L m T K _ k X
  rw [chamberStopFreeLog_def, hs, Finset.sum_eq_zero hP]
  simp only [zero_add, sub_self, Matrix.mul_zero]
  refine (tsum_congr fun i ↦ ?_).trans tsum_zero
  rcases i with _ | i
  · simp
  · simp

/-- **`ℓ_0(0) = 0`** (QED3.tex 31a47c5 eq:interacting-one-cell-free-log l.18195-18198 at
`t = 0`), a THEOREM: the hypothesis `hℓ0` of `norm_stopLog_single_sub_le_of_oneCellLog` at the
frame's free logarithm, for every source. -/
theorem chamberStopFreeLog_zero (ρ : ℝ) (L : ℕ) [NeZero L] (m T K k : ℕ) (μ : ℝ)
    (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ) :
    chamberStopFreeLog ρ L m T K k μ q αχ ĉ 0 = 0 :=
  chamberStopFreeLog_eq_zero_of_mul_eq_zero ρ L m T K k μ q αχ ĉ 0 (funext fun _ ↦ zero_mul _)

/-- **The free logarithm of the zero source is `0`** (QED3.tex 31a47c5
eq:interacting-one-cell-free-log l.18195-18198 at `ĉ = 0`), a THEOREM: it gives the hypothesis
`hℓ₀` (`ℓ₀ 0 s = ℓ₀ 0 0`) of the zero-probe branch `forall_order_referenceRoot_le_of_copy_eq_zero`
at the frame's free logarithm. -/
theorem chamberStopFreeLog_zero_source (ρ : ℝ) (L : ℕ) [NeZero L] (m T K k : ℕ) (μ : ℝ)
    (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (s : ℂ) :
    chamberStopFreeLog ρ L m T K k μ q αχ 0 s = 0 :=
  chamberStopFreeLog_eq_zero_of_mul_eq_zero ρ L m T K k μ q αχ 0 s
    (funext fun _ ↦ by simp)

/-- **The closed condition `16 M₁ ≤ 3` at `M₁ = 3 e_*^{1/4-9ε̄}`** (the one-cell bound of
eq:interacting-one-cell-error QED3.tex 31a47c5 l.18210-18215; the condition is the one of
`norm_stopLog_single_sub_le_of_oneCellLog`, not a printed display), a THEOREM: it holds when
`0 ≤ e_* ≤ (1/16)^{200/41}`, since `1/4 - 9ε̄ = 41/200`. -/
theorem sixteen_mul_three_mul_rpow_le_three {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ (1 / 16) ^ (200 / 41 : ℝ)) :
    16 * (3 * q ^ (1 / 4 - 9 * orderedEpsilon)) ≤ 3 := by
  have he : (1 / 4 - 9 * orderedEpsilon : ℝ) = 41 / 200 := by norm_num [orderedEpsilon]
  have h1 : q ^ (41 / 200 : ℝ) ≤ ((1 / 16) ^ (200 / 41 : ℝ)) ^ (41 / 200 : ℝ) :=
    Real.rpow_le_rpow hq0 hq (by norm_num)
  rw [← Real.rpow_mul (by norm_num)] at h1
  norm_num at h1
  rw [he]
  linarith

/-- **The charge ceiling for `16 M₁ ≤ 3` at the leaf's data** (QED3.tex 31a47c5 l.18210-18215 at
the data of eq:rgfl-physical-scales l.13338-13342), a THEOREM: for `L ≥ 2`, every `m` and every
`m̄ > 0` there is `e₀ > 0` such that for every `0 < e ≤ e₀`, `v_K = -log(e√h)`,
`T_r + 1 = m + i_0`, `K ≥ 3` and `q_i = e^{-v̂_{K-i}}`: `16 · 3 q_j^{1/4-9ε̄} ≤ 3` at every level
`j`. Proof: `exists_chargeCeiling_leafData_regime` (`q_j ≤ e√h`) below
`min e_b (1/16)^{200/41} / √h`, then `sixteen_mul_three_mul_rpow_le_three`. Witness:
`exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData_witness`. -/
theorem exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData {L : ℕ} [NeZero L]
    (hL2 : 2 ≤ L) (m : ℕ) {mbar : ℝ} (hmbar : 0 < mbar) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ (vK : ℝ) (Tr K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → 3 ≤ K →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ j : ℕ, 16 * (3 * q j ^ (1 / 4 - 9 * orderedEpsilon)) ≤ 3 := by
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  have h16 : (0 : ℝ) < (1 / 16) ^ (200 / 41 : ℝ) := by positivity
  refine ⟨min eb ((1 / 16) ^ (200 / 41 : ℝ)) / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ),
    div_pos (lt_min heb h16) hsh, fun e he he₀ vK Tr K hvK hTr hK3 q hq j ↦ ?_⟩
  have hes : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ min eb ((1 / 16) ^ (200 / 41 : ℝ)) :=
    (le_div_iff₀ hsh).1 he₀
  obtain ⟨-, -, -, -, -, -, hexp⟩ := R mbar e vK Tr K hmbar he (hes.trans (min_le_left _ _)) hvK
    hTr hK3
  rw [hq]
  exact sixteen_mul_three_mul_rpow_le_three (Real.exp_pos _).le
    ((hexp _).trans (hes.trans (min_le_right _ _)))

/-- **Every position of a generator admissible for `X` lies in `X^+`** (QED3.tex 31a47c5
l.18553-18559: "every fine index in an activity supported on `X` has its position set in `X^+`"),
a THEOREM at the defined objects: for the fine torus `(ℤ/L^k N')³`, a cast `p` fixing the unit
vectors and every generator `g` of `activityLegs p (L^k M) K X`, both positions
`chamberLegPosition` of `g` lie in `polymerUnitNeighbourhood M K X`. This is the hypothesis
`hsupp` of `referenceTail_geometry_coarseTorus` at `pos = chamberLegPosition`,
`Xp = polymerUnitNeighbourhood` and supports inside `activityLegs`. Proof:
`referenceTail_hsupp_activityLegs` with the block of a site at `siteCast rfl` equal to
`torusCoarse` (`torusBlockIndex_siteCast_rfl_eq_torusCoarse`). Witness:
`chamberLegPosition_mem_polymerUnitNeighbourhood_witness`. -/
theorem chamberLegPosition_mem_polymerUnitNeighbourhood (L : ℕ) [NeZero L] (k : ℕ)
    {N' M K : ℕ} [NeZero N'] {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (X : Finset (Fin 3 → ZMod K)) :
    ∀ g ∈ activityLegs p (L ^ k * M) K X, ∀ o,
      chamberLegPosition L k N' rfl (L ^ k * M) (ofLex g).1 o ∈
        polymerUnitNeighbourhood M K X := by
  classical
  intro g hg o
  have hc := torusBlockIndex_siteCast_rfl_eq_torusCoarse (ι := Fin 3) (L ^ k) N'
  refine referenceTail_hsupp_activityLegs (s := Fin 2 ⊕ Fin 2) hp (polymerUnitNeighbourhood M K)
    (fun _ ↦ rfl) (fun X' ↦ univ.filter fun g' ↦ g' ∈ activityLegs p (L ^ k * M) K X')
    (fun _ _ hg' ↦ (mem_filter.1 hg').2)
    (fun g' o' ↦ chamberLegPosition L k N' rfl (L ^ k * M) (ofLex g').1 o') (fun g' o' ↦ ?_) X g
    (mem_filter.2 ⟨mem_univ _, hg⟩) o
  rcases hg' : (ofLex g').1 with ⟨x, σ⟩ | ⟨r, σ⟩
  · refine ⟨x, Or.inl ⟨σ, rfl⟩, ?_⟩
    simp only [chamberLegPosition, Sum.elim_inl]
    exact congrFun hc x.1
  · by_cases hd : ZMod.torusSupDist r.1.1.1 r.1.2.1 ≤ L ^ k
    · refine ⟨r.1.1, Or.inr ⟨r, σ, rfl, Or.inl rfl⟩, ?_⟩
      simp only [chamberLegPosition, Sum.elim_inr, ite_eq_left hd]
      exact congrFun hc _
    · by_cases ho : o' = 0
      · refine ⟨r.1.1, Or.inr ⟨r, σ, rfl, Or.inl rfl⟩, ?_⟩
        simp only [chamberLegPosition, Sum.elim_inr, ite_eq_right hd, ite_eq_left ho]
        exact congrFun hc _
      · refine ⟨r.1.2, Or.inr ⟨r, σ, rfl, Or.inr rfl⟩, ?_⟩
        simp only [chamberLegPosition, Sum.elim_inr, ite_eq_right hd, ite_eq_right ho]
        exact congrFun hc _

/-- WEAKER THAN THE PRINT, said first: the first conjunct of
`exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_and_freeRatio_eq_exp` (the identity
`N_0 = e^{ℓ_0}` is not restated), whose closed premises are discharged here at the leaf's data.
**`ℓ_0` is analytic on the disc `|t| < t_x^+` at the leaf's data, for every cell, and
`t_x/2 < t_x^+`** (QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log
l.18195-18200, at the data of eq:rgfl-physical-scales l.13338-13342 and eq:rgfl-reference-stop
l.13484-13491), a THEOREM: no premise is another statement's conclusion. Data and order as
`exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData`, at the
source `ĉ` of any cell `c`, with `h = L^{⌊log_L m̄⁻¹⌋}` and `C_β = 2√h (1 + h + 3h²) B`:
`ℓ_0 = chamberStopFreeLog` at the stop is analytic on the disc of radius
`t_x^+ = e_*^{3ε̄}/(√h C_β)`, and `t_x/2 < t_x^+` for `t_x = e_*^{3ε̄}/(1 + √h C_β)`. These are the
hypotheses on `ℓ` of `stopLog_regularity_of_eq_add_sub` (at `ρ_ℓ = t_x^+`) and, with
`chamberStopFreeLog_zero`, of `norm_stopLog_single_sub_le_of_oneCellLog`. The premises are those
of the leaf-data statements, met together by `exists_leafData_probeBall_witness`. Proof: as
`exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData`, from
`exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_and_freeRatio_eq_exp`. -/
theorem exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {L : ℕ} [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) :
    ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (vK : ℝ) (Tr N K ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
    ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
    ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
    ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (r B : ℝ), 0 ≤ r → 0 < B →
      (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
    ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
    ∀ (c : Fin 3 → ℕ) (ĉ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ),
      (∀ l, ĉ l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
          (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
            (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β c) (LatticeLink.equivCubicalCell l)) →
    ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
    AnalyticOnNhd ℂ (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ)
        (Metric.ball (0 : ℂ) (q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ))) ∧
      q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) / 2 <
        q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ) := by
  have hL5 : 5 ≤ L := by omega
  have hL1 : 1 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  obtain ⟨a', -, ē₀, hē₀, 𝒮, -, M₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_and_freeRatio_eq_exp hρ hρ1 L hL hL5
      (ε := orderedEpsilon) (by norm_num [orderedEpsilon]) (by norm_num [orderedEpsilon])
      (αh := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [eventually_dvd_pow_and_odd_div_and_lt_pow_and_le hL hL5
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2) M₀] with m hm
  intro mbar hmbar hmbar1
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  obtain ⟨es, hes, S⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL1
    (by norm_num [orderedEpsilon] : (0 : ℝ) < orderedEpsilon) (by norm_num [orderedEpsilon])
    𝒮 0 0 0 0 le_rfl le_rfl le_rfl hh m (r := 2) (p₀ := 2) (by norm_num) le_rfl
  refine ⟨min (min (eb / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) es)
    (ē₀ / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)),
    lt_min (lt_min (div_pos heb hsh) hes) (div_pos hē₀ hsh), ?_⟩
  intro e he he₀ vK Tr N K ℓ _ hvK hTr hℓ hKN hK3 k₀ hk₀ q hq αχ hαχ β z r B hr hB hβ hsupp hβ1
    hβ2 x hx c ĉ hĉ h Cβ hhd hCβ
  subst hhd hCβ
  have heb' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ eb :=
    (le_div_iff₀ hsh).1 ((he₀.trans (min_le_left _ _)).trans (min_le_left _ _))
  have hē' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ ē₀ :=
    (le_div_iff₀ hsh).1 (he₀.trans (min_le_right _ _))
  obtain ⟨hv15, hscale, h31, hT0, hsK, -, hexp⟩ := R mbar e vK Tr K hmbar he heb' hvK hTr hK3
  have hLN : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hL0.ne')]
  have hη : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ K : ℕ) : ℝ) =
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hKN]
    simp only [Nat.cast_pow]
    rw [pow_add, ← mul_assoc, hLN, one_mul]
  obtain ⟨-, ha, hcharge, hcharge1, -, hf3, -, -⟩ :=
    S e he ((he₀.trans (min_le_left _ _)).trans (min_le_right _ _)) vK hvK Tr K hTr hK3 mbar _
      hmbar hη
  have hvK0 : 0 < vK := by linarith
  have hvK1 : 1 ≤ vK := by linarith
  obtain ⟨-, hkK, hlev, -⟩ :=
    chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK
  obtain ⟨-, -, -, ⟨hKs, hN, -⟩, -⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  rw [← hk₀] at ha hcharge hcharge1 hf3 hkK hlev hKs hN
  have hd1 : L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) =
      L * (ℓ * L ^ N) := by
    rw [hN, ← pow_add, ← mul_assoc, hℓ, ← pow_add]
    congr 1
    omega
  have hqk : q (k₀ + 1) ≤ ē₀ := by
    rw [hq]
    exact (hexp _).trans hē'
  obtain ⟨hq1, hq2, hq3, hq4, -⟩ := levelData_of_eq_exp_neg_depthLogCharge hq hαχ hkK hqk
  have hqk1 : q (k₀ + 1) ≤ 1 := by
    rw [hq]
    exact hcharge1
  have he4 : q (k₀ + 1) = e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) := by
    rw [hq]
    exact hcharge
  have hηk : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rcases ha with h5 | h5 <;> rw [h5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have hf3' : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)) *
      (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * orderedEpsilon) ≤ 1 / 2 := by
    rw [hq]
    exact hf3
  have hμ : 0 < (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K :=
    mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  obtain ⟨hA, -⟩ := H m Tr K (k₀ + 1) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
    (Nat.le_add_left 1 k₀) hlev mbar hmbar q αχ hq1 hq2 hq3 hq4 β z ((L : ℝ) ^ (-(N : ℤ))) r B
    (zpow_pos hL0 _) (zpow_le_one_of_nonpos₀ hL1r (by simp)) hr hB hβ hsupp hβ1 hβ2 (ℓ * L ^ N)
    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) c hd1 hx _ e he hqk1 he4 hηk ĉ hĉ
    ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hμ le_rfl hf3'
  refine ⟨hA, ?_⟩
  have hb : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
      (2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
        (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
          3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B) := by positivity
  have ha0 : 0 < q (k₀ + 1) ^ (3 * orderedEpsilon) :=
    Real.rpow_pos_of_pos (by rw [hq]; exact Real.exp_pos _) _
  calc _ < q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
          (2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
            (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
              3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B)) :=
        half_lt_self (div_pos ha0 (by linarith))
    _ < _ := div_lt_div_of_pos_left ha0 hb (by linarith)

/-- **The unit-block supports of the cell sources are nonempty once one source is nonzero**
(QED3.tex 31a47c5 l.17346-17349 for `P_c`), a THEOREM at the defined object:
`referenceTail_probeSets_nonempty_admittedPlacement` at `Qz = unitBlockSupport`, for every cell.
This is the nonempty `P_c` of the nonzero-probe branch;
the zero-probe branch is `forall_order_referenceRoot_le_of_copy_eq_zero`. Witness:
`unitBlockSupport_nonempty_of_referenceCellForm_witness`. -/
theorem unitBlockSupport_nonempty_of_referenceCellForm (L m T K k : ℕ) [NeZero L] {η e : ℝ}
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {p : ℕ} {v : ProbeSpace}
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (hne : ∃ c₀, ĉ c₀ ≠ 0) (c : Fin 3 → ℕ) :
    (unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (ĉ c)).Nonempty :=
  referenceTail_probeSets_nonempty_admittedPlacement L m T K k ĉ hĉ hne (F := {c})
    (Set.univ : Set Unit)
    (fun _ c' ↦ unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (ĉ c'))
    (fun _ _ ↦ rfl) () trivial ⟨c, Finset.mem_singleton_self c⟩

/-- **Witness at non-constant data** for `unitBlockSupport_nonempty_of_referenceCellForm`: the
probe, placement and cells of `referenceTail_probeSets_admittedPlacement_witness` at `e = 1` give
a nonzero source and nonempty unit-block supports at every cell. -/
theorem unitBlockSupport_nonempty_of_referenceCellForm_witness {L : ℕ} [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (k : ℕ) :
    ∃ (m T K p : ℕ) (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (v : ProbeSpace)
      (c₀ : Fin 3 → ℕ),
      (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) ↦
        (1 : ℝ)⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β c₀) (LatticeLink.equivCubicalCell l)) ≠ 0 ∧
      ∀ c, (unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
        (fun l ↦ (1 : ℝ)⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))).Nonempty := by
  obtain ⟨m, T, K, p, η, r, β, z, v, F, -, -, -, -, -, -, -, ⟨c, hc, -⟩, hne⟩ :=
    referenceTail_probeSets_admittedPlacement_witness hL hL5 k
  exact ⟨m, T, K, p, η, β, v, c, hne c hc, fun c' ↦
    unitBlockSupport_nonempty_of_referenceCellForm L m T K k (fun c l ↦ (1 : ℝ)⁻¹ *
      (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) (fun _ _ ↦ rfl)
      ⟨c, hne c hc⟩ c'⟩

/-- **Witness at non-constant data** for `chamberLegPosition_mem_polymerUnitNeighbourhood`: on
the fine torus `(ℤ/8)³` with blocks of side `2` and cubes of `2` unit sites, at every fine site
`x`, the cast fixes the unit vectors, the ordinary leg at `x` is admissible for the polymer of the
cube of `x`, and both of its positions lie in that polymer's `X^+`. -/
theorem chamberLegPosition_mem_polymerUnitNeighbourhood_witness (x : Fin 3 → ZMod (2 * 4)) :
    (∀ μ, (Int.castAddHom (ZMod (2 ^ 1 * 4))).compLeft (Fin 3) (Pi.single μ 1) =
      Pi.single μ 1) ∧
    (toLex (Sum.inl ((x, 1), Sum.inl 0), 0) :
        ActivityLeg (2 ^ 1 * 4) (2 ^ 1 * 2) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ∈
      activityLegs ((Int.castAddHom (ZMod (2 ^ 1 * 4))).compLeft (Fin 3)) (2 ^ 1 * 2) 2
        {cubeIndex (2 * 2) 2 x} ∧
    ∀ o, chamberLegPosition 2 1 4 rfl (2 ^ 1 * 2) (Sum.inl ((x, 1), Sum.inl 0)) o ∈
      polymerUnitNeighbourhood 2 2 {cubeIndex (2 * 2) 2 x} := by
  have hp : ∀ μ, (Int.castAddHom (ZMod (2 ^ 1 * 4))).compLeft (Fin 3) (Pi.single μ 1) =
      Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  obtain ⟨h1, -⟩ := referenceTail_hsupp_activityLegs_witness x
  simp only [Finset.mem_filter] at h1
  exact ⟨hp, h1.2, fun o ↦ chamberLegPosition_mem_polymerUnitNeighbourhood 2 1 hp _ _ h1.2 o⟩

/-- **Witness at non-constant data** for
`exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData`: below the ceiling, the leaf datum of
`exists_leafData_probeBall_witness` (charge, `v_K`, reference side, `K ≥ 3`) meets every premise
and the bound holds at its charges. -/
theorem exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData_witness {L : ℕ} [NeZero L]
    (hL13 : 13 ≤ L) {m : ℕ} (hm : 2 ≤ m) {mbar : ℝ} (hmbar : 0 < mbar) :
    ∃ (e vK : ℝ) (Tr K : ℕ), 0 < e ∧
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) ∧
      Tr + 1 = m + depthSizeExp L 2 vK 0 ∧ 3 ≤ K ∧ ∀ j : ℕ,
        16 * (3 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 9 * orderedEpsilon)) ≤ 3 := by
  obtain ⟨e₀, he₀, H⟩ :=
    exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData (by omega : 2 ≤ L) m hmbar
  obtain ⟨-, -, -, -, -, -, -, -, e, vK, Tr, N, K, ℓ, k₀, x, he, hee, hvK, hTr, -, -, hK3, -, -⟩ :=
    exists_leafData_probeBall_witness hL13 hm hmbar he₀
  exact ⟨e, vK, Tr, K, he, hvK, hTr, hK3, H e he hee vK Tr K hvK hTr hK3 _ (fun _ ↦ rfl)⟩

/-- **The tree logarithm in the Gaussian form is the
tree logarithm in the barred-row form** (QED3.tex 31a47c5 eq:interacting-tree-interaction
l.18499-18505, prop:interacting-tree-log l.18792-18800), a THEOREM at abstract data: for matrices
`G`, `D₁`, `D₀`, a linear map `H`, activities `E` on polymers `𝒳` and the barred rows `K_c` of
`D₁ - D₀`, the series `V_0 + ∑_n T_{n+1}(V_+, …)/(n+1)!` with
`V_+ = -⟨Ψ̄, (D₁ - D₀) Ψ⟩ + ∑_X H(E_X) - V_0` (`gaussianForm M = -ψ̄ M ψ`) written through
`gaussianForm (D₁ - D₀)` and
`V_0 = algebraMapInv (∑_X H(E_X))` equals the same series written through `-∑ K_c(j, j') ψ_j ψ_j'`
and `V_0 = ∑_X algebraMapInv E_X`. Proof: `gaussianForm_eq_neg_sum_barredRows` and
`algebraMapInv_map`. -/
theorem tsum_connectedTree_gaussianForm_eq_barredRows {κ P Mg : Type*} [Fintype κ]
    [LinearOrder κ] [AddCommGroup Mg] [Module ℂ Mg] (G D₁ D₀ : Matrix κ κ ℂ)
    (H : Mg →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)) (𝒳 : Finset P) (E : P → ExteriorAlgebra ℂ Mg)
    (Kc : κ ×ₗ Fin 2 → κ ×ₗ Fin 2 → ℂ)
    (hK : ∀ j j', Kc j j' = if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (D₁ - D₀) (ofLex j).1 (ofLex j').1 else 0) :
    ExteriorAlgebra.algebraMapInv (∑ X ∈ 𝒳, ExteriorAlgebra.map H (E X)) +
        ∑' n, ExteriorAlgebra.connectedTree (n := n + 1) G (fun s ↦ s.equivFin.symm)
          (fun _ ↦ ExteriorAlgebra.gaussianForm (D₁ - D₀) +
            ∑ X ∈ 𝒳, ExteriorAlgebra.map H (E X) -
            algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
              (ExteriorAlgebra.algebraMapInv (∑ X ∈ 𝒳, ExteriorAlgebra.map H (E X)))) /
          ((n + 1).factorial : ℂ) =
      ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X) +
        ∑' n, ExteriorAlgebra.connectedTree (n := n + 1) G (fun s ↦ s.equivFin.symm)
          (fun _ ↦ -(∑ j, ∑ j', Kc j j' •
              (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (κ ×ₗ Fin 2) j) *
                ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (κ ×ₗ Fin 2) j'))) +
            ∑ X ∈ 𝒳, ExteriorAlgebra.map H (E X) -
            algebraMap ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
              (∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X))) /
          ((n + 1).factorial : ℂ) := by
  classical
  have hA : ExteriorAlgebra.algebraMapInv (∑ X ∈ 𝒳, ExteriorAlgebra.map H (E X)) =
      ∑ X ∈ 𝒳, ExteriorAlgebra.algebraMapInv (E X) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun X _ ↦ ExteriorAlgebra.algebraMapInv_map H (E X)
  have hG : ExteriorAlgebra.gaussianForm (D₁ - D₀) = -(∑ j, ∑ j', Kc j j' •
      (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (κ ×ₗ Fin 2) j) *
        ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (κ ×ₗ Fin 2) j'))) := by
    rw [ExteriorAlgebra.gaussianForm_eq_neg_sum_barredRows]
    simp only [hK]
  rw [hA, hG]

/-- **The tree logarithm of the stop in the Gaussian form**
(QED3.tex 31a47c5 eq:interacting-tree-interaction l.18499-18505, prop:interacting-tree-log
l.18792-18800), a THEOREM: `chamberStopTreeLog` equals the series whose `V_+` is
`gaussianForm (D_*(𝒜 + 𝒞(t) + A_χ) - D_*(𝒜 + A_χ)) + I(t) - V_0` with the evaluated interaction
`I(t) = ∑_X H_*^#(E_X)` and `V_0` its scalar part: the form of the tree representation
`eq_add_treeLog_sub_of_chamberTerminalDensity` once `I(t)` is identified with the step interaction
(`chamberStepInteraction_eq_sum_map_localInteraction`). Proof:
`tsum_connectedTree_gaussianForm_eq_barredRows` at `chamberStopKernelDiff` (by its definition). -/
theorem chamberStopTreeLog_eq_gaussianForm
    (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) {Pg : Type*} (𝒳 : Finset Pg)
    (E : Pg → (σ → ℂ) → ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (t : σ → ℂ) :
    chamberStopTreeLog ρ L k N' hT μ q α αχ sc ĉ cθ x 𝒳 E t =
      ExteriorAlgebra.algebraMapInv (∑ X ∈ 𝒳, ExteriorAlgebra.map
          (chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t) (E X t)) +
        ∑' n, ExteriorAlgebra.connectedTree (n := n + 1)
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                  chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                  chamberSeamField T αχ)))⁻¹ (fun s ↦ s.equivFin.symm)
          (fun _ ↦ ExteriorAlgebra.gaussianForm
            ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
                (chamberSitePhase L k q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))) -
              (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    chamberSeamField T αχ))
                (chamberSitePhase L k q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    chamberSeamField T αχ)))) +
            ∑ X ∈ 𝒳, ExteriorAlgebra.map (chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t)
              (E X t) -
            algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
              (ExteriorAlgebra.algebraMapInv (∑ X ∈ 𝒳, ExteriorAlgebra.map
                (chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t) (E X t)))) /
          ((n + 1).factorial : ℂ) :=
  (tsum_connectedTree_gaussianForm_eq_barredRows _ _ _ _ 𝒳 (fun X ↦ E X t)
    (fun j j' ↦ chamberStopKernelDiff ρ L k N' hT μ q αχ ĉ cθ x t j j') fun _ _ ↦ rfl).symm

end AbelianGauge

/-- info: 'AbelianGauge.chamberStopFreeLog_eq_zero_of_mul_eq_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopFreeLog_eq_zero_of_mul_eq_zero

/-- info: 'AbelianGauge.chamberStopFreeLog_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopFreeLog_zero

/-- info: 'AbelianGauge.chamberStopFreeLog_zero_source'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopFreeLog_zero_source

/-- info: 'AbelianGauge.sixteen_mul_three_mul_rpow_le_three'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sixteen_mul_three_mul_rpow_le_three

/-- info: 'AbelianGauge.exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData

/-- info: 'AbelianGauge.chamberLegPosition_mem_polymerUnitNeighbourhood'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberLegPosition_mem_polymerUnitNeighbourhood

/-- info: 'AbelianGauge.exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData

/-- info: 'AbelianGauge.unitBlockSupport_nonempty_of_referenceCellForm'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.unitBlockSupport_nonempty_of_referenceCellForm

/-- info: 'AbelianGauge.unitBlockSupport_nonempty_of_referenceCellForm_witness'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.unitBlockSupport_nonempty_of_referenceCellForm_witness

/-- info: 'AbelianGauge.chamberLegPosition_mem_polymerUnitNeighbourhood_witness'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberLegPosition_mem_polymerUnitNeighbourhood_witness

/-- info: 'AbelianGauge.exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData_witness'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData_witness

/-- info: 'AbelianGauge.tsum_connectedTree_gaussianForm_eq_barredRows'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.tsum_connectedTree_gaussianForm_eq_barredRows

/-- info: 'AbelianGauge.chamberStopTreeLog_eq_gaussianForm'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopTreeLog_eq_gaussianForm
