/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopDeterminantMarksAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeComplexMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeFlowMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityTerminalMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceCompensatedMGFCellBox

/-!
# The determinant part and the step interaction of the stop at the leaf's data

QED3.tex 31a47c5: inputs of the reference-root frame
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog` that are not
rows of its tail, proved at the leaf's data or at the defined objects of
`ReferenceStopFieldObjects`:

* the copies of distinct cells never share a link, so the absolute mark sum of the cell sources
  is bounded by one copy's sup bound (`sum_mul_abs_periodizedSource_referenceCellForm_le`);
* the polymer sum of the accumulated determinant vanishes at the zero mark
  (`sum_accumulatedDeterminant_flow_sum_mark_zero`) and is analytic in the marks of all cells on
  the polydisc of radius `t_x^+` at the leaf's data
  (`exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData`);
* the evaluated interaction at the marked field is the sum of the substituted absorbed activities
  (`chamberStepInteraction_eq_sum_map_chamberStopLegMap`), so the tree logarithm of the stop is the
  tree logarithm in the step-interaction form (`chamberStopTreeLog_eq_stepInteraction`,
  `chamberStopTreeLog_connectedPolymers_eq_stepInteraction`).

## References

* QED3.tex 31a47c5: l.13338-13342, l.13484-13491, l.17242-17255, l.17963-17969, l.18465-18470,
  l.18499-18505, l.18792-18800, l.18991-18995.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian CubicalCell CubicalCochain EuclideanSpace MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer

/-- **The absolute mark sum of the cell sources is bounded by one copy's sup bound** (QED3.tex
31a47c5 l.17242-17255: each evaluation involves at most one copy, so
`N ∑_c |ĉ_c(l)| ≤ C_β / e`), a THEOREM: for a smooth two-form `β` supported in `‖y - z‖ ≤ r`
with first and second partials bounded by `B > 0`, cells of side `p η / 2` on `(ℤ/n)³`,
`n = L p`, an admitted placement `v`, a finite set `F` of cells of `{0, …, 2L - 1}³` and the cell
sources `ĉ_c = e⁻¹ N^{-1/2} S_c`: at every link, `∑_{c ∈ F} N |ĉ_c(l)| ≤ C_β / e` with
`C_β = 2 √h (1 + h + 3h²) B`. This is the hypothesis of
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark` on the marks. Proof:
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm` at the unit marks `t_c = ±1` with
the sign of `ĉ_c(l)`. -/
theorem sum_mul_abs_periodizedSource_referenceCellForm_le {n N L p : ℕ} (hnp : n = L * p)
    {η e B r h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hN : 0 < N) (hB : 0 < B)
    (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν))
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * N ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l))
    (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)) :
    ∑ c ∈ F, (N : ℝ) * |ĉ c l| ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := by
  classical
  obtain ⟨t, ht_def⟩ : ∃ t : (Fin 3 → ℕ) → ℂ, t = fun c ↦ if 0 ≤ ĉ c l then 1 else -1 :=
    ⟨_, rfl⟩
  have ht : ∀ c ∈ F, ‖t c‖ ≤ 1 := fun c _ ↦ by
    by_cases h0 : 0 ≤ ĉ c l <;> simp [ht_def, h0]
  have H := (stopClauses_norm_sum_mul_periodizedSource_referenceCellForm hnp hη hη1 he hN hB hr
    zero_le_one hβ hβz hB₁ hB₂ hah v hadm F hF t ht
    (fun l' ↦ ∑ c ∈ F, t c * ((ĉ c l' : ℝ) : ℂ))
    fun l' ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hĉ]).2 l
  have key : ∑ c ∈ F, t c * ((ĉ c l : ℝ) : ℂ) = ((∑ c ∈ F, |ĉ c l| : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h0 : 0 ≤ ĉ c l
    · rw [abs_of_nonneg h0]
      simp [ht_def, h0]
    · rw [abs_of_neg (not_le.1 h0)]
      simp [ht_def, h0]
  have H' : (N : ℝ) * ‖∑ c ∈ F, t c * ((ĉ c l : ℝ) : ℂ)‖ ≤
      1 * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) := H
  rw [key, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun c _ ↦ abs_nonneg _),
    one_mul, Finset.mul_sum] at H'
  exact H'

/-- **The polymer sum of the accumulated determinant vanishes at the zero mark** (QED3.tex
31a47c5 l.17963-17964), a THEOREM: at the marked field `∑_u 0 · ĉ_u = 0` every accumulated
activity of the flow vanishes (`accumulatedDeterminant_flow_apply_zero`). This is the hypothesis
`D(0) = 0` of `stopLog_regularity_of_eq_add_sub` at the frame's `D`. -/
theorem sum_accumulatedDeterminant_flow_sum_mark_zero (ρ : ℝ) (L : ℕ) [NeZero L]
    (m T K k : ℕ) (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*}
    [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
      chamberFlowSide L m T K k)))) (Fin 3) → ℝ) :
    ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
        (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
          (ej j) (αχ j))
        k X (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) = 0 := by
  have h0 : (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) = 0 := funext fun l ↦ by simp
  rw [h0]
  exact Finset.sum_eq_zero fun X _ ↦ accumulatedDeterminant_flow_apply_zero L m T K _ k X

/-- WEAKER THAN THE PRINT, said first: as
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark` (real characters; the
existential ceiling), on the polydisc of radius `t_x^+` (the print's mark polydisc of
l.17920-17928 is not computed here).
**The determinant part of the stop is analytic in the marks of all cells on `|t|_∞ < t_x^+` at
the leaf's data** (QED3.tex 31a47c5 l.17963-17969 at the marked field `𝒞(t) = ∑_c t_c ĉ_c` of
l.18991-18995, at the data of eq:rgfl-physical-scales l.13338-13342 and eq:rgfl-reference-stop
l.13484-13491), a THEOREM: no premise is another statement's conclusion. Data and order as
`exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData`, with the cell sources `ĉ_c` of
every cell and a set `F` of cells of `{0, …, 2L - 1}³` in the place of one source:
`t ↦ ∑_{X ∈ 𝒫_k} 𝔓_k(X, ∑_{c ∈ F} t_c ĉ_c)` at the stop `k = k_*`, the fine mass
`μ̂_K = depthMass L m̄ K` and the charges `q_j` is analytic on the polydisc of radius
`t_x^+ = e_*^{3ε̄}/(√h C_β)`. With `sum_accumulatedDeterminant_flow_sum_mark_zero` and
`t_x/2 < t_x^+` (`exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData`) these are the
hypotheses on `D` of `stopLog_regularity_of_eq_add_sub` (at `ρ_D = t_x^+`). The premises are
those of `exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData`, met together by
`exists_leafData_probeBall_witness`, and the cell bound, met by the full box
(`exists_equiv_referenceCellBox`). Proof:
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark` at `ε = ε̄` with the
radii `rad_j = q_j^{-1+ε̄}` (decreasing, since `q_{j+1} = L^{1/2} q_j`), and
`t_x^+ ∑_c L^k |ĉ_c| ≤ e_*^{3ε̄}/(√h e) ≤ e_*^{3ε̄ - 1} ≤ e_*^{-1+ε̄}` from
`sum_mul_abs_periodizedSource_referenceCellForm_le` and `e_* = e √(η L^k) ≤ e √h ≤ 1`. -/
theorem exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData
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
    ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
    ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
          (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
            (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β c) (LatticeLink.equivCubicalCell l)) →
    ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
    AnalyticOnNhd ℂ (fun t : ↥F → ℂ ↦
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
          (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K j) j
            (depthMass L mbar K) (q j) (αχ j))
          (k₀ + 1) X (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ)))
      (Set.univ.pi fun _ : ↥F ↦
        Metric.ball (0 : ℂ) (q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ))) := by
  have hL5 : 5 ≤ L := by omega
  have hL1 : 1 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hε : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  obtain ⟨a', -, ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_sum_mark hρ hρ1 L hL hL5 hε
      (αh := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [eventually_dvd_pow_and_odd_div_and_lt_pow_and_le hL hL5
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2) 0] with m hm
  intro mbar hmbar hmbar1
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  obtain ⟨es, hes, S⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL1 hε
    (by norm_num [orderedEpsilon]) 1 0 0 0 0 le_rfl le_rfl le_rfl hh m (r := 2) (p₀ := 2)
    (by norm_num) le_rfl
  refine ⟨min (min (eb / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) es)
    (ē₀ / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)),
    lt_min (lt_min (div_pos heb hsh) hes) (div_pos hē₀ hsh), ?_⟩
  intro e he he₀ vK Tr N K ℓ _ hvK hTr hℓ hKN hK3 k₀ hk₀ q hq αχ hαχ β z r B hr hB hβ hsupp hβ1
    hβ2 x hx F hF ĉ hĉ h Cβ hhd hCβ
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
  obtain ⟨-, ha, hcharge, hcharge1, -, -, -, -⟩ :=
    S e he ((he₀.trans (min_le_left _ _)).trans (min_le_right _ _)) vK hvK Tr K hTr hK3 mbar _
      hmbar hη
  have hvK0 : 0 < vK := by linarith
  have hvK1 : 1 ≤ vK := by linarith
  obtain ⟨-, hkK, hlev, -⟩ :=
    chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK
  obtain ⟨-, -, -, ⟨hKs, hN, -⟩, -⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  rw [← hk₀] at ha hcharge hcharge1 hkK hlev hKs hN
  have hd1 : L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) =
      L * (ℓ * L ^ N) := by
    rw [hN, ← pow_add, ← mul_assoc, hℓ, ← pow_add]
    congr 1
    omega
  have hqk : q (k₀ + 1) ≤ ē₀ := by
    rw [hq]
    exact (hexp _).trans hē'
  obtain ⟨hq1, hq2, -, hq4, -⟩ := levelData_of_eq_exp_neg_depthLogCharge hq hαχ hkK hqk
  have hqk1 : q (k₀ + 1) ≤ 1 := by
    rw [hq]
    exact hcharge1
  have he4 : q (k₀ + 1) = e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) := by
    rw [hq]
    exact hcharge
  have hηk : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rw [hhd]
    rcases ha with h5 | h5 <;> rw [h5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have hq0 : 0 < q (k₀ + 1) := by
    rw [hq]
    exact Real.exp_pos _
  have hh0 : 0 < h := hhd ▸ hh
  have hshh : 0 < √h := Real.sqrt_pos.2 hh0
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    positivity
  have hsum : ∀ l, ∑ c ∈ F, ((L ^ (k₀ + 1) : ℕ) : ℝ) * |ĉ c l| ≤ Cβ / e := fun l ↦ by
    rw [hCβ]
    exact sum_mul_abs_periodizedSource_referenceCellForm_le hd1 (zpow_pos hL0 _)
      (zpow_le_one_of_nonpos₀ hL1r (by simp)) he (pow_pos (by omega) _) hB hr hβ hsupp hβ1 hβ2
      hηk _ hx F hF ĉ hĉ l
  have hqe : q (k₀ + 1) ≤ √h * e := by
    rw [he4, mul_comm (√h)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hηk) he.le
  have ha0 : 0 ≤ q (k₀ + 1) ^ (3 * orderedEpsilon) := (Real.rpow_pos_of_pos hq0 _).le
  have hρx : ∀ l, q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ) *
      ∑ u : ↥F, ((L ^ (k₀ + 1) : ℕ) : ℝ) * |ĉ ↑u l| ≤ q (k₀ + 1) ^ (-1 + orderedEpsilon) :=
    fun l ↦ by
      rw [Finset.sum_coe_sort F (fun c ↦ ((L ^ (k₀ + 1) : ℕ) : ℝ) * |ĉ c l|)]
      calc _ ≤ q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ) * (Cβ / e) :=
            mul_le_mul_of_nonneg_left (hsum l) (div_nonneg ha0 (by positivity))
        _ = q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * e) := by
            field_simp
        _ ≤ q (k₀ + 1) ^ (3 * orderedEpsilon) / q (k₀ + 1) :=
            div_le_div_of_nonneg_left ha0 hq0 hqe
        _ = q (k₀ + 1) ^ (3 * orderedEpsilon - 1) := by
            rw [Real.rpow_sub hq0, Real.rpow_one]
        _ ≤ q (k₀ + 1) ^ (-1 + orderedEpsilon) :=
            Real.rpow_le_rpow_of_exponent_ge hq0 hqk1 (by norm_num [orderedEpsilon])
  have hd : ∀ j < k₀ + 1, 0 ≤ (fun _ : ℕ ↦ depthMass L mbar K) j ∧
      (fun _ : ℕ ↦ depthMass L mbar K) j ≤ 1 / (L ^ j : ℕ) ∧ 0 < q j ∧ q j ≤ ē₀ ∧
      ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := fun j hj ↦
    ⟨(depthMass_pos hL1 hmbar K).le,
      depthMass_le_one_div_pow_of_le hL1 hmbar (Nat.le_of_succ_le (hlev j hj).1), (hq1 j hj).1,
      (hq1 j hj).2, hq4 j hj⟩
  have hrad : ∀ j < k₀ + 1, (fun i ↦ q i ^ (-1 + orderedEpsilon)) j ≤
      q j ^ (-1 + orderedEpsilon) ∧ (fun i ↦ q i ^ (-1 + orderedEpsilon)) (j + 1) ≤
        (fun i ↦ q i ^ (-1 + orderedEpsilon)) j := fun j hj ↦ by
    refine ⟨le_rfl, ?_⟩
    change q (j + 1) ^ (-1 + orderedEpsilon) ≤ q j ^ (-1 + orderedEpsilon)
    rw [hq2 j hj]
    exact Real.rpow_le_rpow_of_nonpos (hq1 j hj).1
      (le_mul_of_one_le_left (hq1 j hj).1.le (Real.one_le_rpow hL1r (by norm_num)))
      (by norm_num [orderedEpsilon])
  exact H m Tr K (k₀ + 1) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hlev (fun _ ↦ depthMass L mbar K) q αχ
    hd (fun i ↦ q i ^ (-1 + orderedEpsilon)) hrad (Real.rpow_pos_of_pos hq0 _) ↥F
    (fun u ↦ ĉ u) _ hρx

/-- **The evaluated interaction at the marked field is the sum of the substituted absorbed
activities** (QED3.tex 31a47c5 eq:interacting-tree-interaction l.18499-18502 with the absorption
of the terminal mass l.18465-18470), a THEOREM: at every mass `m`, every cube map and every
family of polymers containing every single cube, the evaluated interaction
`I_k^x[m, 𝓔](𝒜, 𝒞(t))` at the photon field `𝒜` of `chamberStopLegMap` and the marked field
`𝒞(t) = ∑_u t_u ĉ_u` is `∑_{X ∈ Pol} E^a(X; t)[H_*^#(𝒜 + 𝒞(t)) Ψ]`, the leg map being
`chamberStopLegMap` and `E^a` the local interaction term at the field pair `(𝒜, 𝒞(t))`. Proof:
`chamberStepInteraction_eq_sum_map_localInteraction` and `∑_c t_c ĉ_c = 𝒞(t)`. -/
theorem chamberStepInteraction_eq_sum_map_chamberStopLegMap
    (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite T → Cb) (m : ℂ) {Pol : Finset (Finset Cb)}
    (hPol : ∀ c, {c} ∈ Pol)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) (t : σ → ℂ) :
    chamberStepInteraction ρ μ L k N' sc hT cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N' hT
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
        (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) =
      ∑ X ∈ Pol, ExteriorAlgebra.map (chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x t)
        (localInteraction cube
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m
          (fun X ↦ 𝓔 X (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir),
            fun l ↦ ∑ u, t u * (ĉ u l : ℂ))) X) := by
  have hC : (∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) = fun l ↦ ∑ u, t u * (ĉ u l : ℂ) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [chamberStepInteraction_eq_sum_map_localInteraction ρ μ L k N' sc hT cube q α αχ m hPol 𝓔,
    chamberStopLegMap_def, hC]

/-- **The tree logarithm of the stop in the step-interaction form** (QED3.tex 31a47c5
eq:interacting-tree-interaction l.18499-18505, prop:interacting-tree-log l.18792-18800, the
tree representation l.18991-18995), a THEOREM: at the absorbed activities
`E^a(X; u) = 𝓔(X; 𝒜, 𝒞(u)) - 1_{X = □} m ⟨ψ̄, ψ⟩_□` on a family of polymers containing every
single cube, `chamberStopTreeLog` is `V_0 + ∑_n T_{n+1}(V_+, …)/(n+1)!` with
`V_+ = gaussianForm (D(𝒞(t)) - D(𝒞(0))) + I(t) - V_0`, `V_0` the scalar part of the evaluated
interaction `I(t) = I_k^x[m, 𝓔](𝒜, 𝒞(t))` and the covariance `D(𝒞(0))⁻¹`,
`D(C) = D_*(𝒜 + C + A_χ)`, `𝒞(u) = ∑_v u_v ĉ_v`: the tree logarithm `W` of
`eq_add_treeLog_sub_of_chamberTerminalDensity` written at the photon field of
`chamberStopLegMap`. Proof: `chamberStopTreeLog_eq_gaussianForm`,
`chamberStepInteraction_eq_sum_map_chamberStopLegMap`, `𝒞(0) = 0`. -/
theorem chamberStopTreeLog_eq_stepInteraction
    (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite T → Cb) (m : ℂ) {Pol : Finset (Finset Cb)}
    (hPol : ∀ c, {c} ∈ Pol)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) (t : σ → ℂ) :
    chamberStopTreeLog ρ L k N' hT μ q α αχ sc ĉ cθ x Pol
        (fun X u ↦ localInteraction cube
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m
          (fun X ↦ 𝓔 X (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir),
            fun l ↦ ∑ v, u v * (ĉ v l : ℂ))) X) t =
      ExteriorAlgebra.algebraMapInv (chamberStepInteraction ρ μ L k N' sc hT cube q α αχ m Pol 𝓔
          (chamberPhotonField L k N' hT
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
          (fun l ↦ ∑ u, t u * (ĉ u l : ℂ))) +
        ∑' n, ExteriorAlgebra.connectedTree
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                  (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                  (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ)))⁻¹
            (fun s ↦ s.equivFin.symm)
          (fun _ : Fin (n + 1) ↦ ExteriorAlgebra.gaussianForm
            ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
                (chamberSitePhase L k q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) + chamberSeamField T αχ))) -
              (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
                (chamberSitePhase L k q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ)))) +
            chamberStepInteraction ρ μ L k N' sc hT cube q α αχ m Pol 𝓔
              (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
              (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) -
            algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
              (ExteriorAlgebra.algebraMapInv (chamberStepInteraction ρ μ L k N' sc hT cube q α αχ
                m Pol 𝓔 (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
                (fun l ↦ ∑ u, t u * (ĉ u l : ℂ))))) /
          ((n + 1).factorial : ℂ) := by
  have hC : (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) = ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) = 0 := funext fun l ↦ by simp
  rw [chamberStopTreeLog_eq_gaussianForm,
    ← chamberStepInteraction_eq_sum_map_chamberStopLegMap ρ L k N' hT μ q α αχ sc ĉ cθ x cube m
      hPol 𝓔 t, h0, add_zero, hC]

/-- **The tree logarithm of the stop in the step-interaction form on the connected polymers**
(QED3.tex 31a47c5 l.18499-18505, l.18792-18800, l.18991-18995), a THEOREM:
`chamberStopTreeLog_eq_stepInteraction` at `Pol = 𝒫` (`connectedPolymers`), whose hypothesis that
every single cube is a polymer is `singleton_mem_connectedPolymers`. This is the identification
of the frame's tree logarithm (the let `W` of the frame row `hW`, at the step interaction) with
`chamberStopTreeLog` at the absorbed activities. -/
theorem chamberStopTreeLog_connectedPolymers_eq_stepInteraction
    (ρ : ℝ) (L : ℕ) [NeZero L] (k N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N') (μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) {K' : ℕ} [NeZero K']
    (cube : ChamberSite T → Fin 3 → ZMod K') (m : ℂ)
    (𝓔 : Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) (t : σ → ℂ) :
    chamberStopTreeLog ρ L k N' hT μ q α αχ sc ĉ cθ x (connectedPolymers K')
        (fun X u ↦ localInteraction cube
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m
          (fun X ↦ 𝓔 X (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir),
            fun l ↦ ∑ v, u v * (ĉ v l : ℂ))) X) t =
      ExteriorAlgebra.algebraMapInv (chamberStepInteraction ρ μ L k N' sc hT cube q α αχ m
          (connectedPolymers K') 𝓔
          (chamberPhotonField L k N' hT
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
          (fun l ↦ ∑ u, t u * (ĉ u l : ℂ))) +
        ∑' n, ExteriorAlgebra.connectedTree
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                  (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                  (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ)))⁻¹
            (fun s ↦ s.equivFin.symm)
          (fun _ : Fin (n + 1) ↦ ExteriorAlgebra.gaussianForm
            ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
                (chamberSitePhase L k q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) + chamberSeamField T αχ))) -
              (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
                (blockPenaltyCoeff L k) μ
                (linkPhaseC q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ))
                (chamberSitePhase L k q (chamberPhotonField L k N' hT
                    (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    (fun l ↦ ∑ u, (0 : σ → ℂ) u * (ĉ u l : ℂ)) + chamberSeamField T αχ)))) +
            chamberStepInteraction ρ μ L k N' sc hT cube q α αχ m (connectedPolymers K') 𝓔
              (chamberPhotonField L k N' hT
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
              (fun l ↦ ∑ u, t u * (ĉ u l : ℂ)) -
            algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
              (ExteriorAlgebra.algebraMapInv (chamberStepInteraction ρ μ L k N' sc hT cube q α αχ
                m (connectedPolymers K') 𝓔 (chamberPhotonField L k N' hT
                  (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir))
                (fun l ↦ ∑ u, t u * (ĉ u l : ℂ))))) /
          ((n + 1).factorial : ℂ) :=
  chamberStopTreeLog_eq_stepInteraction ρ L k N' hT μ q α αχ sc ĉ cθ x cube m
    singleton_mem_connectedPolymers 𝓔 t

/-- **The sup clause of the marked field over a set of cells** (QED3.tex 31a47c5 l.17251-17255:
`|a(t)|_ext ≤ C_β |t|_∞ / e`, read at every `t` of the polydisc of independent complex marks,
l.17926-17928), a THEOREM in the form of the stop clause of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`: with the data of
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm`, for the cell sources `ĉ_c` indexed
by the cells of `F` and every mark vector `t` on `F`,
`N ‖∑_{c ∈ F} t_c ĉ_c(l)‖ ≤ ‖t‖ C_β / e` at every link. Proof: that statement at `τ = ‖t‖` and the
marks extended by `0` off `F`. -/
theorem norm_sum_coe_sort_smul_periodizedSource_referenceCellForm_le {n N L p : ℕ}
    (hnp : n = L * p) {η e B r h : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hN : 0 < N)
    (hB : 0 < B) (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * N ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l))
    (t : ↥F → ℂ) (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)) :
    (N : ℝ) * ‖(∑ c : ↥F, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
      ‖t‖ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) := by
  classical
  obtain ⟨t', ht'⟩ : ∃ t' : (Fin 3 → ℕ) → ℂ, ∀ c (hc : c ∈ F), t' c = t ⟨c, hc⟩ :=
    ⟨fun c ↦ if hc : c ∈ F then t ⟨c, hc⟩ else 0, fun c hc ↦ by simp [hc]⟩
  have hτ : ∀ c ∈ F, ‖t' c‖ ≤ ‖t‖ := fun c hc ↦ by
    rw [ht' c hc]
    exact norm_le_pi_norm t ⟨c, hc⟩
  have hsum : ∀ l', (∑ c : ↥F, t c • (fun l ↦ (ĉ c l : ℂ))) l' =
      ∑ c ∈ F, t' c * ((ĉ c l' : ℝ) : ℂ) := fun l' ↦ by
    rw [Finset.sum_apply, ← Finset.sum_coe_sort F (fun c ↦ t' c * ((ĉ c l' : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ht' c c.2, Pi.smul_apply, smul_eq_mul]
  have H := (stopClauses_norm_sum_mul_periodizedSource_referenceCellForm hnp hη hη1 he hN hB hr
    (norm_nonneg t) hβ hβz hB₁ hB₂ hah v hadm F hF t' hτ
    (fun l' ↦ (∑ c : ↥F, t c • (fun l ↦ (ĉ c l : ℂ))) l')
    fun l' ↦ (hsum l').trans (Finset.sum_congr rfl fun c _ ↦ by rw [hĉ])).2 l
  exact H

/-- WEAKER THAN THE PRINT, said first: the fourth stop condition with `≤` (strict in the print,
l.14838), read from the strict one at `C₀ = max 1 (terminalCalibConst C_P γ_P C^F γ^F)`; the
reading `e_*^{1-ε̄} ≤ 2 c_δ` below a charge ceiling; the window `M₀ L^k ≤ sc'` eventually in `m`.
**The closed conditions of the stop's leg substitution at the leaf's data** (QED3.tex 31a47c5
eq:interacting-terminal-input l.17409-17422 at the stop of eq:rgfl-reference-stop
l.13484-13491, the fourth stop condition of eq:term-stop-conditions l.14838, the stop clause
l.17251-17255, at the data of eq:rgfl-physical-scales l.13338-13342), a THEOREM: no premise is
another statement's conclusion. For every `𝒮`, `M₀`, `c_δ > 0` (the constants of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`) and all photon and frame
constants `C_P`, `γ_P`, `C^F`, `γ^F`, eventually in `m`, for every `0 < m̄ ≤ 1` there is a
ceiling `e₀ > 0` such that at the leaf's data (as
`exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData`), with the stop `k = k₀ + 1`, the
window `sc' = L^k L^m`, `K' = L ℓ_k` (`ℓ_k = chamberFlowSide L m T_r K k`), the stop torus
`N' = L L^m ℓ_k`, the charge `e_* = q_k`, the mass `μ = L^k μ̂_K` and `p_t = v̂_{K-k}^{19}`:
the window conditions; the stop clause at the cell sources of `F`; `0 < e_* ≤ 1`, `0 < h`,
`0 < C_β`, `e_* ≤ e √h`, `|e_*| ≤ e_*`; the smallness `2 (b₋⁻¹ + 4/μ) 1328 𝒮² e_*^{2ε̄} ≤ 1/2`;
`0 ≤ p_t`, the fourth stop condition `4 C₀ N'² p_t ≤ e_*^{-ε̄}` at
`C₀ = terminalCalibConst C_P γ_P C^F γ^F`; `e_*^{1-ε̄} ≤ 2 c_δ`; `t_x/2 < t_x^+`; and
`0 < μ ≤ 1`. These are the hypotheses of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` at the stop other than the kernel
clause of the photon constants (`exists_photonConstants`) and the field set
(`Ω_sf ⊆ [-π, π]³ × terminalSmall p_t`). The premises are those of
`exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData`, met together by
`exists_leafData_probeBall_witness` and `exists_equiv_referenceCellBox`. Proof:
`exists_chargeCeiling_stopConditions_reference_top` (the fourth stop condition at the stop),
`exists_chargeCeiling_stopSmallness_referenceStop` at `𝒮` (the charge, the mesh and the
smallness), `stopLevel_scales_of_three_le` (the stop side and mass),
`chamberFlowSide_data_of_stopDepth_lt` (`ℓ_k ≥ 13`),
`norm_sum_coe_sort_smul_periodizedSource_referenceCellForm_le` (the stop clause) and
the ceiling `e √h ≤ (min 1 (2 c_δ))^{1/(1-ε̄)}`. -/
theorem exists_chargeCeiling_stopLegMap_conditions_leafData {L : ℕ} [NeZero L] (hL : Odd L)
    (hL13 : 13 ≤ L) (𝒮 M₀ cδ : ℝ) (hcδ : 0 < cδ) (CP γP CF γF : ℝ) :
    ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (vK : ℝ) (Tr N K ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
    ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
    ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (r B : ℝ), 0 ≤ r → 0 < B →
      (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
    ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
    ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
    ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
          (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
            (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β c) (LatticeLink.equivCubicalCell l)) →
    ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
    ((L ^ (k₀ + 1) * L ^ m) * (L * chamberFlowSide L m Tr K (k₀ + 1)) =
        L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) ∧
      L ^ (k₀ + 1) ∣ L ^ (k₀ + 1) * L ^ m ∧ Odd (L ^ (k₀ + 1) * L ^ m / L ^ (k₀ + 1)) ∧
      3 * (L ^ (k₀ + 1) * L ^ m) + L ^ (k₀ + 1) ≤
        L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) ∧
      4 * L ^ (k₀ + 1) < L ^ (k₀ + 1) * L ^ m ∧
      M₀ * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ)) ∧
    (∀ (t : ↥F → ℂ) l, ((L ^ (k₀ + 1) : ℕ) : ℝ) *
        ‖(∑ c : ↥F, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) ∧
    0 < q (k₀ + 1) ∧ q (k₀ + 1) ≤ 1 ∧ 0 < h ∧ 0 < Cβ ∧ q (k₀ + 1) ≤ e * √h ∧
    |q (k₀ + 1)| ≤ q (k₀ + 1) ∧
    2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)) * (1328 * 𝒮 ^ 2) *
      q (k₀ + 1) ^ (2 * orderedEpsilon) ≤ 1 / 2 ∧
    0 ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ 19 ∧
    4 * terminalCalibConst CP γP CF γF *
        ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) ^ 2 *
        depthLogCharge L vK (K - (k₀ + 1)) ^ 19 ≤ q (k₀ + 1) ^ (-orderedEpsilon) ∧
    q (k₀ + 1) ^ (1 - orderedEpsilon) ≤ 2 * cδ ∧
    q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) / 2 <
      q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ) ∧
    0 < (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K ∧ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K ≤ 1 := by
  have hL5 : 5 ≤ L := by omega
  have hL1 : 1 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hε : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : (0 : ℝ) < 1 - orderedEpsilon := by norm_num [orderedEpsilon]
  filter_upwards [eventually_dvd_pow_and_odd_div_and_lt_pow_and_le hL hL5 0 M₀] with m hm
  obtain ⟨ebar, hebar, -, -, Hs⟩ := exists_chargeCeiling_stopConditions_reference_top hε le_rfl
    hL2 m (C0 := max 1 (terminalCalibConst CP γP CF γF)) (cKappa := 0) (CSigma := 0)
    (gammaSigma := 1) (le_max_left _ _) le_rfl le_rfl one_pos
  intro mbar hmbar hmbar1
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  obtain ⟨es, hes, S⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL1 hε
    (by norm_num [orderedEpsilon]) 𝒮 0 0 0 0 le_rfl le_rfl le_rfl hh m (r := 2) (p₀ := 2)
    (by norm_num) le_rfl
  have hcδ' : 0 < min 1 (2 * cδ) := lt_min one_pos (by linarith)
  have hcc : 0 < (min 1 (2 * cδ)) ^ (1 - orderedEpsilon)⁻¹ := Real.rpow_pos_of_pos hcδ' _
  refine ⟨min (min (min (eb / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) es)
    (ebar / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)))
    ((min 1 (2 * cδ)) ^ (1 - orderedEpsilon)⁻¹ / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)),
    lt_min (lt_min (lt_min (div_pos heb hsh) hes) (div_pos hebar hsh)) (div_pos hcc hsh), ?_⟩
  intro e he he₀ vK Tr N K ℓ _ hvK hTr hℓ hKN hK3 k₀ hk₀ q hq β z r B hr hB hβ hsupp hβ1
    hβ2 x hx F hF ĉ hĉ h Cβ hhd hCβ
  have he1 := (he₀.trans (min_le_left _ _)).trans (min_le_left _ _)
  have heb' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ eb :=
    (le_div_iff₀ hsh).1 (he1.trans (min_le_left _ _))
  have hebar' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ ebar :=
    (le_div_iff₀ hsh).1 ((he₀.trans (min_le_left _ _)).trans (min_le_right _ _))
  have hcc' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤
      (min 1 (2 * cδ)) ^ (1 - orderedEpsilon)⁻¹ :=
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
    S e he (he1.trans (min_le_right _ _)) vK hvK Tr K hTr hK3 mbar _ hmbar hη
  have hvK0 : 0 < vK := by linarith
  have hvK1 : 1 ≤ vK := by linarith
  obtain ⟨-, hkK, -, hside⟩ :=
    chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK
  obtain ⟨-, -, -, ⟨hKs, hN, hμ, -⟩, -⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  obtain ⟨-, -, hl2, -⟩ :=
    stopLevel_scales_of_three_le (T := Tr + 1) hL1 hvK1 hscale h31 (Or.inl hTr) hK3 hmbar
  have hexpvK : Real.exp (-vK) ≤ ebar := by
    rw [hvK, neg_neg, Real.exp_log (mul_pos he hsh)]
    exact hebar'
  obtain ⟨-, -, ⟨-, -, -, h4th, -⟩, -⟩ := Hs Tr K vK mbar hexpvK hTr hK3 hmbar k₀ hk₀
    (stopLevel L m 2 (Tr + 1) K vK - 1) (by omega)
  rw [← hk₀] at ha hcharge hcharge1 hf3 hkK hside hKs hN hμ
  have hd1 : L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) =
      L * (ℓ * L ^ N) := by
    rw [hN, ← pow_add, ← mul_assoc, hℓ, ← pow_add]
    congr 1
    omega
  have hq0 : 0 < q (k₀ + 1) := by
    rw [hq]
    exact Real.exp_pos _
  have hqk1 : q (k₀ + 1) ≤ 1 := by
    rw [hq]
    exact hcharge1
  have he4 : q (k₀ + 1) = e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) := by
    rw [hq]
    exact hcharge
  have hηk : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rw [hhd]
    rcases ha with h5 | h5 <;> rw [h5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have hh0 : 0 < h := hhd ▸ hh
  have hshh : 0 < √h := Real.sqrt_pos.2 hh0
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    positivity
  have hqe : q (k₀ + 1) ≤ e * √h := by
    rw [he4]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hηk) he.le
  have hqe' : q (k₀ + 1) ≤ e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := hhd ▸ hqe
  have hs13 := (hside (k₀ + 1) le_rfl).2
  have hLm : 4 < L ^ m := lt_of_le_of_lt (by omega : 4 ≤ 4 * L) hm.2.2.1
  refine ⟨⟨by ring, dvd_mul_right _ _, ?_, ?_, ?_, ?_⟩, fun t l ↦ ?_, hq0, hqk1, hh0, hCβ0, hqe,
    (abs_of_pos hq0).le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
    exact hL.pow
  · have h1 : 1 ≤ L ^ m := Nat.one_le_pow _ _ (by omega)
    have h2 : 4 ≤ L * chamberFlowSide L m Tr K (k₀ + 1) := by nlinarith
    have h4 : L ^ m * 4 ≤ L ^ m * (L * chamberFlowSide L m Tr K (k₀ + 1)) :=
      Nat.mul_le_mul_left _ h2
    have h3 : 3 * L ^ m + 1 ≤ L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) :=
      calc 3 * L ^ m + 1 ≤ L ^ m * 4 := by linarith
        _ ≤ L ^ m * (L * chamberFlowSide L m Tr K (k₀ + 1)) := h4
        _ = L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) := by ring
    calc 3 * (L ^ (k₀ + 1) * L ^ m) + L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * L ^ m + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  · calc 4 * L ^ (k₀ + 1) = L ^ (k₀ + 1) * 4 := by ring
      _ < L ^ (k₀ + 1) * L ^ m := Nat.mul_lt_mul_of_pos_left hLm (pow_pos (by omega) _)
  · rw [Nat.cast_mul, mul_comm (M₀ : ℝ)]
    exact mul_le_mul_of_nonneg_left hm.2.2.2.2 (Nat.cast_nonneg _)
  · rw [hCβ]
    exact norm_sum_coe_sort_smul_periodizedSource_referenceCellForm_le hd1 (zpow_pos hL0 _)
      (zpow_le_one_of_nonpos₀ hL1r (by simp)) he (pow_pos (by omega) _) hB hr hβ hsupp hβ1 hβ2
      hηk _ hx F hF ĉ hĉ t l
  · rw [hq]
    exact hf3
  · exact pow_nonneg (le_trans zero_le_one (le_depthLogCharge hL1.le _ |>.trans' hvK1)) _
  · have hp0 : 0 ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ 19 :=
      pow_nonneg (le_trans zero_le_one (le_depthLogCharge hL1.le _ |>.trans' hvK1)) _
    have hC : terminalCalibConst CP γP CF γF ≤ max 1 (terminalCalibConst CP γP CF γF) :=
      le_max_right _ _
    rw [hq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)) hp0).trans h4th.le
  · have hq1 : q (k₀ + 1) ≤ (min 1 (2 * cδ)) ^ (1 - orderedEpsilon)⁻¹ := hqe'.trans hcc'
    calc q (k₀ + 1) ^ (1 - orderedEpsilon)
        ≤ ((min 1 (2 * cδ)) ^ (1 - orderedEpsilon)⁻¹) ^ (1 - orderedEpsilon) :=
          Real.rpow_le_rpow hq0.le hq1 hε1.le
      _ = min 1 (2 * cδ) := Real.rpow_inv_rpow hcδ'.le hε1.ne'
      _ ≤ 2 * cδ := min_le_right _ _
  · have hb : 0 < √h * Cβ := mul_pos hshh hCβ0
    have ha0 : 0 < q (k₀ + 1) ^ (3 * orderedEpsilon) := Real.rpow_pos_of_pos hq0 _
    calc _ < q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) :=
          half_lt_self (div_pos ha0 (by linarith))
      _ < _ := div_lt_div_of_pos_left ha0 hb (by linarith)
  · exact mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  · rw [hμ]
    exact depthMass_le_one hL1 hmbar _

/-- WEAKER THAN THE PRINT, said first: as
`exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq`.
**The generating function of the full box of reference cells is `Φ = R_sf + L_c` on the real
box, at a torus side `n_R` equal to the tower size** (QED3.tex 31a47c5 eq:external-generating-cells
l.17030-17033 with eq:interacting-small-field-representation l.19081-19087, on `𝒞_*` of
l.17147), a REDUCTION on the same three equations: the conclusion of
`exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq` with `ψ_ref` at every
side `n_R` with `towerSize L N k = n_R`. At the stop of the leaf's data (`k = k_*`,
`N = L L^m ℓ_{k_*}`, `p = ℓ L^N`) the side is `n_R = L ℓ L^N` (`towerSize_eq` and the torus
equation of `exists_chargeCeiling_topPairFrame_closedConditions_leafData`): this is the premise on
`ψ_ref` of the reference-root frame at the leaf's `n_R`, with its `R_sf`, `L_c` at the tower
side.
Its premises are those of the statement it transports; the three equations are met
together at every datum (`referenceCellBox_split_equations_witness`); the torus equations
`L^k N = L p`, `towerSize L N k = n_R` are the regime-dependent ones, met at the leaf's stop
by `exists_chargeCeiling_topPairFrame_closedConditions_leafData` and `towerSize_eq`. Proof:
`subst` of `n_R` and that statement. -/
theorem exists_equiv_referenceCellBox_compensatedMGF_eq_of_towerSize_eq {L : ℕ} [NeZero L]
    (hL : Odd L) {F : Finset (Fin 3 → ℕ)}
    (hF : F = Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) :
    (∀ c ∈ F, ∀ μ, c μ < 2 * L) ∧ Fintype.card ↥F = (2 * L) ^ 3 ∧ 2 ≤ Fintype.card ↥F ∧
    ∃ eF : ↥F ≃ (Fin 3 → Fin (2 * L)), (∀ u : ↥F, (u : Fin 3 → ℕ) = fun i ↦ (eF u i : ℕ)) ∧
    ∀ (k N : ℕ) [NeZero N] (p : ℕ), L ^ k * N = L * p →
    ∀ (nR : ℕ) [NeZero nR], towerSize L N k = nR →
    ∀ q : ℝ, 0 < q → ∀ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) → ∀ ρ : ℝ, 0 ≤ ρ →
    ∀ μ₀ : ℝ, 0 < μ₀ → ∀ m εv : ℝ, ∀ β : Fin 3 → Fin 3 → ProbeSpace → ℝ,
    (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → ∀ (z : ProbeSpace) (r : ℝ), 0 ≤ r →
    (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ wl : ProbeLattice,
    (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
    ∀ (e : ℝ)
      (S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))),
    MeasurableSet S → ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ) (tx : ℝ),
    (∀ t : ↥F → ℂ, Rsf t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) →
    (∀ t : ↥F → ℂ, Lc t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in Sᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) →
    (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
    ∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
      (referenceCompensatedMGF nR p L w ρ (μ₀ + m) q η e (latticePoint η wl) β
        (x ∘ eF.symm) : ℂ) = Φ fun i ↦ (x i : ℂ) := by
  obtain ⟨hlt, hcard, h2, eF, heF, H⟩ :=
    exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq hL hF
  refine ⟨hlt, hcard, h2, eF, heF, ?_⟩
  intro k N _ p hn nR _ hnR
  subst hnR
  exact H k N p hn

/-- **Witness at every datum** for the three equations of
`exists_equiv_referenceCellBox_compensatedMGF_eq_of_towerSize_eq` (and
of `exists_equiv_referenceCellBox_ofReal_referenceCompensatedMGF_comp_symm_eq`): for every tower
torus, every datum and every measurable or non-measurable event `S`, the quotients `R_sf`, `L_c`
given by their formulas and `Φ = R_sf + L_c` meet the three premises together; in particular at
the stop of the leaf's data. -/
theorem referenceCellBox_split_equations_witness (L : ℕ) [NeZero L] (F : Finset (Fin 3 → ℕ))
    (k N : ℕ) [NeZero N] (p : ℕ) (q : ℝ) (w : Fin 4 → ℝ) (ρ μ₀ m εv : ℝ)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (η : ℝ) (wl : ProbeLattice) (e : ℝ)
    (S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))))
    (tx : ℝ) :
    ∃ Φ Rsf Lc : (↥F → ℂ) → ℂ,
    (∀ t : ↥F → ℂ, Rsf t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) ∧
    (∀ t : ↥F → ℂ, Lc t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in Sᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL))) ∧
    (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) :=
  ⟨_, _, _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end AbelianGauge

/-- info: 'AbelianGauge.sum_mul_abs_periodizedSource_referenceCellForm_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_mul_abs_periodizedSource_referenceCellForm_le

/-- info: 'AbelianGauge.sum_accumulatedDeterminant_flow_sum_mark_zero'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_accumulatedDeterminant_flow_sum_mark_zero

/-- info: 'AbelianGauge.exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData

/-- info: 'AbelianGauge.chamberStepInteraction_eq_sum_map_chamberStopLegMap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStepInteraction_eq_sum_map_chamberStopLegMap

/-- info: 'AbelianGauge.chamberStopTreeLog_eq_stepInteraction'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopTreeLog_eq_stepInteraction

/-- info: 'AbelianGauge.chamberStopTreeLog_connectedPolymers_eq_stepInteraction'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStopTreeLog_connectedPolymers_eq_stepInteraction

/-- info: 'AbelianGauge.norm_sum_coe_sort_smul_periodizedSource_referenceCellForm_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_sum_coe_sort_smul_periodizedSource_referenceCellForm_le

/-- info: 'AbelianGauge.exists_chargeCeiling_stopLegMap_conditions_leafData'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_stopLegMap_conditions_leafData

/-- info: 'AbelianGauge.exists_equiv_referenceCellBox_compensatedMGF_eq_of_towerSize_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_equiv_referenceCellBox_compensatedMGF_eq_of_towerSize_eq

/-- info: 'AbelianGauge.referenceCellBox_split_equations_witness'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceCellBox_split_equations_witness
