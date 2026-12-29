/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLinkAveraging
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLayeredChart
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# T1 for a variable step: the composite of any step with the bundle is a layered chart

T. Bałaban, CMP 98 (1985) 17, §D, Proposition 4 ((127), (130)–(135)), in the form CMP 102 (1985)
277, (44)–(46): at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background
form is owed (T1′). For every normalised step `S` with the one-step bundle `IsStepChart L M₀ S r B`
the retained rows `Φ z j c = -i log towerStepUnits S (exp (i z)) j c` of the composite (the `Φ` of
lane BAL-P4's T2, verbatim) satisfy every field of `IsLayeredChart Φ H ρ M η` with the flat
variational `H = towerFlatVariationalH`, with `ρ`, `M` depending on `d`, `L`, `r`, `B`, `A` only
and `η` on `d`, `L`, `A` only — uniformly in the volume, the depth and the domains.

Which sentences of Proposition 4 this compiles, at `U₀ = 1` (`α₀ = 0`): the analyticity of the
rows (first sentence; jointly in all retained rows, on the layered ball of CMP 102b (43)); the
independence of the constants from the depth (last sentence); and, for the linear part `Q_k(U₀)`
of (130), (134) — the composite of the linear parts (125) of the steps — that it does not depend
on the step (`IsStepChart.fderiv_towerStepChart_zero_eq`), so `H` is a right inverse of it for
every step. NOT compiled here: the locality of the first sentence (it is T2-0,
`IsStepChart.towerStepUnits_apply_congr`); the remainder bound (135) in the sup norm (the predicate
has the bound `M` of (44); a quadratic remainder follows by Cauchy in the layered norm,
`IsLayeredChart.linearizingMap_spec`); reality (`IsLayeredChart.IsReal`: the bundle has no reality
field). The volume bound `2 (R + 1) ≤ L N` is that of the (0.4) witness used for `H`.

## Main statements

* `IsStepChart.fderiv_towerStepChart_zero_eq`: two steps with the bundle have the same derivative
  of the logarithmic composite at `0`, on every level.
* `IsStepChart.chart_towerStepUnits_expField_eq`: a row of `-i log` of the composite is the
  logarithmic composite, with `‖a_j‖ ≤ 2 L^{K-j} e`, when `L^{K-j} ‖Y‖` is small.
* `IsStepChart.exists_cut_chart_towerStepUnits_eq`: the same on the layered ball through the cut.
* `IsStepChart.fderiv_chart_towerStepUnits_zero_eq`: the rows of two steps have the same
  derivative at `0` on the layered space.
* `isLayeredChart_towerStepUnits`, `IsStepChart.isLayeredChart`: T1 for a variable step.
* `isLayeredChart_structureNewCoordC_of_isStepChart`: witness, the (0.4) chart.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable {L : ℕ} [NeZero L]

namespace IsStepChart

variable {M₀ : ℕ}
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **The linear part of the composite at the flat field does not depend on the step** (CMP 98
(130), (134) at `U₀ = 1`: `Q_j(1)` is the composite of the linear parts (125) of the steps; at the
flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): for two
normalised steps with the one-step bundle (any radii, bounds and thresholds `≤ N`), the
logarithmic composites of every level `i ≤ K` have the same derivative at `0`. Proof: decreasing
induction with the chain rule `IsStepChart.fderiv_towerStepChart_of_lt` at `0` (every level of the
composite of `0` is `0`) and (s2). -/
theorem fderiv_towerStepChart_zero_eq (hS : IsStepChart L M₀ S r B) {M₀' : ℕ}
    {S' : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    {r' B' : ℝ} (hS' : IsStepChart L M₀' S' r' B') {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (hN' : M₀' ≤ N) {i : ℕ} (hi : i ≤ K) :
    fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ towerStepChart S Y i) 0 =
      fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        towerStepChart S' Y i) 0 := by
  induction hi using Nat.decreasingInduction with
  | self => rw [fderiv_towerStepChart_self, fderiv_towerStepChart_self]
  | of_succ i hiK ih =>
    have hM : M₀ ≤ towerSize L N i := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
    have hM' : M₀' ≤ towerSize L N i := hN'.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
    have h0 : ∀ m, i < m → m ≤ K →
        towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) m ∈ ball 0 r :=
      fun m _ hmK ↦ by
        rw [hS.towerStepChart_zero hN hmK]
        exact mem_ball_self hS.pos
    have h0' : ∀ m, i < m → m ≤ K →
        towerStepChart S' (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) m ∈ ball 0 r' :=
      fun m _ hmK ↦ by
        rw [hS'.towerStepChart_zero hN' hmK]
        exact mem_ball_self hS'.pos
    have hout : fderiv ℂ (stepChart S (towerSize L N i)) 0 =
        fderiv ℂ (stepChart S' (towerSize L N i)) 0 :=
      ContinuousLinearMap.ext fun z ↦ funext fun c ↦
        (hS.fderiv_zero _ hM z c).trans (hS'.fderiv_zero _ hM' z c).symm
    have e1 : (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i + 1) :
        LatticeLink (ι → ZMod (L * towerSize L N i)) ι → A) = 0 :=
      hS.towerStepChart_zero hN (Nat.succ_le_of_lt hiK)
    have e1' : (towerStepChart S' (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i + 1) :
        LatticeLink (ι → ZMod (L * towerSize L N i)) ι → A) = 0 :=
      hS'.towerStepChart_zero hN' (Nat.succ_le_of_lt hiK)
    have hfun : fderiv ℂ (stepChart S (towerSize L N i))
          (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i + 1)) =
        fderiv ℂ (stepChart S' (towerSize L N i))
          (towerStepChart S' (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i + 1)) :=
      (congrArg (fderiv ℂ (stepChart S (towerSize L N i))) e1).trans
        (hout.trans (congrArg (fderiv ℂ (stepChart S' (towerSize L N i))) e1').symm)
    exact (hS.fderiv_towerStepChart_of_lt hN hiK h0).trans
      ((congrArg₂ (·.comp ·) hfun ih).trans (hS'.fderiv_towerStepChart_of_lt hN' hiK h0').symm)

/-- **A row of the composite is the logarithmic composite while `L^{K-j} ‖Y‖` is small** (CMP 98
(121), (127), (131) at `U₀ = 1`; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed): if `‖Y‖ ≤ e`, `8 (8 B / r²) L^{K-j} e ≤ 1`, `8 L^{K-j} e ≤ r`
and `2 L^{K-j} e < ρlog` (a radius on which `log ∘ exp = id`), then
`-i log towerStepUnits S (exp (i Y)) j = towerStepChart S Y j` and
`‖towerStepChart S Y j‖ ≤ 2 L^{K-j} e`. -/
theorem chart_towerStepUnits_expField_eq (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L) {N K : ℕ}
    [NeZero N] (hN : M₀ ≤ N) {ρlog : ℝ}
    (hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y)
    {Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {e : ℝ} (hY : ‖Y‖ ≤ e) {j : ℕ}
    (hj : j ≤ K) (h1 : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - j) * e ≤ 1)
    (h2 : 8 * (L : ℝ) ^ (K - j) * e ≤ r) (h3 : 2 * (L : ℝ) ^ (K - j) * e < ρlog) :
    (fun c ↦ -(I • localLog ℂ A (towerStepUnits S (expField Y) j c : A))) =
        towerStepChart S Y j ∧
      ‖towerStepChart S Y j‖ ≤ 2 * (L : ℝ) ^ (K - j) * e := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have he : 0 ≤ e := (norm_nonneg _).trans hY
  have hr := hS.pos
  have hx : 0 ≤ (L : ℝ) ^ (K - j) * e := mul_nonneg (pow_nonneg (by linarith) _) he
  have hpow : (L : ℝ) ^ (K - j - 1) ≤ (L : ℝ) ^ (K - j) := pow_le_pow_right₀ hL1 (by omega)
  have hpe := mul_le_mul_of_nonneg_right hpow he
  have h1' : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - j) * e ≤ (L : ℝ) ^ 2 :=
    h1.trans (one_le_pow₀ hL1)
  have h2' : 2 * (L : ℝ) ^ (K - j - 1) * e ≤ r / 4 := by linarith
  have hb := fun m (hjm : j ≤ m) (hmK : m ≤ K) ↦
    (hS.norm_towerStepChart_le hL hN hY h1' h2' hjm hmK).2
  have hlev : ∀ m, j < m → m ≤ K → towerStepChart S Y m ∈ ball 0 r := fun m hjm hmK ↦ by
    rw [mem_ball_zero_iff]
    have hpm : (L : ℝ) ^ (K - m) ≤ (L : ℝ) ^ (K - j) := pow_le_pow_right₀ hL1 (by omega)
    calc ‖towerStepChart S Y m‖ ≤ 2 * (L : ℝ) ^ (K - m) * e := hb m hjm.le hmK
      _ ≤ 2 * (L : ℝ) ^ (K - j) * e := by gcongr
      _ < r := by linarith
  refine ⟨funext fun c ↦ ?_, hb j le_rfl hj⟩
  have hsm : ‖I • towerStepChart S Y j c‖ < ρlog := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((norm_le_pi_norm _ c).trans (hb j le_rfl hj)).trans_lt h3
  rw [hS.towerStepUnits_expField_eq hN Y hj hlev, coe_expField, hlog _ hsm, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_neg]

/-- **A retained row on the layered ball through the cut** (CMP 102b (43), (152); CMP 98 (127),
(131) at `U₀ = 1`; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed): for `z` in the layered ball of radius `ρ` with
`8 (8 B / r²) L ρ ≤ 1`, `8 L ρ ≤ r` and `2 L ρ < ρlog`, and a retained row `(j, c)`, the field
`Zc` equal to `z` on the cone of `c` and `0` off it has `L^{K-j} ‖Zc‖ ≤ L ‖z‖`, the row is
`towerStepChart S Zc j c` (T2-0) and `‖towerStepChart S Zc j‖ ≤ 2 L ‖z‖`. -/
theorem exists_cut_chart_towerStepUnits_eq (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L)
    {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ) {ρlog ρ : ℝ}
    (hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y)
    (h1 : 8 * (8 * B / r ^ 2) * L * ρ ≤ 1) (h2 : 8 * L * ρ ≤ r) (h3 : 2 * L * ρ < ρlog)
    (z : ScaledSup (layerCurlScaling A L K N Ω)) (hz : ‖z‖ ≤ ρ) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)
        then ScaledSup.toFun z l else 0) ∧
      (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ L * ‖z‖ ∧
      ‖towerStepChart S Zc j‖ ≤ 2 * L * ‖z‖ ∧
      -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A)) =
        towerStepChart S Zc j c := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hr := hS.pos
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.norm_le N hN)
  have hK₂ : 0 ≤ 8 * (8 * B / r ^ 2) := by positivity
  have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
  have hc := (mem_retainedBonds.1 c.2).1
  obtain ⟨Zc, hZc⟩ : ∃ Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ∀ l, Zc l = if (towerIndex L N K j l.site = c.1.site ∨
              towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
            (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
              towerIndex L N K j (l.site + Pi.single l.dir 1) =
                c.1.site + Pi.single c.1.dir 1)
        then ScaledSup.toFun z l else 0 := ⟨_, fun _ ↦ rfl⟩
  have hw : (0 : ℝ) ≤ L * levelSpacing L (K - j) :=
    mul_nonneg hL0.le (levelSpacing_pos (by omega) _).le
  have hZcn : ‖Zc‖ ≤ ‖z‖ * (L * levelSpacing L (K - j)) :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg z) hw)).2 fun l ↦ by
      rw [hZc l]
      split_ifs with hl
      · exact norm_toFun_le_of_mem_cone hΩ hϱ hj hc z hl.1
      · rw [norm_zero]
        exact mul_nonneg (norm_nonneg z) hw
  have hLe : (L : ℝ) ^ (K - (j : ℕ)) * (L * levelSpacing L (K - j)) = L := by
    rw [levelSpacing, mul_left_comm, mul_inv_cancel₀ (pow_pos hL0 _).ne', mul_one]
  have hZc₂ : (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ L * ‖z‖ :=
    calc (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖
        ≤ (L : ℝ) ^ (K - (j : ℕ)) * (‖z‖ * (L * levelSpacing L (K - j))) :=
          mul_le_mul_of_nonneg_left hZcn (by positivity)
      _ = L * ‖z‖ := by rw [mul_left_comm, hLe, mul_comm]
  have hx : (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ L * ρ :=
    hZc₂.trans (mul_le_mul_of_nonneg_left hz hL0.le)
  have e1 : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖ ≤ 1 :=
    calc 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖
        = 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - (j : ℕ)) * ‖Zc‖) := by ring
      _ ≤ 8 * (8 * B / r ^ 2) * (L * ρ) := mul_le_mul_of_nonneg_left hx hK₂
      _ = 8 * (8 * B / r ^ 2) * L * ρ := by ring
      _ ≤ 1 := h1
  obtain ⟨hrow, hnorm⟩ := hS.chart_towerStepUnits_expField_eq hL hN hlog le_rfl hj e1
    (by linarith) (by linarith)
  have hcong := hS.towerStepUnits_apply_congr hN (expField (ScaledSup.toFun z)) (expField Zc) hj
    c.1 fun l h1 h2 ↦ by
      change expUnit (I • ScaledSup.toFun z l) = expUnit (I • Zc l)
      rw [hZc l, ite_eq_left ⟨h1, h2⟩]
  refine ⟨Zc, hZc, hZc₂, by linarith, ?_⟩
  rw [hcong]
  exact congrFun hrow c

/-- **Near the flat field the rows are the logarithmic composite** (CMP 98 (121), (127) at
`U₀ = 1`; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form
is owed): on a neighbourhood of `0` in the layered space (its radius depends on the depth),
`-i log towerStepUnits S (exp (i z)) j c = towerStepChart S z j c` at every row. -/
theorem eventuallyEq_chart_towerStepUnits_zero (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j) ↦
      -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) =ᶠ[𝓝 0]
      fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j) ↦ towerStepChart S (ScaledSup.toFun z) j c := by
  obtain ⟨ρlog, hρlog0, hlog'⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y :=
    fun y hy ↦ hlog' y (mem_ball_zero_iff.2 hy)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hr := hS.pos
  have hB : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.norm_le N hN)
  have hK₂ : 0 ≤ 8 * (8 * B / r ^ 2) := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ,
      s = min (1 / (8 * (8 * B / r ^ 2) + 1)) (min (r / 8) (ρlog / 4)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact lt_min (one_div_pos.2 (by linarith)) (lt_min (by linarith) (by linarith))
  have hs1 : 8 * (8 * B / r ^ 2) * s ≤ 1 := by
    have h : s ≤ 1 / (8 * (8 * B / r ^ 2) + 1) := by
      rw [hs]
      exact min_le_left _ _
    have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 8 * (8 * B / r ^ 2) + 1)
    rw [mul_one_div_cancel (by linarith)] at h'
    nlinarith
  have hs2 : s ≤ r / 8 := by
    rw [hs]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ ρlog / 4 := by
    rw [hs]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos (by linarith) K
  filter_upwards [Metric.ball_mem_nhds (0 : ScaledSup (layerCurlScaling A L K N Ω))
    (div_pos hs0 hLK)] with z hz
  have hzn : ‖ScaledSup.toFun z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l ↦
      (((CurlNorm.norm_le_iff (norm_nonneg z)).1 le_rfl).1 l).trans
        (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)))
  have hzs : (L : ℝ) ^ K * ‖z‖ ≤ s := by
    have h := mem_ball_zero_iff.1 hz
    rw [lt_div_iff₀ hLK] at h
    linarith
  funext j c
  have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
  have hx : (L : ℝ) ^ (K - (j : ℕ)) * ‖ScaledSup.toFun z‖ ≤ s :=
    (mul_le_mul_of_nonneg_left hzn (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K j))
        (norm_nonneg z)).trans hzs)
  have e1 : 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - (j : ℕ)) * ‖ScaledSup.toFun z‖ ≤ 1 :=
    calc 8 * (8 * B / r ^ 2) * (L : ℝ) ^ (K - (j : ℕ)) * ‖ScaledSup.toFun z‖
        = 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - (j : ℕ)) * ‖ScaledSup.toFun z‖) := by ring
      _ ≤ 8 * (8 * B / r ^ 2) * s := mul_le_mul_of_nonneg_left hx hK₂
      _ ≤ 1 := hs1
  obtain ⟨hrow, -⟩ := hS.chart_towerStepUnits_expField_eq hL hN hlog le_rfl hj e1
    (by linarith) (by linarith)
  exact congrFun hrow c

/-- **The rows of two steps have the same derivative at the flat field** (CMP 98 (130), (134) at
`U₀ = 1`; CMP 102b (45); at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed): on the layered space, the derivative at `0` of the retained
rows of the composite is the same for every step with the bundle (`fderiv_towerStepChart_zero_eq`
read through `eventuallyEq_chart_towerStepUnits_zero`). -/
theorem fderiv_chart_towerStepUnits_zero_eq (hS : IsStepChart L M₀ S r B) {M₀' : ℕ}
    {S' : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    {r' B' : ℝ} (hS' : IsStepChart L M₀' S' r' B') (hL : 2 ≤ L) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) (hN' : M₀' ≤ N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j) ↦
      -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) 0 =
      fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j) ↦
      -(I • localLog ℂ A (towerStepUnits S' (expField (ScaledSup.toFun z)) j c : A))) 0 := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toFun_layerCurlScaling (A := A) (L := L) Ω
  have hG : ∀ {M₁ : ℕ}
      {S₁ : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
      {r₁ B₁ : ℝ}, IsStepChart L M₁ S₁ r₁ B₁ → M₁ ≤ N →
      ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
        HasFDerivAt (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            towerStepChart S₁ (ScaledSup.toFun z) j c)
          ((ContinuousLinearMap.proj (R := ℂ)
              (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c.1).comp
            ((fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
              towerStepChart S₁ Y j) 0).comp T)) 0 := by
    intro M₁ S₁ r₁ B₁ h₁ hN₁ j c
    have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
    have hd : DifferentiableAt ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        towerStepChart S₁ Y j) (T 0) := by
      rw [_root_.map_zero]
      exact h₁.differentiableAt_towerStepChart hN₁ hj fun m _ hmK ↦ by
        rw [h₁.towerStepChart_zero hN₁ hmK]
        exact mem_ball_self h₁.pos
    have hc := (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c.1).hasFDerivAt.comp
        (0 : ScaledSup (layerCurlScaling A L K N Ω)) (hd.hasFDerivAt.comp 0 T.hasFDerivAt)
    rw [_root_.map_zero] at hc
    have e : ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c.1) ∘
          ((fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ towerStepChart S₁ Y j) ∘
            T)) = fun z ↦ towerStepChart S₁ (ScaledSup.toFun z) j c :=
      funext fun z ↦ by simp [hT]
    rwa [e] at hc
  rw [(hS.eventuallyEq_chart_towerStepUnits_zero hL hN Ω).fderiv_eq,
    (hS'.eventuallyEq_chart_towerStepUnits_zero hL hN' Ω).fderiv_eq]
  refine ContinuousLinearMap.ext fun v ↦ funext fun j ↦ funext fun c ↦ ?_
  rw [fderiv_apply_apply_of_differentiableAt (fun j c ↦ (hG hS hN j c).differentiableAt) v j c,
    fderiv_apply_apply_of_differentiableAt (fun j c ↦ (hG hS' hN' j c).differentiableAt) v j c,
    (hG hS hN j c).fderiv, (hG hS' hN' j c).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [hS.fderiv_towerStepChart_zero_eq hS' hN hN' (Nat.lt_succ_iff.1 j.2)]

/-- **Every retained row is differentiable on the T2 ball** (from lane BAL-P4's
`IsStepChart.exists_towerStepChart_cone` for `j < K` and `exists_towerStepUnits_last` for
`j = K`; at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is
owed), under the radius conditions of T2. -/
theorem differentiableAt_chart_towerStepUnits (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L)
    {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ) {ρlog ρT : ℝ}
    (hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y)
    (hρT0 : 0 < ρT) (hρT1 : ρT ≤ r / 8) (hρT2 : 4 * (8 * B / r ^ 2) * ρT ≤ 1)
    (hρT3 : 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 * ρT ≤
      1) (hρT4 : ρT ≤ ρlog) {z₀ : ScaledSup (layerCurlScaling A L K N Ω)} (hz₀ : ‖z₀‖ < ρT)
    (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) :
    DifferentiableAt ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) z₀ := by
  rcases Nat.lt_or_ge (j : ℕ) K with hj | hj
  · obtain ⟨ψ, h1, -⟩ := hS.exists_towerStepChart_cone hL hN hΩ hϱ rfl rfl rfl hρT0 hρT1 hρT2
      hρT3 hj c.1 (mem_retainedBonds.1 c.2).1
    exact (h1 z₀ hz₀).2.congr_of_eventuallyEq (h1 z₀ hz₀).1
  · have hjK : j = Fin.last K := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 j.2) hj)
    subst hjK
    obtain ⟨ψ, h1, -⟩ := exists_towerStepUnits_last S Ω hlog c.1
    exact (h1 z₀ (hz₀.trans_le hρT4)).2.congr_of_eventuallyEq (h1 z₀ (hz₀.trans_le hρT4)).1

end IsStepChart

variable (A L) in
/-- **T1 for a variable step: the composite of any step with the bundle is a layered chart**
(CMP 98 Proposition 4, (127), (130)–(135), in the form CMP 102b (44)–(46); at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T1′)): for `L ≥ 2`,
`r > 0`, `B ≥ 0` there are `ρ > 0`, `M ≥ 0` (depending on `d`, `L`, `r`, `B`, `A` only), `η ≥ 0`
(depending on `d`, `L`, `A` only) and `ϱ₀` such that for every normalised step `S` with
`IsStepChart L M₀ S r B`, every `ϱ ≥ ϱ₀`, every tower `M₀ ≤ N` with `2 (R + 1) ≤ L N`, depth `K`,
domain sequence of separation `ϱ` and complete axial order `o` without repetitions, the retained
rows `Φ z j c = -i log towerStepUnits S (exp (i z)) j c` and `H = towerFlatVariationalH` satisfy
`IsLayeredChart Φ H ρ M η`. Here `M = 2 L ρ`. Compiled sentences of Proposition 4 at `U₀ = 1`:
the analyticity (first sentence, jointly in the retained rows on the layered ball of (43)) and the
independence of the constants from the depth (last sentence); the linear part `Q_k(1)` of (134)
is the composite of the line sums for every step
(`IsStepChart.fderiv_chart_towerStepUnits_zero_eq`), so the flat `H` of the (0.4) chart is its
right inverse ((45)). WEAKER than the print: the
remainder bound (135) appears only as the bound `M` of (44) (a quadratic remainder by Cauchy in the
layered norm, not in the sup norm of (135)); the locality of the first sentence is T2-0, not part
of the predicate; reality is not asserted; the volume bound `2 (R + 1) ≤ L N` is that of the (0.4)
witness `isStepChart_stepNewAverageUnits` used for `H`. -/
theorem isLayeredChart_towerStepUnits [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r B → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
          IsLayeredChart (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
              (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
            -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A)))
            (towerFlatVariationalH A L K N Ω o) ρ M η := by
  obtain ⟨ρlog, hρlog0, hlog'⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hlog : ∀ y : A, ‖y‖ < ρlog → localLog ℂ A (NormedSpace.exp y) = y :=
    fun y hy ↦ hlog' y (mem_ball_zero_iff.2 hy)
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  obtain ⟨r₀, -, B₀, -, H₀⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 8 * B / r ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * K₂ * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      hK₂0) (pow_nonneg hL0.le _)) (by positivity)
  obtain ⟨ρT, hρT⟩ : ∃ ρT : ℝ,
      ρT = min (min (r / 8) (1 / (4 * K₂ + 1))) (min (1 / (C₃ + 1)) ρlog) := ⟨_, rfl⟩
  have hρT0 : 0 < ρT := by
    rw [hρT]
    exact lt_min (lt_min (by linarith) (one_div_pos.2 (by linarith)))
      (lt_min (one_div_pos.2 (by linarith)) hρlog0)
  have hρT1 : ρT ≤ r / 8 := by
    rw [hρT]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hρT2 : 4 * K₂ * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (4 * K₂ + 1) := by
      rw [hρT]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 4 * K₂ + 1)
    rw [mul_one_div_cancel (by linarith)] at h'
    nlinarith
  have hρT3 : C₃ * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (C₃ + 1) := by
      rw [hρT]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ C₃ + 1)
    rw [mul_one_div_cancel (by linarith)] at h'
    nlinarith
  have hρT4 : ρT ≤ ρlog := by
    rw [hρT]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρT (min (1 / ((8 * K₂ + 1) * L))
      (min (r / (8 * L)) (ρlog / (4 * L)))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    refine lt_min hρT0 (lt_min (one_div_pos.2 (by positivity)) (lt_min (by positivity)
      (by positivity)))
  have hρρT : ρ ≤ ρT := by
    rw [hρ]
    exact min_le_left _ _
  have hρ1 : 8 * (8 * B / r ^ 2) * L * ρ ≤ 1 := by
    have h : ρ ≤ 1 / ((8 * K₂ + 1) * L) := by
      rw [hρ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (8 * K₂ + 1) * L)
    rw [mul_one_div_cancel (by positivity)] at h'
    rw [← hK₂]
    nlinarith [mul_nonneg hL0.le hρ0.le]
  have hρ2 : 8 * L * ρ ≤ r := by
    have h : ρ ≤ r / (8 * L) := by
      rw [hρ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hρ3 : 2 * L * ρ < ρlog := by
    have h : ρ ≤ ρlog / (4 * L) := by
      rw [hρ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [mul_pos hL0 hρ0]
  refine ⟨ρ, hρ0, 2 * L * ρ, by positivity, η', hη',
    max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN hNg o ho ho' ↦ ?_⟩
  have hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  obtain ⟨hri, -, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  have hS₀ := H₀ N hNg
  have hΦ₀ : (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (retainedBonds L N K Ω) (ScaledSup.toFun Z)) =
      fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j) ↦
        -(I • localLog ℂ A (towerStepUnits (fun M ↦ stepNewAverageUnits contourFamily L M 1)
          (expField (ScaledSup.toFun z)) j c : A)) :=
    funext fun Z ↦ structureNewCoordC_one_eq_towerStepUnits contourFamily
      (retainedBonds L N K Ω) (ScaledSup.toFun Z)
  have hdiff : DifferentiableOn ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
      (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
        -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A)))
      (ball 0 ρ) := fun z hz ↦
    (differentiableAt_pi.2 fun j ↦ differentiableAt_pi.2 fun c ↦
      hS.differentiableAt_chart_towerStepUnits hL hN hΩ hϱ' hlog hρT0 hρT1
        (by rw [← hK₂]; exact hρT2) (by rw [← hK₂, ← hC₃]; exact hρT3) hρT4
        ((mem_ball_zero_iff.1 hz).trans_le hρρT) j c).differentiableWithinAt
  exact
    { pos := hρ0
      analyticOnNhd := hdiff.analyticOnNhd_of_finiteDimensional isOpen_ball
      norm_le := fun z hz ↦ by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
          (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
        obtain ⟨Zc, -, -, hTn, hrow⟩ := hS.exists_cut_chart_towerStepUnits_eq hL hN hΩ hϱ' hlog
          hρ1 hρ2 hρ3 z (mem_ball_zero_iff.1 hz).le j c
        calc _ = ‖towerStepChart S Zc j c‖ := congrArg norm hrow
          _ ≤ ‖towerStepChart S Zc j‖ := norm_le_pi_norm _ _
          _ ≤ 2 * L * ‖z‖ := hTn
          _ ≤ 2 * L * ρ := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le (by positivity)
      map_zero := by
        funext j c
        have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
        obtain ⟨hrow, -⟩ := hS.chart_towerStepUnits_expField_eq hL hN hlog
          (Y := (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)) (e := 0) norm_zero.le hj
          (by rw [mul_zero]; exact zero_le_one) (by rw [mul_zero]; exact hr.le)
          (by rw [mul_zero]; exact hρlog0)
        change -(I • localLog ℂ A (towerStepUnits S
          (expField (ScaledSup.toFun (0 : ScaledSup (layerCurlScaling A L K N Ω)))) j c : A)) = 0
        rw [ScaledSup.toFun_zero, congrFun hrow c, hS.towerStepChart_zero hN hj]
        rfl
      fderiv_apply_H := fun w ↦ by
        rw [hS.fderiv_chart_towerStepUnits_zero_eq hS₀ hL hN le_rfl Ω]
        have h := hri w
        rwa [hΦ₀] at h
      norm_H_le := hHn }

namespace IsStepChart

variable {M₀ : ℕ}
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **T1 for one step chart** (the quantifier order of the tower route; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T1′)):
`∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀, ∀ ϱ ≥ ϱ₀, ∀ N K Mc Ω`, domain sequence, `M₀ ≤ N`,
`2 (R + 1) ≤ L N`, complete axial order ⟹ `IsLayeredChart Φ H ρ M η`
(`isLayeredChart_towerStepUnits`). -/
theorem isLayeredChart [Nonempty ι] [FiniteDimensional ℂ A] (hS : IsStepChart L M₀ S r B)
    (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
          IsLayeredChart (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
              (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
            -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A)))
            (towerFlatVariationalH A L K N Ω o) ρ M η := by
  have hr := hS.pos
  have hB : 0 ≤ B := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M₀ ≤ M ∧ 0 < M := ⟨M₀ + 1, by omega, by omega⟩
    have : NeZero M := ⟨hM.2.ne'⟩
    exact nonneg_of_forall_mem_ball_zero hr (hS.norm_le M hM.1)
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, H⟩ := isLayeredChart_towerStepUnits (ι := ι) A L hL hr hB
  exact ⟨ρ, hρ, M, hM, η, hη, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN hNg o ho ho' ↦
    H M₀ S hS ϱ hϱ N K Mc Ω hΩ hN hNg o ho ho'⟩

end IsStepChart

variable (A L) in
/-- **Witness of T1 at (0.4)** (CMP 109 (0.4); at the flat background (`U₀ = 1`), the §F use of
CMP 102b; the regular-background form is owed): the `IsLayeredChart` half of
`isLayeredChart_structureNewCoordC` re-derived from T1 for a variable step at the step
`S M = stepNewAverageUnits contourFamily L M 1` (a step chart at the threshold `N` under the volume
bound, `isStepChart_stepNewAverageUnits`), through `structureNewCoordC_one_eq_towerStepUnits`. The
chart is the carrier's (0.4) chart of the retained rows, a non-linear step. -/
theorem isLayeredChart_structureNewCoordC_of_isStepChart [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        IsLayeredChart (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          (towerFlatVariationalH A L K N Ω o) ρ M η := by
  obtain ⟨r₀, hr₀, B₀, hB₀, H₀⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, H⟩ := isLayeredChart_towerStepUnits (ι := ι) A L hL hr₀ hB₀
  refine ⟨ρ, hρ, M, hM, η, hη, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hNg o ho ho' ↦ ?_⟩
  have hΦ₀ : (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (retainedBonds L N K Ω) (ScaledSup.toFun Z)) =
      fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
          (c : retainedBonds L N K Ω j) ↦
        -(I • localLog ℂ A (towerStepUnits (fun M ↦ stepNewAverageUnits contourFamily L M 1)
          (expField (ScaledSup.toFun z)) j c : A)) :=
    funext fun Z ↦ structureNewCoordC_one_eq_towerStepUnits contourFamily
      (retainedBonds L N K Ω) (ScaledSup.toFun Z)
  rw [hΦ₀]
  exact H N _ (H₀ N hNg) ϱ hϱ N K Mc Ω hΩ le_rfl hNg o ho ho'

end LatticeGauge
