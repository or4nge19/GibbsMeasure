/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLayeredChart

/-!
# T1 for a variable step on every torus: no volume bound

T. Bałaban, CMP 98 (1985) 17, §D, Proposition 4 ((127), (130)–(135)), in the form CMP 102 (1985)
277, (44)–(46): at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background
form is owed (T1′). `isLayeredChart_towerStepUnits` assumes `2 (R + 1) ≤ L N`
(`R = coarsePlaquetteRadius`; for `L ≥ 2` this is `N ≥ 4 d + 7`) only to compare the linear part
of the composite with that of the (0.4) STEP, which is a step chart under that bound only. Here
the linear part of the composite of any step with the bundle is computed directly: on every level
it is the complexified block-sum average of the (0.4) tower at the flat field
(`IsStepChart.fderiv_towerStepChart_zero_apply`: the chain rule, (s2) and the one-step line-sum
formula `stepBlockSumAverage_one_coe`), which is the derivative of the (0.4) CHART on every torus
(`fderiv_towerNewCoordC_one`, `fderiv_structureNewCoordC_one_layer`, no volume bound). So T1 holds
on every torus `N ≥ M₀` (`isLayeredChart_towerStepUnits_of_le`; the proof chooses the constants
as that of `isLayeredChart_towerStepUnits`).

## Main statements

* `stepBlockSumAverage_one_coe`: one step of the block-sum average at the flat field is `L^{-d}`
  times the line sums of the block (CMP 98 (124) at `U = 1`, one blocking).
* `IsStepChart.fderiv_towerStepChart_zero_apply`: the linear part at `0` of the logarithmic
  composite of level `i` is `Q^B_i(1)` complexified, for every step with the bundle.
* `IsStepChart.fderiv_chart_towerStepUnits_zero_apply`: the same for the retained rows on the
  layered space.
* `isLayeredChart_towerStepUnits_of_le`, `IsStepChart.isLayeredChart_of_le`: T1 without
  `2 (R + 1) ≤ L N`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable {L : ℕ} [NeZero L]

/-- **One step of the block-sum average at the flat field is the line sums** (CMP 98 (124) at
`U = 1`, one blocking; CMP 99 (1985), 389, (3.15)): for the contour family `contourFamily`, on the
torus of side `L M`, `Q^B(1) W (c) = L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} W(x + t e_μ, μ)`, `μ` the
direction of `c` (`towerBlockSumAverage_one_coe` at depth `1`). -/
theorem stepBlockSumAverage_one_coe {M : ℕ} [NeZero M]
    (W : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) W c :
      A) = ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, (W ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) := by
  have h := towerBlockSumAverage_one_coe (ι := ι) (A := A) (L := L) (N := M) (K := 1) (i := 0)
    (Nat.zero_le 1) W c
  have e : (towerBlockSumAverage (L := L) (N := M) (K := 1) contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L M 1)) ι → unitary A) 0 W c : A) =
      (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) W c :
        A) := by
    rw [towerBlockSumAverage_of_lt (L := L) (N := M) (K := 1) contourFamily 1 Nat.zero_lt_one]
    change (stepBlockSumAverage (L := L) (M := M) contourFamily
      (levelFieldN A L M 1 (1 : LatticeLink (ι → ZMod (towerSize L M 1)) ι → unitary A) 1)
      (towerBlockSumAverage (L := L) (N := M) (K := 1) contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L M 1)) ι → unitary A) 1 W) c : A) = _
    rw [levelFieldN_one, towerBlockSumAverage_self]
    rfl
  refine e.symm.trans (h.trans ?_)
  congr 1
  · rw [Nat.sub_zero, mul_one]
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : towerIndex L M 1 0 x = torusBlockIndex L M x :=
      towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := M) 0 x
    have hiff : Multiscale.blockCorner L (1 - 0) x = towerCorner L M 1 0 c.site ↔
        torusBlockIndex L M x = c.site := by
      rw [blockCorner_eq_towerCorner_towerIndex (Nat.zero_le 1) x]
      exact ((towerCorner_injective (ι := ι) (L := L) (N := M) (K := 1)
        (Nat.zero_le 1)).eq_iff).trans (Iff.of_eq (congrArg (· = c.site) hx))
    by_cases hc : torusBlockIndex L M x = c.site
    · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
      exact Finset.sum_congr (by simp) fun t _ ↦ rfl
    · rw [ite_eq_right (mt hiff.1 hc), ite_eq_right hc]

namespace IsStepChart

variable {M₀ : ℕ}
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **The linear part of the composite of any step with the bundle is the block-sum average of
(0.4) at the flat field** (CMP 98 (124), (130), (134) at `U₀ = 1`; CMP 99 (1985), 389, (3.15);
at the flat background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed):
for `M₀ ≤ N`, every level `i ≤ K` and every complex field `Z` of the finest torus,
`D_i Z = Q^B_i(1) (ℜ Z) + i Q^B_i(1) (ℑ Z)`, `D_i` the derivative at `0` of the logarithmic
composite of level `i`. No volume bound: decreasing induction with the chain rule at `0`
(`IsStepChart.fderiv_towerStepChart_of_lt`), (s2) and `stepBlockSumAverage_one_coe`. This is the
derivative of the (0.4) chart (`fderiv_towerNewCoordC_one`). -/
theorem fderiv_towerStepChart_zero_apply (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) {i : ℕ} (hi : i ≤ K) (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ towerStepChart S Y i) 0 Z =
      fun c ↦ (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
          (fun l ↦ realPart (Z l)) c : A) +
        I • (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
          (fun l ↦ imaginaryPart (Z l)) c : A) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [fderiv_towerStepChart_self, towerBlockSumAverage_self]
    funext c
    exact (realPart_add_I_smul_imaginaryPart (Z c)).symm
  | of_succ i hiK ih =>
    have hM : M₀ ≤ towerSize L N i := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
    have h0 : ∀ m, i < m → m ≤ K →
        towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) m ∈ ball 0 r :=
      fun m _ hmK ↦ by
        rw [hS.towerStepChart_zero hN hmK]
        exact mem_ball_self hS.pos
    have e1 : (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i + 1) :
        LatticeLink (ι → ZMod (L * towerSize L N i)) ι → A) = 0 :=
      hS.towerStepChart_zero hN (Nat.succ_le_of_lt hiK)
    have hfun : fderiv ℂ (stepChart S (towerSize L N i))
          (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i + 1)) =
        fderiv ℂ (stepChart S (towerSize L N i)) 0 :=
      congrArg (fderiv ℂ (stepChart S (towerSize L N i))) e1
    rw [hS.fderiv_towerStepChart_of_lt hN hiK h0, ContinuousLinearMap.comp_apply]
    refine (congrArg (fderiv ℂ (stepChart S (towerSize L N i))
      (towerStepChart S (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (i + 1))) ih).trans ?_
    rw [hfun]
    funext c
    have hstep : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A) =
          ((L : ℝ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L (towerSize L N i) x = c.site),
              ∑ t ∈ range L, (towerBlockSumAverage contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1) Y
                (⟨x + t • Pi.single c.dir 1, c.dir⟩ :
                  LatticeLink (ι → ZMod (L * towerSize L N i)) ι) : A) := fun Y ↦ by
      rw [towerBlockSumAverage_of_lt contourFamily 1 hiK]
      change (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
        (levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1))
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1) Y) c : A) = _
      rw [levelFieldN_one]
      exact stepBlockSumAverage_one_coe (M := towerSize L N i) _ c
    have hc : ((L : ℂ) ^ Fintype.card ι)⁻¹ = ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    refine (hS.fderiv_zero _ hM _ c).trans ?_
    rw [hstep, hstep]
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [hc, smul_add, smul_comm ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) I, Complex.coe_smul,
      Complex.coe_smul]

/-- **The retained rows of the composite of any step with the bundle have the linear part of the
(0.4) chart** (CMP 98 (130), (134) at `U₀ = 1`; CMP 102b (45), (157); at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): on the layered space,
the derivative at `0` of the retained rows is, row by row, `Q^B_j(1)` complexified — the right
side of `fderiv_structureNewCoordC_one_layer` — on every torus `N ≥ M₀`
(`fderiv_towerStepChart_zero_apply` read through `eventuallyEq_chart_towerStepUnits_zero`). -/
theorem fderiv_chart_towerStepUnits_zero_apply (hS : IsStepChart L M₀ S r B) (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (v : ScaledSup (layerCurlScaling A L K N Ω)) :
    fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j) ↦
      -(I • localLog ℂ A (towerStepUnits S (expField (ScaledSup.toFun z)) j c : A))) 0 v =
      fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
        (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
            (fun l ↦ realPart (ScaledSup.toFun v l)) c.1 : A) +
          I • (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j
            (fun l ↦ imaginaryPart (ScaledSup.toFun v l)) c.1 : A) := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toFun_layerCurlScaling (A := A) (L := L) Ω
  have hG : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      HasFDerivAt (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          towerStepChart S (ScaledSup.toFun z) j c)
        ((ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c.1).comp
          ((fderiv ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
            towerStepChart S Y j) 0).comp T)) 0 := by
    intro j c
    have hj : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2
    have hd : DifferentiableAt ℂ (fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        towerStepChart S Y j) (T 0) := by
      rw [_root_.map_zero]
      exact hS.differentiableAt_towerStepChart hN hj fun m _ hmK ↦ by
        rw [hS.towerStepChart_zero hN hmK]
        exact mem_ball_self hS.pos
    have hc := (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c.1).hasFDerivAt.comp
        (0 : ScaledSup (layerCurlScaling A L K N Ω)) (hd.hasFDerivAt.comp 0 T.hasFDerivAt)
    rw [_root_.map_zero] at hc
    have e : ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ A) c.1) ∘
          ((fun Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ towerStepChart S Y j) ∘
            T)) = fun z ↦ towerStepChart S (ScaledSup.toFun z) j c :=
      funext fun z ↦ by simp [hT]
    rwa [e] at hc
  rw [(hS.eventuallyEq_chart_towerStepUnits_zero hL hN Ω).fderiv_eq]
  funext j c
  rw [fderiv_apply_apply_of_differentiableAt (fun j c ↦ (hG j c).differentiableAt) v j c,
    (hG j c).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [hS.fderiv_towerStepChart_zero_apply hN (Nat.lt_succ_iff.1 j.2), hT]

end IsStepChart

variable (A L) in
/-- **T1 for a variable step on every torus** (CMP 98 Proposition 4, (127), (130)–(135), in the
form CMP 102b (44)–(46); at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed (T1′)): `isLayeredChart_towerStepUnits` without the volume bound
`2 (R + 1) ≤ L N` (the constants chosen as in its proof): for `L ≥ 2`, `r > 0`, `B ≥ 0` there
are `ρ > 0`, `M ≥ 0` (depending on `d`, `L`, `r`, `B`, `A` only), `η ≥ 0` (depending on `d`, `L`,
`A` only) and
`ϱ₀` such that for every normalised step `S` with `IsStepChart L M₀ S r B`, every `ϱ ≥ ϱ₀`, every
tower `M₀ ≤ N`, depth `K`, domain sequence of separation `ϱ` and complete axial order `o` without
repetitions, the retained rows `Φ z j c = -i log towerStepUnits S (exp (i z)) j c` and
`H = towerFlatVariationalH` satisfy `IsLayeredChart Φ H ρ M η`. The linear part `Q_k(1)` of (134)
is the block-sum average of (0.4) for every step on every torus
(`IsStepChart.fderiv_chart_towerStepUnits_zero_apply`), so the flat `H` is its right inverse
((45), `exists_rightInverse_towerFlatVariationalH`, no volume bound). WEAKER than the print, as
`isLayeredChart_towerStepUnits`: the remainder bound (135) appears only as the bound `M` of (44);
the locality of the first sentence is T2-0; reality is not asserted. -/
theorem isLayeredChart_towerStepUnits_of_le [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ (M₀ : ℕ)
      (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ),
      IsStepChart L M₀ S r B → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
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
    fun M₀ S hS ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦ ?_⟩
  have hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  obtain ⟨hri, -, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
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
        rw [hS.fderiv_chart_towerStepUnits_zero_apply hL hN Ω]
        have h := hri w
        rwa [fderiv_structureNewCoordC_one_layer A contourFamily N K Ω (retainedBonds L N K Ω)]
          at h
      norm_H_le := hHn }

namespace IsStepChart

variable {M₀ : ℕ}
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **T1 for one step chart on every torus** (the quantifier order of the tower route; at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed (T1′)):
`IsStepChart.isLayeredChart` without `2 (R + 1) ≤ L N`
(`isLayeredChart_towerStepUnits_of_le`). -/
theorem isLayeredChart_of_le [Nonempty ι] [FiniteDimensional ℂ A] (hS : IsStepChart L M₀ S r B)
    (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → M₀ ≤ N →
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
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, H⟩ := isLayeredChart_towerStepUnits_of_le (ι := ι) A L hL hr hB
  exact ⟨ρ, hρ, M, hM, η, hη, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦
    H M₀ S hS ϱ hϱ N K Mc Ω hΩ hN o ho ho'⟩

end IsStepChart

end LatticeGauge
