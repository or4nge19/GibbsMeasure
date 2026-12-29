/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StripMap
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The strip map is bijective in the cutoff case

`YM3/YM3_main.tex` (upstream `5d883a6`), lem II-26-71 and its proof, L44440–44513: "Fix
`0 < δ ≤ 1`, a smooth cutoff `ϑ_co` … In the cutoff case assume `8‖ϑ′_co‖_∞|H| ≤ δ` … For a
global substitution we also need a unique preimage of every group element; the following
contraction supplies it. … the cutoff has Lipschitz constant `2‖ϑ′_co‖_∞/δ` … `T_W` is a
contraction with constant at most `1/2`. It has a unique fixed point on the complete metric space
`G`. Thus `Ψ_H` is bijective." On the unitaries of a C⋆-algebra (`StripMap`):

* `stripCutoffSlope`: `‖ϑ′_co‖_∞`, the sup norm of the derivative of the cutoff `stripCutoff`;
  `abs_stripCutoff_sub_le` (`ϑ_co` is `‖ϑ′_co‖_∞`-Lipschitz), `three_le_stripCutoffSlope` ("Moreover
  `‖ϑ′_co‖_∞ ≥ 3`");
* `abs_stripAngle_sub_le`: **the cutoff angle is `2c/δ`-Lipschitz** for a `c`-Lipschitz cutoff
  equal to `1` on `[5/3, ∞)` and `0 < δ ≤ 1` (the source's argument: `‖W - 1‖ = 2 sin(φ/2)` for
  the group angle `φ = ‖log W‖`, and `sin` grows at rate `≥ 1/2` up to the transition angle
  `5δ/3 ≤ 5/3 < 2π/3`; `sub_le_two_mul_sin_sub_sin`, `norm_sub_one_eq_two_mul_sin`);
* `bijective_stripMap_of_abs_sub_le`: `Ψ_H` is bijective whenever its angle is `K`-Lipschitz with
  `K‖H‖ < 1` (the contraction `T_W(W′) = W e^{-iH} e^{iθ(W′)H}` on the complete unitary group);
* `bijective_stripMap_stripAngle_stripCutoff`: **lem II-26-71, bijectivity in the cutoff case**
  under the source's `0 < δ ≤ 1`, `8‖ϑ′_co‖_∞‖H‖ ≤ δ`;
  `stripMap_stripMapInv_stripAngle_stripCutoff`, `stripMapInv_stripMap_stripAngle_stripCutoff`
  (`Ψ_H⁻¹` is the inverse); `norm_le_of_stripCutoff` ("so `|H| ≤ 1/24`").

NOT here (owed, lgt Divergences YM3-HIST-GAPS item 3): the smoothness of `Ψ_H⁻¹`, the Haar Jacobian
(eq:strip-bond-jacobian) and `||f_H(A′)| - |A′|| ≤ θ|H|` of lem II-26-71.
-/

@[expose] public section

open Complex selfAdjoint Unitary
open scoped Real NNReal Topology

namespace LatticeGauge.LargeField

/-! ### The slope of the cutoff -/

/-- **The slope of the cutoff** `‖ϑ′_co‖_∞ = sup_s |ϑ′_co(s)|` (YM3_main.tex L44443). -/
noncomputable def stripCutoffSlope : ℝ :=
  ⨆ s, |deriv stripCutoff s|

/-- The cutoff is locally constant off `[-5/3, 5/3]`: its derivative vanishes there. -/
theorem deriv_stripCutoff_of_lt {s : ℝ} (hs : 5 / 3 < |s|) : deriv stripCutoff s = 0 := by
  have h : stripCutoff =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    have hev : ∀ᶠ y in 𝓝 s, 5 / 3 < |y| :=
      continuous_abs.continuousAt.eventually (lt_mem_nhds hs)
    filter_upwards [hev] with y hy using stripCutoff_eq_one hy.le
  rw [h.deriv_eq, deriv_const]

theorem hasCompactSupport_abs_deriv_stripCutoff :
    HasCompactSupport fun s ↦ |deriv stripCutoff s| := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun s hs ↦ ?_
  have h2 : 2 < |s| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      exact hs
  rw [deriv_stripCutoff_of_lt (by linarith), abs_zero]

theorem bddAbove_range_abs_deriv_stripCutoff :
    BddAbove (Set.range fun s ↦ |deriv stripCutoff s|) :=
  Continuous.bddAbove_range_of_hasCompactSupport
    ((contDiff_stripCutoff (k := 1)).continuous_deriv le_rfl).abs
    hasCompactSupport_abs_deriv_stripCutoff

theorem abs_deriv_stripCutoff_le (s : ℝ) : |deriv stripCutoff s| ≤ stripCutoffSlope :=
  le_ciSup bddAbove_range_abs_deriv_stripCutoff s

theorem stripCutoffSlope_nonneg : 0 ≤ stripCutoffSlope :=
  (abs_nonneg _).trans (abs_deriv_stripCutoff_le 0)

/-- **The cutoff is `‖ϑ′_co‖_∞`-Lipschitz** (the mean value theorem). -/
theorem abs_stripCutoff_sub_le (x y : ℝ) :
    |stripCutoff x - stripCutoff y| ≤ stripCutoffSlope * |x - y| := by
  have hd : Differentiable ℝ stripCutoff :=
    (contDiff_stripCutoff (k := 1)).differentiable one_ne_zero
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := stripCutoff) (C := stripCutoffSlope)
    (fun z _ ↦ hd z) (fun z _ ↦ by rw [Real.norm_eq_abs]; exact abs_deriv_stripCutoff_le z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- **`‖ϑ′_co‖_∞ ≥ 3`** (YM3_main.tex L44507: "Moreover `‖ϑ′_co‖_∞ ≥ 3`"): the cutoff rises by
`1` on an interval of length `1/3`. -/
theorem three_le_stripCutoffSlope : 3 ≤ stripCutoffSlope := by
  have hd : Differentiable ℝ stripCutoff :=
    (contDiff_stripCutoff (k := 1)).differentiable one_ne_zero
  obtain ⟨ξ, -, hξ⟩ := exists_deriv_eq_slope stripCutoff (by norm_num : (4 / 3 : ℝ) < 5 / 3)
    hd.continuous.continuousOn hd.differentiableOn
  rw [stripCutoff_eq_one (by rw [abs_of_pos (by norm_num)]), stripCutoff_eq_zero
    (by rw [abs_of_pos (by norm_num)])] at hξ
  have h3 : deriv stripCutoff ξ = 3 := by rw [hξ]; norm_num
  have := abs_deriv_stripCutoff_le ξ
  rw [h3, abs_of_pos (by norm_num)] at this
  exact this

/-! ### The cutoff angle is Lipschitz -/

/-- **The sine grows at rate at least `1/2` on `[0, 5/6]`**: `a - b ≤ 2 (sin a - sin b)` for
`0 ≤ b ≤ a ≤ 5/6` (`cos ≥ cos(π/3) = 1/2` there; YM3_main.tex L44503–44505: "on its nonconstant
interval the derivative of `2 arcsin(s/2)` is less than `2`"). -/
theorem sub_le_two_mul_sin_sub_sin {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 5 / 6) :
    a - b ≤ 2 * (Real.sin a - Real.sin b) := by
  have hmono : MonotoneOn (fun t ↦ 2 * Real.sin t - t) (Set.Icc 0 (5 / 6)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hcos : 1 / 2 ≤ Real.cos t := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1.le (by linarith [Real.pi_gt_three])
        (by linarith [ht.2, Real.pi_gt_three])
    have hd : deriv (fun t ↦ 2 * Real.sin t - t) t = 2 * Real.cos t - 1 :=
      (((Real.hasDerivAt_sin t).const_mul 2).sub (hasDerivAt_id' t)).deriv
    rw [hd]
    linarith
  have h := hmono ⟨hb, hba.trans ha⟩ ⟨hb.trans hba, ha⟩ hba
  simp only at h
  linarith

variable {A : Type*} [CStarAlgebra A]

/-- **The chordal distance is twice the sine of half the group angle**: `‖W - 1‖ = 2 sin(φ/2)`,
`φ = ‖log W‖`, on the logarithmic domain `‖W - 1‖ < 2` (`2(1 - cos φ) = ‖W - 1‖²`). -/
theorem norm_sub_one_eq_two_mul_sin {W : unitary A} (hW : ‖(W - 1 : A)‖ < 2) :
    ‖(W - 1 : A)‖ = 2 * Real.sin (‖argSelfAdjoint W‖ / 2) := by
  have h := Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint hW
  have hπ := Unitary.norm_argSelfAdjoint_le_pi W
  have hs : 0 ≤ Real.sin (‖argSelfAdjoint W‖ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : Real.cos ‖argSelfAdjoint W‖ = 1 - 2 * Real.sin (‖argSelfAdjoint W‖ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (‖argSelfAdjoint W‖ / 2)
    rw [show 2 * (‖argSelfAdjoint W‖ / 2) = ‖argSelfAdjoint W‖ by ring] at h2
    nlinarith [Real.sin_sq_add_cos_sq (‖argSelfAdjoint W‖ / 2)]
  have hsq : ‖(W - 1 : A)‖ ^ 2 = (2 * Real.sin (‖argSelfAdjoint W‖ / 2)) ^ 2 := by
    rw [← h, hcos]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The cutoff angle through a reduced group angle**: for a cutoff equal to `1` on `[5/3, ∞)` and
`0 < δ ≤ 1`, every unitary `W` has an angle `ψ ∈ [0, 5δ/3]` with `θ(W) = ϑ(ψ/δ)` and
`2 sin(ψ/2) = min(‖W - 1‖, 2 sin(5δ/6))` (`ψ = min(‖log W‖, 5δ/3)`, and `5δ/3` off the
logarithmic domain, where `θ = 1`). -/
theorem exists_stripAngle_eq {ϑ : ℝ → ℝ} (hϑ : ∀ s, 5 / 3 ≤ s → ϑ s = 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (W : unitary A) :
    ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ ≤ 5 * δ / 3 ∧ stripAngle ϑ δ W = ϑ (ψ / δ) ∧
      2 * Real.sin (ψ / 2) = min ‖(W - 1 : A)‖ (2 * Real.sin (5 * δ / 3 / 2)) := by
  have hstar : ϑ (5 * δ / 3 / δ) = 1 :=
    hϑ _ (by rw [show 5 * δ / 3 / δ = 5 / 3 by field_simp])
  have hπ2 : 5 * δ / 3 / 2 ≤ π / 2 := by linarith [Real.pi_gt_three]
  by_cases hW : ‖(W - 1 : A)‖ < 2
  · have hφπ := Unitary.norm_argSelfAdjoint_le_pi W
    have hn := norm_sub_one_eq_two_mul_sin hW
    have hθ : stripAngle ϑ δ W = ϑ (‖argSelfAdjoint W‖ / δ) := by
      rw [stripAngle, ite_eq_left hW]
    rcases le_total ‖argSelfAdjoint W‖ (5 * δ / 3) with h | h
    · refine ⟨‖argSelfAdjoint W‖, norm_nonneg _, h, hθ, ?_⟩
      rw [← hn, min_eq_left]
      rw [hn]
      have := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [norm_nonneg (argSelfAdjoint W), Real.pi_pos] :
          -(π / 2) ≤ ‖argSelfAdjoint W‖ / 2) hπ2
        (by linarith : ‖argSelfAdjoint W‖ / 2 ≤ 5 * δ / 3 / 2)
      linarith
    · refine ⟨5 * δ / 3, by positivity, le_rfl, ?_, ?_⟩
      · rw [hθ, hstar, hϑ]
        rw [le_div_iff₀ hδ]
        linarith
      · rw [min_eq_right]
        rw [hn]
        have := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos] : -(π / 2) ≤ 5 * δ / 3 / 2) (by linarith :
            ‖argSelfAdjoint W‖ / 2 ≤ π / 2) (by linarith : 5 * δ / 3 / 2 ≤ ‖argSelfAdjoint W‖ / 2)
        linarith
  · refine ⟨5 * δ / 3, by positivity, le_rfl, ?_, ?_⟩
    · rw [stripAngle_of_two_le ϑ δ (not_lt.1 hW), hstar]
    · rw [min_eq_right]
      linarith [Real.sin_le_one (5 * δ / 3 / 2), not_lt.1 hW]

/-- **The cutoff angle is `2c/δ`-Lipschitz** (YM3_main.tex L44502–44505: "the cutoff has Lipschitz
constant `2‖ϑ′_co‖_∞/δ`"), for a `c`-Lipschitz cutoff equal to `1` on `[5/3, ∞)` and the source's
`0 < δ ≤ 1` (L44440). -/
theorem abs_stripAngle_sub_le {ϑ : ℝ → ℝ} {c : ℝ} (hϑc : ∀ x y, |ϑ x - ϑ y| ≤ c * |x - y|)
    (hϑ : ∀ s, 5 / 3 ≤ s → ϑ s = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (W₁ W₂ : unitary A) :
    |stripAngle ϑ δ W₁ - stripAngle ϑ δ W₂| ≤ 2 * c / δ * ‖(W₁ - W₂ : A)‖ := by
  obtain ⟨ψ₁, h01, h11, hθ1, hs1⟩ := exists_stripAngle_eq hϑ hδ hδ1 W₁
  obtain ⟨ψ₂, h02, h12, hθ2, hs2⟩ := exists_stripAngle_eq hϑ hδ hδ1 W₂
  have hc : 0 ≤ c := by
    have := hϑc 1 0
    rw [sub_zero, abs_one, mul_one] at this
    exact (abs_nonneg _).trans this
  have hψ : |ψ₁ - ψ₂| ≤ 2 * |2 * Real.sin (ψ₁ / 2) - 2 * Real.sin (ψ₂ / 2)| := by
    rcases le_total ψ₂ ψ₁ with h | h
    · have := sub_le_two_mul_sin_sub_sin (a := ψ₁ / 2) (b := ψ₂ / 2) (by linarith) (by linarith)
        (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have := sub_le_two_mul_sin_sub_sin (a := ψ₂ / 2) (b := ψ₁ / 2) (by linarith) (by linarith)
        (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have hmin : |2 * Real.sin (ψ₁ / 2) - 2 * Real.sin (ψ₂ / 2)| ≤ ‖(W₁ - W₂ : A)‖ := by
    rw [hs1, hs2]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right]
  rw [hθ1, hθ2]
  calc |ϑ (ψ₁ / δ) - ϑ (ψ₂ / δ)| ≤ c * |ψ₁ / δ - ψ₂ / δ| := hϑc _ _
    _ = c / δ * |ψ₁ - ψ₂| := by rw [← sub_div, abs_div, abs_of_pos hδ]; ring
    _ ≤ c / δ * (2 * ‖(W₁ - W₂ : A)‖) := by
      gcongr
      linarith
    _ = 2 * c / δ * ‖(W₁ - W₂ : A)‖ := by ring

/-! ### The contraction -/

/-- **The strip map is bijective when its angle is `K`-Lipschitz with `K‖H‖ < 1`** (YM3_main.tex
L44507–44513: "the equation `Ψ_H(W′) = W` is equivalent to `W′ = T_W(W′) := W e^{-iH} e^{iθ(W′)H}`
… `T_W` is a contraction … It has a unique fixed point on the complete metric space `G`. Thus
`Ψ_H` is bijective"), on the unitary group of a C⋆-algebra. -/
theorem bijective_stripMap_of_abs_sub_le {θ : unitary A → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ W₁ W₂, |θ W₁ - θ W₂| ≤ K * ‖(W₁ - W₂ : A)‖) {H : selfAdjoint A}
    (hH : K * ‖H‖ < 1) : Function.Bijective (stripMap θ H) := by
  have : CompleteSpace (unitary A) := isClosed_unitary.completeSpace_coe
  have hinv (x : selfAdjoint A) : expUnitary (-x) = (expUnitary x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (expUnitary_neg_mul_expUnitary x)
  rw [Function.bijective_iff_existsUnique]
  intro W
  let T : unitary A → unitary A := fun W' ↦ W * expUnitary (-H) * expUnitary (θ W' • H)
  have hcon : ContractingWith ⟨K * ‖H‖, by positivity⟩ T := by
    refine ⟨by exact_mod_cast hH, LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_⟩
    simp only [T, Subtype.dist_eq, dist_eq_norm, Submonoid.coe_mul]
    rw [← mul_sub, ← Submonoid.coe_mul, CStarRing.norm_coe_unitary_mul]
    calc ‖(expUnitary (θ W₁ • H) : A) - expUnitary (θ W₂ • H)‖ ≤ ‖θ W₁ • H - θ W₂ • H‖ :=
          selfAdjoint.norm_expUnitary_sub_expUnitary_le _ _
      _ = |θ W₁ - θ W₂| * ‖H‖ := by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ K * ‖(W₁ - W₂ : A)‖ * ‖H‖ := by gcongr; exact hθ W₁ W₂
      _ = K * ‖H‖ * ‖(W₁ - W₂ : A)‖ := by ring
  have hiff (W' : unitary A) : stripMap θ H W' = W ↔ T W' = W' := by
    constructor
    · intro h
      simp only [T]
      rw [← h, stripMap, neg_smul, hinv, hinv]
      group
    · intro h
      calc stripMap θ H W' = W' * expUnitary (-θ W' • H) * expUnitary H := rfl
        _ = T W' * expUnitary (-θ W' • H) * expUnitary H := by rw [h]
        _ = W := by
          simp only [T]
          rw [neg_smul, hinv, hinv]
          group
  exact ⟨ContractingWith.fixedPoint T hcon, (hiff _).2 (ContractingWith.fixedPoint_isFixedPt hcon),
    fun W' hW' ↦ ContractingWith.fixedPoint_unique hcon ((hiff W').1 hW')⟩

/-- **Lemma II-26-71, bijectivity in the cutoff case** (YM3_main.tex L44440–44513): for
`0 < δ ≤ 1` and `8‖ϑ′_co‖_∞‖H‖ ≤ δ`, the strip map `Ψ_H` of the cutoff angle
`θ = ϑ_co(|log ·|/δ)` is a bijection of the unitary group (the angle is `2‖ϑ′_co‖_∞/δ`-Lipschitz,
`abs_stripAngle_sub_le`, so `T_W` contracts with constant `≤ 1/4`). -/
theorem bijective_stripMap_stripAngle_stripCutoff {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {H : selfAdjoint A} (hH : 8 * stripCutoffSlope * ‖H‖ ≤ δ) :
    Function.Bijective (stripMap (stripAngle stripCutoff δ) H) := by
  have hc := stripCutoffSlope_nonneg
  refine bijective_stripMap_of_abs_sub_le (K := 2 * stripCutoffSlope / δ) (by positivity)
    (abs_stripAngle_sub_le abs_stripCutoff_sub_le (fun s hs ↦ stripCutoff_eq_one
      (by rw [abs_of_nonneg (by linarith)]; exact hs)) hδ hδ1) ?_
  rw [div_mul_eq_mul_div, div_lt_one hδ]
  linarith

/-- **`Ψ_H⁻¹` is a right inverse in the cutoff case** (`stripMapInv` at a bijective strip map). -/
theorem stripMap_stripMapInv_stripAngle_stripCutoff {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {H : selfAdjoint A} (hH : 8 * stripCutoffSlope * ‖H‖ ≤ δ) (W : unitary A) :
    stripMap (stripAngle stripCutoff δ) H (stripMapInv (stripAngle stripCutoff δ) H W) = W :=
  stripMap_stripMapInv ((bijective_stripMap_stripAngle_stripCutoff hδ hδ1 hH).existsUnique W)

/-- **`Ψ_H⁻¹` is a left inverse in the cutoff case.** -/
theorem stripMapInv_stripMap_stripAngle_stripCutoff {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {H : selfAdjoint A} (hH : 8 * stripCutoffSlope * ‖H‖ ≤ δ) (W : unitary A) :
    stripMapInv (stripAngle stripCutoff δ) H (stripMap (stripAngle stripCutoff δ) H W) = W :=
  stripMapInv_stripMap (bijective_stripMap_stripAngle_stripCutoff hδ hδ1 hH) W

/-- **The shift is small** (YM3_main.tex L44507: "Moreover `‖ϑ′_co‖_∞ ≥ 3`, so `|H| ≤ 1/24`"):
`8‖ϑ′_co‖_∞‖H‖ ≤ δ ≤ 1` gives `‖H‖ ≤ 1/24`. -/
theorem norm_le_of_stripCutoff {δ : ℝ} (hδ1 : δ ≤ 1) {H : selfAdjoint A}
    (hH : 8 * stripCutoffSlope * ‖H‖ ≤ δ) : ‖H‖ ≤ 1 / 24 := by
  have h3 := three_le_stripCutoffSlope
  have h0 := norm_nonneg H
  nlinarith

end LatticeGauge.LargeField
