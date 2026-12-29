/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanMatrix
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Exp
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The mean of a small family: `⊤`, `sl(n, ℂ)`, adjoints, and the logarithm of a unitary

YM3/YM3_main.tex @5d883a6, Proposition I-3-28 (L907–956) and the logarithms of L889–890, at the
printed constants, for the existing mean `NormedSpace.lieExpMean`:

* `NormedSpace.eq_lieExpMean_top_of_exp_mul`: a family `V_j = e^{X_j} W` of units of relative
  diameter at most `1/40` with `‖X_j‖ ≤ 1/20` and `∑_j X_j = 0` has mean `W` at `⊤`;
* `Matrix.lieExpMean_sl_eq_lieExpMean_top_of_norm_sub_le`: for a family of `SU(n)` of diameter
  at most `1/100` (`n < 20π`), the mean in `sl(n, ℂ)` (CMP 109 (0.10)) is the mean at `⊤` (the
  `⊤`-barycenter's logarithms are traceless: equal determinants and `∑ tr X_j = 0`);
* `NormedSpace.lieExpMean_top_star_of_norm_sub_le`: for a family of unitaries of diameter at most
  `1/100`, the mean of the adjoints is the adjoint of the mean (BA lem:avg-mean: the mean
  commutes with inversion for real families);
* `Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint`: for a unitary `u` within `2/5` of `1`, the
  series logarithm is `i` times its principal argument (YM3 L889–890: "These logarithms agree on
  their common domain").
-/

@[expose] public section

open NormedSpace Finset

namespace NormedSpace

variable {B ι : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
  [Fintype ι]

/-- **A small barycenter is the mean at `⊤`** (YM3 I-3-28, uniqueness): if `V_j = e^{X_j} W`
with `‖X_j‖ ≤ 1/20`, `∑_j X_j = 0` and `‖V_i V_j⁻¹ - 1‖ ≤ 1/40`, then `W` is the mean. -/
theorem eq_lieExpMean_top_of_exp_mul (V : ι → Bˣ)
    (hd : ∀ i j, ‖(V i : B) * ↑(V j)⁻¹ - 1‖ ≤ 1 / 40) (W : Bˣ) (X : ι → B)
    (hX : ∀ j, ‖X j‖ ≤ 1 / 20) (hV : ∀ j, (V j : B) = exp (X j) * W) (hs : ∑ j, X j = 0)
    (i₁ : ι) : (W : B) = lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ (V j : B)) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hVW (j : ι) : (V j : B) * ↑W⁻¹ = exp (X j) := by
    rw [hV j, mul_assoc, Units.mul_inv, mul_one]
  have hlog2 : (1 / 20 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  refine eq_lieExpMean_top_of_sum_seriesLog_eq_zero V hd W i₁ ?_ ?_
  · rw [hVW]
    refine (norm_exp_sub_one_le (X i₁)).trans ?_
    have he := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 20) (by norm_num) (by norm_num)
    have hm := Real.exp_le_exp.2 (hX i₁)
    linarith
  · simp_rw [hVW]
    rw [sum_congr rfl fun j _ ↦ seriesLog_exp (𝕂 := ℂ) ((hX j).trans_lt hlog2)]
    exact hs

end NormedSpace

namespace Matrix

open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

/-- **The mean in `sl(n, ℂ)` of a small family of `SU(n)` is its mean at `⊤`** (CMP 109 (0.10)
for `G = SU(n)`; YM3 I-3-28): for a family of special unitary matrices of diameter at most
`1/100` and `n < 20π`, `lieExpMean sl(n, ℂ) F = lieExpMean ⊤ F`. The `⊤`-barycenter `u` has
`F_j = e^{X_j} u` with `‖X_j‖ ≤ 1/24`; `e^{tr X_j} det u = 1` for every `j` and the traces are
smaller than `π`, so they are equal, and `∑_j X_j = 0` makes them zero. -/
theorem lieExpMean_sl_eq_lieExpMean_top_of_norm_sub_le [Nonempty ι] {F : ι → Matrix n n ℂ}
    (hF : ∀ j, F j ∈ specialUnitaryGroup n ℂ) (hn : (Fintype.card n : ℝ) < 20 * Real.pi)
    {d : ℝ} (hd : d ≤ 1 / 100) (hdF : ∀ j k, ‖F j - F k‖ ≤ d) :
    lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule F =
      lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) F := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hu (j : ι) : F j ∈ unitary (Matrix n n ℂ) := (mem_specialUnitaryGroup_iff.1 (hF j)).1
  have hdet (j : ι) : (F j).det = 1 := (mem_specialUnitaryGroup_iff.1 (hF j)).2
  let V : ι → (Matrix n n ℂ)ˣ := fun j ↦ Unitary.toUnits ⟨F j, hu j⟩
  have hVd (i j : ι) :
      ‖(V i : Matrix n n ℂ) * (((V j)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ d := by
    have he : (V i : Matrix n n ℂ) * (((V j)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1 =
        (F i - F j) * star (F j) := by
      change F i * star (F j) - 1 = _
      rw [sub_mul, Unitary.mul_star_self_of_mem (hu j)]
    rw [he]
    calc ‖(F i - F j) * star (F j)‖ ≤ ‖F i - F j‖ * ‖star (F j)‖ := norm_mul_le _ _
      _ = ‖F i - F j‖ := by rw [CStarRing.norm_of_mem_unitary (Unitary.star_mem (hu j)), mul_one]
      _ ≤ d := hdF i j
  obtain ⟨u, hu1, hle, hsum⟩ := exists_units_lieExpMean_top V j₀ (d := d) (by linarith)
    fun j ↦ hVd j j₀
  set ui : Matrix n n ℂ := ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) with hui
  have hX1 (j : ι) : ‖F j * ui - 1‖ < 1 := (hle j).trans_lt (by linarith)
  set X : ι → Matrix n n ℂ := fun j ↦ seriesLog ℂ (F j * ui) with hXdef
  have hXn (j : ι) : ‖X j‖ ≤ 1 / 24 := by
    have hl : ‖F j * ui - 1‖ ≤ 4 * d := hle j
    refine (norm_seriesLog_le (𝕂 := ℂ) (hX1 j)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hexp (j : ι) : exp (X j) = F j * ui := exp_seriesLog (hX1 j)
  have hFX (j : ι) : F j = exp (X j) * (u : Matrix n n ℂ) := by
    rw [hexp, mul_assoc, hui, Units.inv_mul, mul_one]
  have hs : ∑ j, X j = 0 := hsum
  have htrX (j : ι) : ‖(X j).trace‖ < Real.pi := by
    calc ‖(X j).trace‖ ≤ ∑ i, ‖X j i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : n, ‖X j‖ := sum_le_sum fun i _ ↦ norm_apply_le_l2_opNorm (X j) i i
      _ = Fintype.card n * ‖X j‖ := by simp
      _ ≤ Fintype.card n * (1 / 24) := by gcongr; exact hXn j
      _ < Real.pi := by linarith [Real.pi_pos]
  have him (j : ι) : |((X j).trace).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt (htrX j)
  have hdetX (j : ι) : Complex.exp (X j).trace * (u : Matrix n n ℂ).det = 1 := by
    have h := hdet j
    rwa [hFX j, det_mul, det_exp, ← Complex.exp_eq_exp_ℂ] at h
  have heq (j : ι) : (X j).trace = (X j₀).trace := by
    have hV0 : (u : Matrix n n ℂ).det ≠ 0 := right_ne_zero_of_mul_eq_one (hdetX j₀)
    have h : Complex.exp (X j).trace = Complex.exp (X j₀).trace :=
      mul_right_cancel₀ hV0 ((hdetX j).trans (hdetX j₀).symm)
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.1 (him j)).1])
      ((le_abs_self _).trans (him j).le) (by linarith [(abs_lt.1 (him j₀)).1])
      ((le_abs_self _).trans (him j₀).le) h
  have hzero : (X j₀).trace = 0 := by
    have h := congrArg Matrix.trace hs
    rw [trace_sum, trace_zero, sum_congr rfl fun j _ ↦ heq j, sum_const, card_univ,
      nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hsl (j : ι) : X j ∈ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := by
    change X j ∈ LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)
    rw [LinearMap.mem_ker, traceLinearMap_apply, heq j, hzero]
  have hbary : IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (1 / 20) F u :=
    ⟨X, hsl, fun j ↦ (hXn j).trans_lt (by norm_num), hFX, hs⟩
  have huniq : ∀ W, IsLieExpBarycenter (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (1 / 20)
      F W → W = u := by
    rintro W ⟨Y, -, hY, hFY, hsY⟩
    have hW : W = exp (-Y j₀) * F j₀ := by
      rw [hFY j₀, ← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
        neg_add_cancel, NormedSpace.exp_zero, one_mul]
    have hWu : IsUnit W := by
      rw [hW]
      exact (isUnit_exp _).mul (V j₀).isUnit
    obtain ⟨Wu, rfl⟩ := hWu
    have h1 := eq_lieExpMean_top_of_exp_mul V (fun i j ↦ (hVd i j).trans (by linarith)) Wu Y
      (fun j ↦ (hY j).le) hFY hsY j₀
    exact h1.trans hu1.symm
  rw [lieExpMean_eq_of_unique hbary huniq]
  exact hu1

end Matrix

namespace NormedSpace

variable {A ι : Type*} [CStarAlgebra A] [Nontrivial A] [Fintype ι]

/-- **The mean commutes with the adjoint on small unitary families** (BA lem:avg-mean, "for
real families the mean commutes with inversion"; YM3 I-3-28): for unitaries of diameter at most
`1/100`, the mean at `⊤` of the adjoints is the adjoint of the mean. If `V_j = e^{X_j} u`, then
`V_j⋆ = e^{Z_j} u⋆`, `Z_j = u⋆ X_j⋆ u`, `∑ Z_j = 0`, `‖Z_j‖ = ‖X_j‖`. -/
theorem lieExpMean_top_star_of_norm_sub_le [Nonempty ι] (F : ι → unitary A) {d : ℝ}
    (hd : d ≤ 1 / 100) (hdF : ∀ j k, ‖(F j : A) - F k‖ ≤ d) :
    lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ star (F j : A)) =
      star (lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ (F j : A))) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let V : ι → Aˣ := fun j ↦ Unitary.toUnits (F j)
  have hVd (i j : ι) : ‖(V i : A) * ↑(V j)⁻¹ - 1‖ ≤ d := by
    have he : (V i : A) * ↑(V j)⁻¹ - 1 = ((F i : A) - F j) * star (F j : A) := by
      change (F i : A) * star (F j : A) - 1 = _
      rw [sub_mul, Unitary.mul_star_self_of_mem (F j).2]
    rw [he]
    calc ‖((F i : A) - F j) * star (F j : A)‖ ≤ ‖(F i : A) - F j‖ * ‖star (F j : A)‖ :=
          norm_mul_le _ _
      _ = ‖(F i : A) - F j‖ := by
          rw [CStarRing.norm_of_mem_unitary (Unitary.star_mem (F j).2), mul_one]
      _ ≤ d := hdF i j
  obtain ⟨u, hu1, hle, hsum⟩ := exists_units_lieExpMean_top V j₀ (d := d) (by linarith)
    fun j ↦ hVd j j₀
  have hMu : lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ (F j : A)) ∈ unitary A :=
    lieExpMean_top_mem_unitary F j₀ fun j ↦ (hVd j j₀).trans (by linarith)
  have huU : (u : A) ∈ unitary A := by
    rw [hu1]
    exact hMu
  have hX1 (j : ι) : ‖(F j : A) * ↑u⁻¹ - 1‖ < 1 := (hle j).trans_lt (by linarith)
  set X : ι → A := fun j ↦ seriesLog ℂ ((F j : A) * ↑u⁻¹) with hXdef
  have hXn (j : ι) : ‖X j‖ ≤ 1 / 24 := by
    have hl : ‖(F j : A) * ↑u⁻¹ - 1‖ ≤ 4 * d := hle j
    refine (norm_seriesLog_le (𝕂 := ℂ) (hX1 j)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hexp (j : ι) : exp (X j) = (F j : A) * ↑u⁻¹ := exp_seriesLog (hX1 j)
  have hFX (j : ι) : (F j : A) = exp (X j) * u := by
    rw [hexp, mul_assoc, Units.inv_mul, mul_one]
  have hs : ∑ j, X j = 0 := hsum
  let y : Aˣ := Unitary.toUnits ⟨star (u : A), Unitary.star_mem huU⟩
  have hy : (y : A) = star (u : A) := rfl
  have hyi : (↑y⁻¹ : A) = u := by
    change star (star (u : A)) = u
    rw [star_star]
  set Z : ι → A := fun j ↦ star (u : A) * star (X j) * u with hZdef
  have hZexp (j : ι) : star (F j : A) = exp (Z j) * star (u : A) := by
    have h := exp_units_conj y (star (X j))
    rw [hy, hyi] at h
    change star (F j : A) = exp (star (u : A) * star (X j) * u) * star (u : A)
    rw [h, mul_assoc, Unitary.mul_star_self_of_mem huU, mul_one, hFX j, star_mul, star_exp]
  have hZn (j : ι) : ‖Z j‖ ≤ 1 / 20 := by
    calc ‖Z j‖ ≤ ‖star (u : A)‖ * ‖star (X j)‖ * ‖(u : A)‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ = ‖X j‖ := by
          rw [CStarRing.norm_of_mem_unitary (Unitary.star_mem huU),
            CStarRing.norm_of_mem_unitary huU, norm_star, one_mul, mul_one]
      _ ≤ 1 / 20 := (hXn j).trans (by norm_num)
  have hZs : ∑ j, Z j = 0 := by
    change ∑ j, star (u : A) * star (X j) * u = 0
    rw [← sum_mul, ← mul_sum, ← star_sum, hs, star_zero, mul_zero, zero_mul]
  let V' : ι → Aˣ := fun j ↦ Unitary.toUnits (star (F j))
  have hV'd (i j : ι) : ‖(V' i : A) * ↑(V' j)⁻¹ - 1‖ ≤ 1 / 40 := by
    have he : (V' i : A) * ↑(V' j)⁻¹ - 1 = star (F i : A) * ((F j : A) - F i) := by
      change star (F i : A) * star (star (F j : A)) - 1 = _
      rw [star_star, mul_sub, Unitary.star_mul_self_of_mem (F i).2]
    rw [he]
    calc ‖star (F i : A) * ((F j : A) - F i)‖ ≤ ‖star (F i : A)‖ * ‖(F j : A) - F i‖ :=
          norm_mul_le _ _
      _ = ‖(F j : A) - F i‖ := by
          rw [CStarRing.norm_of_mem_unitary (Unitary.star_mem (F i).2), one_mul]
      _ ≤ 1 / 40 := (hdF j i).trans (by linarith)
  have h1 := eq_lieExpMean_top_of_exp_mul V' hV'd y Z hZn hZexp hZs j₀
  rw [hy] at h1
  calc lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ star (F j : A)) = star (u : A) := h1.symm
    _ = star (lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ (F j : A))) := by rw [hu1]; rfl

end NormedSpace

namespace Unitary

variable {A : Type*} [CStarAlgebra A] [Nontrivial A]

/-- **The series logarithm of a unitary near `1` is `i` times its argument** (YM3 L889–890:
"These logarithms agree on their common domain"): for `‖u - 1‖ ≤ 2/5`,
`log u = i arg u`, since `u = e^{i arg u}` and `‖arg u‖ ≤ π/2 ‖u - 1‖ ≤ π/5 < log 2`. -/
theorem seriesLog_coe_eq_I_smul_argSelfAdjoint {u : unitary A} (hu : ‖(u : A) - 1‖ ≤ 2 / 5) :
    seriesLog ℂ (u : A) = Complex.I • (argSelfAdjoint u : A) := by
  have hu2 : ‖((u : A) - 1 : A)‖ < 2 := hu.trans_lt (by norm_num)
  have h1 : exp (Complex.I • (argSelfAdjoint u : A)) = u := by
    have h := congrArg (fun v : unitary A ↦ (v : A)) (expUnitary_argSelfAdjoint hu2)
    simpa [selfAdjoint.expUnitary_coe] using h
  have harg : ‖Complex.I • (argSelfAdjoint u : A)‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have h : ‖(argSelfAdjoint u : A)‖ ≤ Real.pi / 2 * ‖(u : A) - 1‖ :=
      norm_argSelfAdjoint_le_mul_norm_sub_one u
    have hpi := Real.pi_lt_d2
    have hlog := Real.log_two_gt_d9
    have hπ0 := Real.pi_pos
    have hb : Real.pi / 2 * ‖(u : A) - 1‖ ≤ Real.pi / 2 * (2 / 5) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    linarith
  calc seriesLog ℂ (u : A) = seriesLog ℂ (exp (Complex.I • (argSelfAdjoint u : A))) := by
        rw [h1]
    _ = Complex.I • (argSelfAdjoint u : A) := seriesLog_exp harg

end Unitary
