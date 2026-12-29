/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexAnalytic

/-!
# The straight average `𝐒 = 𝐐(1)`

YM3/YM3_main.tex @5d883a6, lem:one-step-straightening (L18913–18917) and
eq:trivial-straightened-derivative (L18129–18132): at the identity configuration the derivative
`𝐒 = 𝐐(1) = d_a 𝒬¹(1, 0)` of the one-step straightened average is the straight bond average

`(𝐒 a)(c) = L^{-d} ∑_{x ∈ B(c₋)} a([x, x'])`, `x' = x + L e_μ`,

the endpoint corrections of the vertices cancelling the contour means of the loops (the source's
"both endpoint path means cancel"); `d = 3` in the source.

* `hasFDerivAt_seriesLog_one`: the logarithmic series has derivative the identity at `1`;
* `hasDerivAt_coe_expField_smul`, `hasDerivAt_coe_pathHolonomy_expField_smul_replicate`: along
  `s ↦ e^{isZ}`, a link has derivative `iZ(l)` and the straight path of `k` steps from `x` has
  derivative `i ∑_{j < k} Z(⟨x + j e_μ, μ⟩)` at `s = 0`;
* `hasDerivAt_coe_complexBlockAverage_expField_smul`: the complex block average along
  `s ↦ e^{isZ}` has derivative `L^{-d} ∑_{x ∈ B(c₋)} (𝐌'(c₋, x) + i Z([x, x']) - 𝐌'(c₊, x'))` at
  `s = 0` (I-3-59, I-3-60, with the contour-mean derivatives `𝐌'` left as derivatives);
* `hasDerivAt_straighteningAngle_one_smul`, `hasDerivAt_straighteningVertex_one_smul`: the angles
  and vertices at the identity;
* `hasDerivAt_straighteningStep_one_smul`, `fderiv_straighteningStep_one_apply`: the formula
  for `𝐒` (the contour means of the vertices cancel those of the loops);
* `weightedRowNorm_straighteningKernel_one_le`, `weightedColNorm_straighteningKernel_one_le`:
  `‖𝐒‖_row ≤ L` and `‖𝐒‖_col ≤ L · L^{-d}` (the printed `L^{-2}` at `d = 3`) for the existing
  kernel `Matrix.measuredKernelOfCLM` at unit weights.
-/

@[expose] public section

open NormedSpace Finset Metric

open scoped Matrix.Norms.L2Operator NNReal

section SeriesLog

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- **The logarithmic series has derivative the identity at `1`**: `log ∘ exp = id` near `0` and
`exp` has derivative the identity at `0`. -/
theorem NormedSpace.hasFDerivAt_seriesLog_one :
    HasFDerivAt (seriesLog ℂ) (ContinuousLinearMap.id ℂ A) 1 := by
  have h1 : AnalyticAt ℂ (seriesLog ℂ) (1 : A) :=
    analyticOnNhd_seriesLog ℂ 1 (mem_ball_self one_pos)
  have hd := h1.differentiableAt.hasFDerivAt
  have hd' : HasFDerivAt (seriesLog ℂ) (fderiv ℂ (seriesLog ℂ) (1 : A)) (exp (0 : A)) := by
    rwa [exp_zero]
  have hcomp := hd'.comp (0 : A) (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := A))
  have hid : HasFDerivAt (seriesLog ℂ ∘ (exp : A → A)) (ContinuousLinearMap.id ℂ A) 0 := by
    refine (hasFDerivAt_id (0 : A)).congr_of_eventuallyEq ?_
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    filter_upwards [ball_mem_nhds (0 : A) hlog2] with x hx
    exact seriesLog_exp (𝕂 := ℂ) (mem_ball_zero_iff.1 hx)
  have hu := hcomp.unique hid
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at hu
  rwa [hu] at hd

end SeriesLog

namespace LatticeGauge

section Line

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A]

omit [AddCommGroup X] in
/-- Along `s ↦ e^{isZ}`, the link `l` has derivative `i Z(l)` at `s = 0`. -/
theorem hasDerivAt_coe_expField_smul (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    HasDerivAt (fun s : ℂ ↦ (expField (s • Z) l : A)) (Complex.I • Z l) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • Z l) (0 : ℂ)
  rw [zero_smul, exp_zero, one_mul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [coe_expField]
  simp only [Pi.smul_apply]
  rw [smul_comm Complex.I s]

/-- **The straight path along `s ↦ e^{isZ}`**: the transport along `k` steps in direction `μ` from
`x` has derivative `i ∑_{j < k} Z(⟨x + j e_μ, μ⟩)` at `s = 0`. -/
theorem hasDerivAt_coe_pathHolonomy_expField_smul_replicate (e : ι → X)
    (Z : LatticeLink X ι → A) (μ : ι) (k : ℕ) (x : X) :
    HasDerivAt (fun s : ℂ ↦ ((pathHolonomy e (expField (s • Z)) x (List.replicate k (μ, true)) :
      Aˣ) : A)) (Complex.I • ∑ j ∈ range k, Z ⟨x + j • e μ, μ⟩) 0 := by
  induction k generalizing x with
  | zero =>
    simp only [List.replicate_zero, pathHolonomy_nil, Units.val_one, range_zero, sum_empty,
      smul_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have h1 := hasDerivAt_coe_expField_smul Z ⟨x, μ⟩
    have h2 := ih (x + e μ)
    have h0 (y : X) : ((pathHolonomy e (expField ((0 : ℂ) • Z)) y (List.replicate k (μ, true)) :
        Aˣ) : A) = 1 := by
      rw [zero_smul, expField_zero, pathHolonomy_one, Units.val_one]
    have h0' : (expField ((0 : ℂ) • Z) ⟨x, μ⟩ : A) = 1 := by
      rw [zero_smul, expField_zero, Pi.one_apply, Units.val_one]
    have h := h1.fun_mul h2
    simp only [h0, h0', mul_one, one_mul] at h
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [List.replicate_succ, pathHolonomy_cons, stepTransport, stepTarget]
    · rw [sum_range_succ', zero_nsmul, add_zero, smul_add, add_comm (Complex.I • Z ⟨x, μ⟩)]
      congr 2
      refine sum_congr rfl fun j _ ↦ ?_
      rw [succ_nsmul, add_comm (j • e μ) (e μ), ← add_assoc]

end Line

section Average

variable {X ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [ProperSpace A]
  [FiniteDimensional ℂ A]

/-- Along `s ↦ e^{isZ}`, the averaged contour variable has derivative
`d_Z 𝐌(e^{iZ})(y, m)|_{Z = 0}` applied to `Z` at `s = 0`. -/
theorem hasDerivAt_complexContourMean_expField_smul [AddCommGroup X] [Finite X]
    (e : ι → X) (Z : LatticeLink X ι → A) (y : X) (m : ι → ℤ) :
    HasDerivAt (fun s : ℂ ↦ complexContourMean e (expField (s • Z)) y m)
      (fderiv ℂ (fun Z' ↦ complexContourMean e (expField Z') y m) 0 Z) 0 := by
  have := Fintype.ofFinite X
  have hline : HasDerivAt (fun s : ℂ ↦ s • Z) Z 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const Z
  have h :=
    (analyticAt_complexContourMean_expField_zero (A := A) e y m).differentiableAt.hasFDerivAt
  exact h.comp_hasDerivAt_of_eq 0 hline (by simp)

omit [ProperSpace A] [FiniteDimensional ℂ A] in
/-- At `s = 0` the averaged contour variable of `e^{isZ}` is `1`. -/
theorem complexContourMean_expField_zero_smul [AddCommGroup X]
    (e : ι → X) (Z : LatticeLink X ι → A) (y : X) (m : ι → ℤ) :
    complexContourMean e (expField ((0 : ℂ) • Z)) y m = 1 := by
  rw [zero_smul, expField_zero, complexContourMean_one]

omit [Fintype ι] [LinearOrder ι] [ProperSpace A] [FiniteDimensional ℂ A] in
/-- At `s = 0` every transport of `e^{isZ}` is `1`. -/
theorem coe_pathHolonomy_expField_zero_smul [AddCommGroup X] (e : ι → X)
    (Z : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (expField ((0 : ℂ) • Z)) x w : Aˣ) : A) = 1 := by
  rw [zero_smul, expField_zero, pathHolonomy_one, Units.val_one]

omit [ProperSpace A] [FiniteDimensional ℂ A] in
/-- If `f(0) = 1` and `f` has derivative `f'` at `0`, `Ring.inverse ∘ f` has derivative `-f'`. -/
theorem hasDerivAt_ringInverse_of_eq_one {f : ℂ → A} {f' : A} (hf : HasDerivAt f f' 0)
    (h1 : f 0 = 1) : HasDerivAt (fun s ↦ Ring.inverse (f s)) (-f') 0 := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : Aˣ)).comp_hasDerivAt_of_eq 0 hf
    (by rw [h1, Units.val_one])
  exact h.congr_deriv (by simp)

/-- **The loop `W_x` along `s ↦ e^{isZ}`** (YM3 I-3-59, the loop step): its derivative at `s = 0`
is `𝐌'(y, m) + i Z([x, x']) - 𝐌'(y + L e_μ, m) - i Z([y, y + L e_μ])`, `𝐌'` the derivatives of
the averaged contour variables and `Z(·)` the sums along the straight paths. -/
theorem hasDerivAt_complexBlockLoop_expField_smul [AddCommGroup X] [Finite X]
    (e : ι → X) (L : ℕ) (Z : LatticeLink X ι → A) (y : X) (μ : ι) (m : ι → ℤ) :
    HasDerivAt (fun s : ℂ ↦ complexBlockLoop e L (expField (s • Z)) y μ m)
      (fderiv ℂ (fun Z' ↦ complexContourMean e (expField Z') y m) 0 Z +
        Complex.I • ∑ j ∈ range L, Z ⟨y + ∑ ν, m ν • e ν + j • e μ, μ⟩ -
        fderiv ℂ (fun Z' ↦ complexContourMean e (expField Z') (y + L • e μ) m) 0 Z -
        Complex.I • ∑ j ∈ range L, Z ⟨y + j • e μ, μ⟩) 0 := by
  have hC0 := hasDerivAt_complexContourMean_expField_smul e Z y m
  have hP := hasDerivAt_coe_pathHolonomy_expField_smul_replicate e Z μ L (y + ∑ ν, m ν • e ν)
  have hC1 := hasDerivAt_ringInverse_of_eq_one
    (hasDerivAt_complexContourMean_expField_smul e Z (y + L • e μ) m)
    (complexContourMean_expField_zero_smul e Z _ m)
  have hR := hasDerivAt_ringInverse_of_eq_one
    (hasDerivAt_coe_pathHolonomy_expField_smul_replicate e Z μ L y)
    (coe_pathHolonomy_expField_zero_smul e Z y _)
  have h := ((hC0.fun_mul hP).fun_mul hC1).fun_mul hR
  simp only [complexContourMean_expField_zero_smul, coe_pathHolonomy_expField_zero_smul,
    Ring.inverse_one, mul_one, one_mul] at h
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [complexBlockLoop, Ring.inverse_unit]
  · abel

/-- **The complex block average along `s ↦ e^{isZ}`** (YM3 I-3-59, I-3-60): its derivative at
`s = 0` is `L^{-d} ∑_{x ∈ B(c₋)} (𝐌'(c₋, x) + i Z([x, x']) - 𝐌'(c₊, x'))`, the reference path
`U[c]` cancelling against the last factor of the loops. -/
theorem hasDerivAt_coe_complexBlockAverage_expField_smul [Nontrivial A] {L N : ℕ} [NeZero L]
    [NeZero N]
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (c : LatticeLink (ι → ZMod N) ι) :
    HasDerivAt (fun s : ℂ ↦ (complexBlockAverage L N (expField (s • Z)) c : A))
      (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        (fderiv ℂ (fun Z' ↦ complexContourMean (Pi.single · 1) (expField Z')
            (torusBlockCenter L N c.site) m) 0 Z +
          Complex.I • ∑ j ∈ range L, Z ⟨torusBlockCenter L N c.site +
            ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
              j • (Pi.single c.dir 1 : ι → ZMod (L * N)), c.dir⟩ -
          fderiv ℂ (fun Z' ↦ complexContourMean (Pi.single · 1) (expField Z')
            (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m) 0 Z))
      0 := by
  set y := torusBlockCenter L N c.site with hy
  have hW1 (m : ι → ℤ) :
      complexBlockLoop (Pi.single · 1) L (expField ((0 : ℂ) • Z)) y c.dir m = 1 := by
    rw [zero_smul, expField_zero, complexBlockLoop_one]
  have hlog (m : ι → ℤ) := NormedSpace.hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0
    (hasDerivAt_complexBlockLoop_expField_smul (Pi.single · 1) L Z y c.dir m) (hW1 m).symm
  have hsum := (HasDerivAt.fun_sum (u := (blockOffsets L : Finset (ι → ℤ)))
    fun m _ ↦ hlog m).const_smul (((L : ℝ) ^ Fintype.card ι)⁻¹)
  have hg0 : ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (seriesLog ℂ ∘ fun s : ℂ ↦ complexBlockLoop (Pi.single · 1) L (expField (s • Z)) y c.dir m)
        0 = 0 := by
    simp only [Function.comp_apply, hW1, seriesLog_one, sum_const_zero, smul_zero]
  have hexp := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := A)).comp_hasDerivAt_of_eq 0 hsum hg0.symm
  have hR := hasDerivAt_coe_pathHolonomy_expField_smul_replicate (Pi.single · 1) Z c.dir L y
  have h := hexp.fun_mul hR
  simp only [Function.comp_apply, Pi.smul_apply, hW1, seriesLog_one, sum_const_zero, smul_zero,
    exp_zero, coe_pathHolonomy_expField_zero_smul, mul_one, one_mul, one_apply_eq_self,
    ContinuousLinearMap.id_apply] at h
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [complexBlockAverage, Units.val_mul, coe_expUnit, hy]
  · have hL : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    rw [sum_sub_distrib, smul_sub, sum_const, card_blockOffsets,
      ← Nat.cast_smul_eq_nsmul ℝ (L ^ Fintype.card ι), smul_smul, Nat.cast_pow, inv_mul_cancel₀ hL,
      one_smul, sub_add_cancel]

end Average

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

omit [Nonempty n] in
/-- `toTraceless` fixes the traceless matrices. -/
theorem toTraceless_coe (v : tracelessSubmodule n) : toTraceless n (v : Matrix n n ℂ) = v :=
  Subtype.ext (by rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero v.2])

/-- **The straightening angle at the identity along `s ↦ s a`**: `ζ(1, s a)(y, x)` has derivative
`-i 𝐌'(y, x)` at `s = 0`, `𝐌'` the derivative of the averaged contour variable. -/
theorem hasDerivAt_straighteningAngle_one_smul (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N) (m : ι → ℤ) :
    HasDerivAt (fun s : ℂ ↦ straighteningAngle (n := n) L N 1 (s • a) y m)
      ((-Complex.I) • fderiv ℂ (fun Z' ↦ complexContourMean (Pi.single · 1) (expField Z')
        (torusBlockCenter L N y) m) 0 (fun l ↦ (a l : Matrix n n ℂ))) 0 := by
  set Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ := fun l ↦ (a l : Matrix n n ℂ)
  have hC := hasDerivAt_complexContourMean_expField_smul (Pi.single · 1) Z
    (torusBlockCenter L N y) m
  have hlog := NormedSpace.hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0 hC
    (complexContourMean_expField_zero_smul (Pi.single · 1) Z _ m).symm
  refine ((hlog.const_smul (-Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp)
  simp only [straighteningAngle, mul_one, complexContourMean_one, Ring.inverse_one,
    Pi.smul_apply, Function.comp_apply]
  rfl

/-- **The straightening vertex at the identity along `s ↦ s a`**: `𝗏(1, s a)(y)` has derivative
`L^{-d} ∑_{x ∈ B(y)} 𝐌'(y, x)` at `s = 0`, its inverse the negative. -/
theorem hasDerivAt_straighteningVertex_one_smul (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N) :
    HasDerivAt (fun s : ℂ ↦ (straighteningVertex (n := n) L N 1 (s • a) y : Matrix n n ℂ))
      (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        fderiv ℂ (fun Z' ↦ complexContourMean (Pi.single · 1) (expField Z')
          (torusBlockCenter L N y) m) 0 (fun l ↦ (a l : Matrix n n ℂ))) 0 ∧
    HasDerivAt (fun s : ℂ ↦ (↑(straighteningVertex (n := n) L N 1 (s • a) y)⁻¹ : Matrix n n ℂ))
      (-(((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        fderiv ℂ (fun Z' ↦ complexContourMean (Pi.single · 1) (expField Z')
          (torusBlockCenter L N y) m) 0 (fun l ↦ (a l : Matrix n n ℂ)))) 0 := by
  have hg := ((HasDerivAt.fun_sum (u := (blockOffsets L : Finset (ι → ℤ))) fun m _ ↦
    hasDerivAt_straighteningAngle_one_smul L a y m).const_smul
      (((L : ℝ) ^ Fintype.card ι)⁻¹)).const_smul Complex.I
  have hderiv : Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (-Complex.I) • fderiv ℂ (fun Z' ↦ complexContourMean (Pi.single · 1) (expField Z')
        (torusBlockCenter L N y) m) 0 (fun l ↦ (a l : Matrix n n ℂ))) =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        fderiv ℂ (fun Z' ↦ complexContourMean (Pi.single · 1) (expField Z')
          (torusBlockCenter L N y) m) 0 (fun l ↦ (a l : Matrix n n ℂ)) := by
    rw [← Finset.smul_sum, smul_comm Complex.I, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul]
  have h1 := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix n n ℂ)).comp_hasDerivAt_of_eq 0 hg
    (by simp [straighteningAngle_one_zero])
  have h2 := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix n n ℂ)).comp_hasDerivAt_of_eq 0 hg.neg
    (by simp [straighteningAngle_one_zero])
  refine ⟨(h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_,
    (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_⟩
  · simp only [straighteningVertex, coe_expUnit, Function.comp_apply, Pi.smul_apply]
  · rw [one_apply_eq_self, hderiv]
  · simp only [straighteningVertex, coe_expUnit_inv, Function.comp_apply, Pi.smul_apply,
      Pi.neg_apply]
  · rw [one_apply_eq_self, hderiv]

/-- **eq:trivial-straightened-derivative** (YM3 L18120–18132; lem:one-step-straightening,
L18913–18915): along `s ↦ s a` the one-step straightened average at the identity has derivative
`(𝐒 a)(c) = L^{-d} ∑_{x ∈ B(c₋)} a([x, x'])` at `s = 0` (`L^{-3}` at `d = 3`), the contour means of
the two vertices cancelling those of the loops. -/
theorem hasDerivAt_straighteningStep_one_smul (a : Form ι n (ι → ZMod (L * N)))
    (c : LatticeLink (ι → ZMod N) ι) :
    HasDerivAt (fun s : ℂ ↦ straighteningStep (n := n) L N 1 (s • a) c)
      (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ j ∈ range L,
        a ⟨torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          j • (Pi.single c.dir 1 : ι → ZMod (L * N)), c.dir⟩) 0 := by
  set Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ := fun l ↦ (a l : Matrix n n ℂ) with hZ
  obtain ⟨-, hv0⟩ := hasDerivAt_straighteningVertex_one_smul L a c.site
  obtain ⟨hv1, -⟩ := hasDerivAt_straighteningVertex_one_smul L a (c.site + Pi.single c.dir 1)
  have hM := hasDerivAt_coe_complexBlockAverage_expField_smul Z c
  have hvz (y : ι → ZMod N) :
      (straighteningVertex (n := n) L N 1 ((0 : ℂ) • a) y : Matrix n n ℂ) = 1 := by
    rw [zero_smul, straighteningVertex_one_zero, Units.val_one]
  have hvz' (y : ι → ZMod N) :
      (↑(straighteningVertex (n := n) L N 1 ((0 : ℂ) • a) y)⁻¹ : Matrix n n ℂ) = 1 := by
    rw [zero_smul, straighteningVertex_one_zero, inv_one, Units.val_one]
  have hMz : (complexBlockAverage L N (expField ((0 : ℂ) • Z)) c : Matrix n n ℂ) = 1 := by
    rw [zero_smul, expField_zero, complexBlockAverage_one, Units.val_one]
  have hP := (hv0.fun_mul hM).fun_mul hv1
  simp only [hvz, hvz', hMz, mul_one, one_mul] at hP
  have hlog := NormedSpace.hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0 hP
    (by simp only [hvz, hvz', hMz, mul_one])
  have hT := (toTraceless n).hasFDerivAt.comp_hasDerivAt 0 (hlog.const_smul (-Complex.I))
  refine (hT.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [straighteningStep, Units.val_mul, complexBlockAverage_one, inv_one, mul_one,
      Function.comp_apply]
    rfl
  · rw [ContinuousLinearMap.id_apply, ← toTraceless_coe (((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ j ∈ range L,
        a ⟨torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          j • (Pi.single c.dir 1 : ι → ZMod (L * N)), c.dir⟩)]
    congr 1
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum]
    rw [torusBlockCenter_add_single]
    have key : ∀ (S₀ T S₁ : (ι → ℤ) → Matrix n n ℂ) (r : ℝ),
        -(r • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), S₀ m) +
          r • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), (S₀ m + Complex.I • T m - S₁ m) +
          r • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), S₁ m =
        r • (Complex.I • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), T m) := by
      intro S₀ T S₁ r
      rw [sum_sub_distrib, sum_add_distrib, ← Finset.smul_sum, smul_sub, smul_add]
      abel
    refine (congrArg (fun X ↦ (-Complex.I) • X) (key _ _ _ _)).trans ?_
    rw [smul_comm (-Complex.I), smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- **`𝐒 = 𝐐(1)`** (YM3 lem:one-step-straightening L18913–18915,
eq:trivial-straightened-derivative):
`(𝐒 a)(c) = L^{-d} ∑_{x ∈ B(c₋)} a([x, x'])`, the inner sum over the `L` fine links of the
straight path from `x` along the direction of `c`. -/
theorem fderiv_straighteningStep_one_apply (a : Form ι n (ι → ZMod (L * N)))
    (c : LatticeLink (ι → ZMod N) ι) :
    fderiv ℂ (straighteningStep (n := n) L N 1) 0 a c =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ j ∈ range L,
        a ⟨torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          j • (Pi.single c.dir 1 : ι → ZMod (L * N)), c.dir⟩ := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hb0 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N) 1
  obtain ⟨hfacts, hcomp⟩ := straighteningStep_ball_facts L
    (b := (0 : Form ι n (ι → ZMod (L * N)))) (by rw [norm_zero]; exact hr0) c
  rw [hb0] at hfacts hcomp
  rw [hcomp a]
  have hd := (hfacts 0 (mem_ball_self hr0)).1.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℂ ↦ s • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const a
  exact (hd.comp_hasDerivAt_of_eq 0 hline (by simp)).unique
    (hasDerivAt_straighteningStep_one_smul L a c)

omit [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] in
/-- A fine link is the `j`-th link of the straight path from `x ∈ B(c₋)` for at most one pair
`(c, x)`. -/
theorem card_filter_straightLink_le [DecidableEq ι] (e : LatticeLink (ι → ZMod (L * N)) ι)
    (j : ℕ) :
    #{p ∈ (univ : Finset (LatticeLink (ι → ZMod N) ι)) ×ˢ (blockOffsets L : Finset (ι → ℤ)) |
      (⟨torusBlockCenter L N p.1.site + ∑ ν, p.2 ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        j • (Pi.single p.1.dir 1 : ι → ZMod (L * N)), p.1.dir⟩ :
          LatticeLink (ι → ZMod (L * N)) ι) = e} ≤ 1 := by
  refine Finset.card_le_one.2 fun p hp q hq ↦ ?_
  simp only [mem_filter, mem_product, mem_univ, true_and] at hp hq
  obtain ⟨hpm, hpe⟩ := hp
  obtain ⟨hqm, hqe⟩ := hq
  rw [← hqe] at hpe
  simp only [LatticeLink.mk.injEq] at hpe
  obtain ⟨hs, hd⟩ := hpe
  rw [hd, add_left_inj, sum_zsmul_single_one, sum_zsmul_single_one] at hs
  have h1 := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) p.1.site
    (mem_blockOffsets.1 hpm)
  have h2 := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) q.1.site
    (mem_blockOffsets.1 hqm)
  rw [hs] at h1
  obtain ⟨⟨ps, pd⟩, pm⟩ := p
  obtain ⟨⟨qs, qd⟩, qm⟩ := q
  simp only at hd h1 h2 ⊢
  rw [hd, ← h1.1, h2.1, ← h1.2, h2.2]

/-- **The entries of `𝐒`**: `|𝐒(c, e)| ≤ L^{-d} #{(x, j) : e is the j-th link of [x, x']}`. -/
theorem norm_straighteningKernel_one_apply_le (c : LatticeLink (ι → ZMod N) ι)
    (e : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep (n := n) L N 1) 0).restrictScalars ℝ) c e‖ ≤
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ j ∈ range L,
        if (⟨torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          j • (Pi.single c.dir 1 : ι → ZMod (L * N)), c.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι) = e then (1 : ℝ) else 0 := by
  refine norm_measuredKernelOfCLM_one_restrictScalars_le _ (by positivity) fun v ↦ ?_
  rw [fderiv_straighteningStep_one_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun m _ ↦ (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  split_ifs with h
  · rw [h, Pi.single_eq_same, one_mul]
  · rw [Pi.single_eq_of_ne h, norm_zero, zero_mul]

/-- **`‖𝐒‖_row ≤ L`** (YM3 lem:one-step-straightening L18916, counting L18997–18999: for fixed
`c` there are `L^d · L` pairs of a site `x ∈ B(c₋)` and a link of `[x, x']`, each contributing
`L^{-d}`). -/
theorem weightedRowNorm_straighteningKernel_one_le :
    (Matrix.weightedRowNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0).restrictScalars ℝ)) : ℝ) ≤ L := by
  set K := Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
    ((fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0).restrictScalars ℝ) with hK
  have hL : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hrow (c : LatticeLink (ι → ZMod N) ι) : ∑ e, ‖K c e‖ ≤ L := by
    refine (sum_le_sum fun e _ ↦ norm_straighteningKernel_one_apply_le L c e).trans
      (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (univ : Finset (LatticeLink (ι → ZMod (L * N)) ι)))]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true, sum_const, card_range, card_blockOffsets,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    field_simp
  have hfin : ∀ c, ∑ e, (1 : LatticeLink (ι → ZMod N) ι → LatticeLink (ι → ZMod (L * N)) ι → ℝ≥0)
      c e * ‖K c e‖₊ ≤ ⟨L, Nat.cast_nonneg L⟩ := fun c ↦ by
    refine NNReal.coe_le_coe.1 ((le_of_eq ?_).trans (hrow c))
    push_cast
    simp
  exact NNReal.coe_le_coe.2 (Matrix.weightedRowNorm_le_iff.2 hfin)

/-- **`‖𝐒‖_col ≤ L^{1-d}`** (YM3 lem:one-step-straightening L18916, the printed `L^{-2}` at
`d = 3`; counting L19000–19003: a fine link is the `j`-th link of `[x, x']` for at most one pair
`(c, x)` for each `0 ≤ j < L`). -/
theorem weightedColNorm_straighteningKernel_one_le :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0).restrictScalars ℝ)) : ℝ) ≤
      L * ((L : ℝ) ^ Fintype.card ι)⁻¹ := by
  set K := Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
    ((fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0).restrictScalars ℝ) with hK
  have h0 : 0 ≤ (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  have hcol (e : LatticeLink (ι → ZMod (L * N)) ι) :
      ∑ c, ‖K c e‖ ≤ L * ((L : ℝ) ^ Fintype.card ι)⁻¹ := by
    refine (sum_le_sum fun c _ ↦ norm_straighteningKernel_one_apply_le L c e).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have key : ∀ f : LatticeLink (ι → ZMod N) ι → (ι → ℤ) → ℕ → ℝ,
        (∀ j, ∑ c, ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), f c m j ≤ 1) →
          ∑ c, ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ j ∈ range L, f c m j ≤ L := by
      intro f hf
      rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact (sum_le_sum fun j _ ↦ hf j).trans (by simp)
    refine key _ fun j ↦ ?_
    have hp := Finset.sum_product' (s := (univ : Finset (LatticeLink (ι → ZMod N) ι)))
      (t := (blockOffsets L : Finset (ι → ℤ))) (f := fun c m ↦ if (⟨torusBlockCenter L N c.site +
        ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
          j • (Pi.single c.dir 1 : ι → ZMod (L * N)), c.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι) = e then (1 : ℝ) else 0)
    rw [← hp, Finset.sum_boole]
    exact_mod_cast card_filter_straightLink_le L e j
  have hfin : ∀ e, ∑ c, (1 : LatticeLink (ι → ZMod N) ι → LatticeLink (ι → ZMod (L * N)) ι → ℝ≥0)
      c e * ‖K c e‖₊ ≤ ⟨_, h0⟩ := fun e ↦ by
    refine NNReal.coe_le_coe.1 ((le_of_eq ?_).trans (hcol e))
    push_cast
    simp
  exact NNReal.coe_le_coe.2 (Matrix.weightedColNorm_le_iff.2 hfin)

/-- **The unit-weight kernel is additive**: `K(T₁ + T₂) = K(T₁) + K(T₂)`. -/
theorem measuredKernelOfCLM_one_add {I J V : Type*} [DecidableEq J] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T₁ T₂ : (J → V) →L[ℝ] (I → V)) :
    Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (T₁ + T₂) =
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T₁ +
        Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T₂ := by
  ext x z v
  simp [Matrix.measuredKernelOfCLM_apply]

/-- **The column norm of a kernel split in three**: `‖T‖_col ≤ ‖S‖_col + ‖Q - S‖_col +
‖T - Q‖_col` for complex-linear maps of fields. -/
theorem weightedColNorm_measuredKernelOfCLM_le_add {I J V : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℂ V] (T Q S : (J → V) →L[ℂ] (I → V)) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      (T.restrictScalars ℝ)) : ℝ) ≤
      Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        (S.restrictScalars ℝ)) +
      Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((Q - S).restrictScalars ℝ)) +
      Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((T - Q).restrictScalars ℝ)) := by
  have hT : T.restrictScalars ℝ =
      S.restrictScalars ℝ + (Q - S).restrictScalars ℝ + (T - Q).restrictScalars ℝ := by
    ext x
    simp
  rw [hT, measuredKernelOfCLM_one_add, measuredKernelOfCLM_one_add]
  exact_mod_cast Matrix.weightedColNorm_add_le.trans
    (add_le_add_left Matrix.weightedColNorm_add_le _)

/-- On `‖b‖_∞ < r_st` and `‖a‖_∞ < r_st`, `(d_a 𝒬¹(W, a) - 𝐐(W)) x` read at `c` is the derivative
of the remainder `C¹(W, ·)(c)` at `a` applied to `x`. -/
theorem fderiv_straighteningStep_sub_apply_eq {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (c : LatticeLink (ι → ZMod N) ι)
    (x : Form ι n (ι → ZMod (L * N))) :
    ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) a -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 :
          Form ι n (ι → ZMod (L * N)) →L[ℂ] Form ι n (ι → ZMod N)) x c) =
      fderiv ℂ (fun a' ↦ straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ)) a' c -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c) a x := by
  have hfull : AnalyticAt ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) a :=
    analyticAt_pi_iff.2 fun c' ↦
      ((straighteningStep_ball_facts L hb c').1 a (mem_ball_zero_iff.2 ha)).1
  have hc := (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).hasFDerivAt.comp a
      hfull.differentiableAt.hasFDerivAt
  have hrem : HasFDerivAt (fun a' ↦ straighteningStep L N
      (expField fun l ↦ (b l : Matrix n n ℂ)) a' c -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c)
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).comp
          (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) a) -
        (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).comp
            (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0)) a :=
    hc.sub ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ tracelessSubmodule n) c).comp
        (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0)).hasFDerivAt
  rw [hrem.fderiv]
  rfl

/-- **The kernel of `d_a C¹(e^{ib}, a) = d_a 𝒬¹(e^{ib}, a) - 𝐐(e^{ib})` has column norm at most
`2d H_st ‖a‖_∞`** for `‖b‖_∞ < r_st`, `‖a‖_∞ < 3 r_st/4` (YM3 L19041–19043: "summing the last
bound over the at most six coarse bonds incident to a fixed fine bond", `2d = 6`). -/
theorem weightedColNorm_straighteningRemainderKernel_le {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < 3 * straighteningRadius (Fintype.card ι) L / 4) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) a -
        fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0).restrictScalars
          ℝ)) : ℝ) ≤
      2 * Fintype.card ι * straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ := by
  set K := Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
    ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) a -
      fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0).restrictScalars
        ℝ) with hK
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have ha' : ‖a‖ < straighteningRadius (Fintype.card ι) L := by linarith
  have hH : 0 ≤ straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ := by
    unfold straighteningRemainderConstant
    positivity
  have hentry (c : LatticeLink (ι → ZMod N) ι) (e : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖K c e‖ ≤ straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ :=
    norm_measuredKernelOfCLM_one_restrictScalars_le _ hH fun v ↦ by
      rw [fderiv_straighteningStep_sub_apply_eq L hb ha' c]
      have h := (fderiv ℂ (fun a' ↦ straighteningStep L N
        (expField fun l ↦ (b l : Matrix n n ℂ)) a' c - fderiv ℂ (straighteningStep L N
          (expField fun l ↦ (b l : Matrix n n ℂ))) 0 a' c) a).le_opNorm (Pi.single e v)
      rw [Pi.norm_single] at h
      exact h.trans (mul_le_mul_of_nonneg_right (norm_fderiv_straighteningRemainder_le L hb ha c)
        (norm_nonneg v))
  have hzero (c : LatticeLink (ι → ZMod N) ι) (e : LatticeLink (ι → ZMod (L * N)) ι)
      (he : e ∉ blockAverageReadLinks L N c) : K c e = 0 :=
    measuredKernelOfCLM_one_restrictScalars_eq_zero _ fun v ↦ by
      simp only [_root_.sub_apply, Pi.sub_apply,
        fderiv_straighteningStep_apply_single_eq_zero L _ _ he, sub_zero]
  have h0 : 0 ≤ 2 * (Fintype.card ι : ℝ) * straighteningRemainderConstant (Fintype.card ι) L *
      ‖a‖ := by
    rw [mul_assoc]
    positivity
  have hcol (e : LatticeLink (ι → ZMod (L * N)) ι) : ∑ c, ‖K c e‖ ≤
      2 * Fintype.card ι * straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ := by
    rw [← Finset.sum_filter_of_ne (p := fun c : LatticeLink (ι → ZMod N) ι ↦
      torusBlockIndex L N e.site = c.site ∨
        torusBlockIndex L N e.site = c.site + Pi.single c.dir 1) ?_]
    · refine (Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hentry c e).trans ?_
      rw [nsmul_eq_mul, mul_assoc (2 * (Fintype.card ι : ℝ))]
      refine mul_le_mul_of_nonneg_right ?_ hH
      exact_mod_cast card_filter_eq_site_or_eq_site_add_le (torusBlockIndex L N e.site)
    · intro c _ hne
      by_contra hP
      refine hne ?_
      have hz := hzero c e fun hl ↦ hP (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      rw [hz, norm_zero]
  have hfin : ∀ e, ∑ c, (1 : LatticeLink (ι → ZMod N) ι → LatticeLink (ι → ZMod (L * N)) ι → ℝ≥0)
      c e * ‖K c e‖₊ ≤ ⟨_, h0⟩ := fun e ↦ by
    refine NNReal.coe_le_coe.1 ((le_of_eq ?_).trans (hcol e))
    push_cast
    simp
  exact NNReal.coe_le_coe.2 (Matrix.weightedColNorm_le_iff.2 hfin)

/-- **eq:straightening-derivative-column** (YM3 L18963–18966): for `‖b‖_∞ < r_st` and
`‖a‖_∞ < 3 r_st/4`, `‖d_a 𝒬¹(e^{ib}, a)‖_col ≤ L · L^{-d} + K_st ‖b‖_∞ + 2d H_st ‖a‖_∞` (the
printed `L^{-2} + K_st ‖b‖_∞ + 6 H_st ‖a‖_∞` at `d = 3`; the source asks `‖b‖_∞ < r_st/16`,
`‖a‖_∞ ≤ r_st/2`). -/
theorem weightedColNorm_fderiv_straighteningStep_le {b a : Form ι n (ι → ZMod (L * N))}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < 3 * straighteningRadius (Fintype.card ι) L / 4) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) a).restrictScalars
        ℝ)) : ℝ) ≤
      L * ((L : ℝ) ^ Fintype.card ι)⁻¹ + straighteningKernelConstant (Fintype.card ι) L * ‖b‖ +
        2 * Fintype.card ι * straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ :=
  (weightedColNorm_measuredKernelOfCLM_le_add _
    (fderiv ℂ (straighteningStep L N (expField fun l ↦ (b l : Matrix n n ℂ))) 0)
    (fderiv ℂ (straighteningStep (ι := ι) (n := n) L N 1) 0)).trans
    (add_le_add (add_le_add (weightedColNorm_straighteningKernel_one_le L)
      (weightedColNorm_straighteningKernel_sub_le L hb))
      (weightedColNorm_straighteningRemainderKernel_le L hb ha))

end LatticeGauge.LargeField
