/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningDerivative
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRadius
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanDeriv

/-!
# The derivatives of the contour means and of the block average at the identity

YM3/YM3_main.tex @5d883a6, Lemma I-10-93 (L5870–5925), its derivative clauses, for the centred
scheme `⋆ = 𝗆` (the carrier's complex block average `complexBlockAverage`, YM3 (I-3-53)), for
fields `Z` with values in a C⋆-algebra `A` (YM3: `𝔤ᶜ` inside `Matrix 2 2 ℂ`):

* `hasDerivAt_coe_pathHolonomy_expField_smul`: along `t ↦ e^{itZ}` the transport along every word
  `w` from `x` has derivative `i Z(w)` at `t = 0`, `Z(w) = Abelian.pathSum e Z x w` the oriented
  sum of `Z` along the path (the source's `a(Γ)`, L5867–5868);
* `hasDerivAt_complexContourMean_expField_smul_eq` (L5919–5924): the averaged contour variable has
  derivative `d/dt (e^{itZ})_𝗆(y, x)|_{t=0} = i ā_𝗆(y, x)`, with
  `ā_𝗆(y, x) = |𝒢(y, x)|⁻¹ ∑_{Γ ∈ 𝒢(y, x)} Z(Γ)` the average of the path sums over the contour
  family `contourFamily m`, `x = y + m` (L5860–5862; at a real field it is the real contour
  average `Abelian.contourSumₗ`); `fderiv_complexContourMean_expField_zero_apply` is the same
  statement for the derivative `𝐌'` left abstract in
  `hasDerivAt_coe_complexBlockAverage_expField_smul`;
* `hasDerivAt_coe_complexBlockAverage_expField_smul_eq_pathSum`: the block average along
  `t ↦ e^{itZ}` has derivative `i (𝐐^lin_𝗆 Z)(c)` at `t = 0`;
* `LargeField.fderiv_averageLog_zero_apply`: (I-10-100) as printed, for
  `Φ_𝗆(a)(c) = i⁻¹ log 𝓜_𝗆(e^{ia})(c)` at `A = Matrix n n ℂ` (operator norm):
  `Φ_𝗆'(0) a = (𝐐^lin_𝗆 a)(c) = L^{-d} ∑_{x ∈ B(c₋)} [ā_𝗆(c₋, x) + a([x, x']) - ā_𝗆(c₊, x')]`,
  `x = c₋ + m`, `x' = x + L e_μ`, `a([x, x'])` the sum along the straight path of `L` steps; the
  source's `d = 3`.

The corner scheme `⋆ = 𝖼` of I-10-93 has no carrier object (lgt Divergences row
YM3-HIST-GEOMETRY); the carrier's step mean is the centred scheme
(`coe_lieMeanExtendedBlockAverageMap_eq_complexBlockAverage_fin_two`).
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge

section Line

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A]

/-- Along `t ↦ e^{itZ}` one step from `x` has derivative `i Z(⟨x, μ⟩)` forward and
`-i Z(⟨x - e μ, μ⟩)` backward at `t = 0`. -/
theorem hasDerivAt_coe_stepTransport_expField_smul (e : ι → X) (Z : LatticeLink X ι → A)
    (x : X) (s : ι × Bool) :
    HasDerivAt (fun t : ℂ ↦ ((stepTransport e (expField (t • Z)) x s : Aˣ) : A))
      (Complex.I • (if s.2 then Z ⟨x, s.1⟩ else -Z ⟨x - e s.1, s.1⟩)) 0 := by
  obtain ⟨μ, _ | _⟩ := s
  · have h := hasDerivAt_coe_expField_smul (-Z) ⟨x - e μ, μ⟩
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [stepTransport, smul_neg]
    · simp
  · simpa [stepTransport] using hasDerivAt_coe_expField_smul Z ⟨x, μ⟩

/-- **The transport along a path, along `t ↦ e^{itZ}`**: its derivative at `t = 0` is
`i Z(w)`, `Z(w) = Abelian.pathSum e Z x w` the oriented sum of the `A`-valued field `Z` along the
path (YM3 L5959–5961, "differentiation of the path product"). -/
theorem hasDerivAt_coe_pathHolonomy_expField_smul (e : ι → X) (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    HasDerivAt (fun t : ℂ ↦ ((pathHolonomy e (expField (t • Z)) x w : Aˣ) : A))
      (Complex.I • Abelian.pathSum e Z x w) 0 := by
  induction w generalizing x with
  | nil =>
    simp only [pathHolonomy_nil, Units.val_one, Abelian.pathSum_nil, smul_zero]
    exact hasDerivAt_const _ _
  | cons s w ih =>
    have h0 : ((stepTransport e (expField ((0 : ℂ) • Z)) x s : Aˣ) : A) = 1 := by
      rw [zero_smul, expField_zero]
      unfold stepTransport
      split_ifs <;> simp
    have h := (hasDerivAt_coe_stepTransport_expField_smul e Z x s).fun_mul
      (ih (stepTarget e x s))
    simp only [h0, coe_pathHolonomy_expField_zero_smul, mul_one, one_mul] at h
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [pathHolonomy_cons, Units.val_mul]
    · rw [Abelian.pathSum_cons, smul_add]

end Line

section ContourMean

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι] [CStarAlgebra A]

/-- **The derivative of the averaged contour variable** (YM3 I-10-93, L5919–5924, the centred
scheme): along `t ↦ e^{itZ}`, `d/dt (e^{itZ})(y, x)|_{t=0} = i ā(y, x)`, `ā(y, x)` the average
over the contours `Γ ∈ 𝒢(y, x)` (`contourFamily m`, `x = y + m`) of the path sums `Z(Γ)`
(YM3 L5860–5862): the mean has derivative the average at the constant family `1`
(`NormedSpace.hasFDerivAt_lieExpMean_top_one`). -/
theorem hasDerivAt_complexContourMean_expField_smul_eq (e : ι → X) (Z : LatticeLink X ι → A)
    (y : X) (m : ι → ℤ) :
    HasDerivAt (fun t : ℂ ↦ complexContourMean e (expField (t • Z)) y m)
      (Complex.I • ((#(contourFamily m) : ℂ)⁻¹ •
        ∑ Γ ∈ contourFamily m, Abelian.pathSum e Z y Γ)) 0 := by
  have hF : HasDerivAt (fun t : ℂ ↦ fun Γ : contourFamily m ↦
      ((pathHolonomy e (expField (t • Z)) y Γ : Aˣ) : A))
      (fun Γ : contourFamily m ↦ Complex.I • Abelian.pathSum e Z y Γ) 0 :=
    hasDerivAt_pi.2 fun Γ ↦ hasDerivAt_coe_pathHolonomy_expField_smul e Z y Γ
  have h1 : (1 : contourFamily m → A) = fun Γ : contourFamily m ↦
      ((pathHolonomy e (expField ((0 : ℂ) • Z)) y Γ : Aˣ) : A) :=
    funext fun Γ ↦ (coe_pathHolonomy_expField_zero_smul e Z y Γ).symm
  have h := (hasFDerivAt_lieExpMean_top_one ℂ (A := A) (ι := contourFamily m)).comp_hasDerivAt_of_eq
    0 hF h1
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl)).congr_deriv ?_
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, Fintype.card_coe]
  rw [Finset.sum_coe_sort (contourFamily m) fun Γ ↦ Complex.I • Abelian.pathSum e Z y Γ,
    ← Finset.smul_sum, smul_comm]

/-- **The derivative `𝐌'` of the averaged contour variable at `Z = 0`** is `i ā(y, x)`
(`hasDerivAt_complexContourMean_expField_smul_eq`), for the Fréchet derivative read by
`hasDerivAt_coe_complexBlockAverage_expField_smul`. -/
theorem fderiv_complexContourMean_expField_zero_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Finite X] [ProperSpace A] [FiniteDimensional ℂ A] (e : ι → X) (Z : LatticeLink X ι → A)
    (y : X) (m : ι → ℤ) :
    fderiv ℂ (fun Z' ↦ complexContourMean e (expField Z') y m) 0 Z =
      Complex.I • ((#(contourFamily m) : ℂ)⁻¹ •
        ∑ Γ ∈ contourFamily m, Abelian.pathSum e Z y Γ) :=
  (hasDerivAt_complexContourMean_expField_smul e Z y m).unique
    (hasDerivAt_complexContourMean_expField_smul_eq e Z y m)

end ContourMean

section BlockAverage

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [ProperSpace A]
  [FiniteDimensional ℂ A] [Nontrivial A] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The complex block average along `t ↦ e^{itZ}`** (YM3 I-10-93, (I-10-100), the centred
scheme): its derivative at `t = 0` is `i (𝐐^lin Z)(c)`,
`(𝐐^lin Z)(c) = L^{-d} ∑_{x ∈ B(c₋)} [ā(c₋, x) + Z([x, x']) - ā(c₊, x')]`, `x = c₋ + m`,
`x' = x + L e_μ`, `c₊ = c₋ + L e_μ`, `ā(y, y + m) = |𝒢(m)|⁻¹ ∑_{Γ ∈ 𝒢(m)} Z(Γ)` the contour
average of the path sums from `y` and `Z([x, x'])` the sum along the straight path of `L` steps. -/
theorem hasDerivAt_coe_complexBlockAverage_expField_smul_eq_pathSum
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (c : LatticeLink (ι → ZMod N) ι) :
    HasDerivAt (fun s : ℂ ↦ (complexBlockAverage L N (expField (s • Z)) c : A))
      (Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        ((#(contourFamily m) : ℂ)⁻¹ • ∑ Γ ∈ contourFamily m,
            Abelian.pathSum (Pi.single · 1) Z (torusBlockCenter L N c.site) Γ +
          Abelian.pathSum (Pi.single · 1) Z (torusBlockCenter L N c.site +
            ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true)) -
          (#(contourFamily m) : ℂ)⁻¹ • ∑ Γ ∈ contourFamily m, Abelian.pathSum (Pi.single · 1) Z
            (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ)))
      0 := by
  refine (hasDerivAt_coe_complexBlockAverage_expField_smul Z c).congr_deriv ?_
  simp only [fderiv_complexContourMean_expField_zero_apply, Abelian.pathSum_replicate]
  rw [smul_comm Complex.I]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_sub, smul_add]

end BlockAverage

namespace LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

/-- **(I-10-100)**, YM3 L5909–5917, for the centred scheme: the derivative at `a = 0` of
`Φ_𝗆(a)(c) = i⁻¹ log 𝓜_𝗆(e^{ia})(c)` (holomorphic on `sup |a| < r_*`,
`analyticOnNhd_averageLog`) is
`(𝐐^lin_𝗆 a)(c) = L^{-d} ∑_{x ∈ B(c₋)} [ā_𝗆(c₋, x) + a([x, x']) - ā_𝗆(c₊, x')]`, with
`ā_𝗆(y, y + m) = |𝒢(m)|⁻¹ ∑_{Γ ∈ 𝒢(m)} a(Γ)` (L5860–5862). -/
theorem fderiv_averageLog_zero_apply (c : LatticeLink (ι → ZMod N) ι)
    (a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :
    fderiv ℂ (fun a : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      (-Complex.I) • seriesLog ℂ (complexBlockAverage L N (expField a) c : Matrix n n ℂ)) 0 a =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        ((#(contourFamily m) : ℂ)⁻¹ • ∑ Γ ∈ contourFamily m,
            Abelian.pathSum (Pi.single · 1) a (torusBlockCenter L N c.site) Γ +
          Abelian.pathSum (Pi.single · 1) a (torusBlockCenter L N c.site +
            ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true)) -
          (#(contourFamily m) : ℂ)⁻¹ • ∑ Γ ∈ contourFamily m, Abelian.pathSum (Pi.single · 1) a
            (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have han := analyticOnNhd_averageLog (ι := ι) (n := n) L c 0
    (Metric.mem_ball_self (averageLogRadius_pos _ L))
  have hline : HasDerivAt (fun s : ℂ ↦ s • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const a
  have h₁ := han.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hM := hasDerivAt_coe_complexBlockAverage_expField_smul_eq_pathSum (L := L) (N := N) a c
  have hM0 : (complexBlockAverage L N (expField ((0 : ℂ) • a)) c : Matrix n n ℂ) = 1 := by
    rw [zero_smul, expField_zero, complexBlockAverage_one, Units.val_one]
  have h₂ := (NormedSpace.hasFDerivAt_seriesLog_one.comp_hasDerivAt_of_eq 0 hM
    hM0.symm).const_smul (-Complex.I)
  refine h₁.unique (h₂.congr_deriv ?_)
  simp only [ContinuousLinearMap.id_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

end LargeField

end LatticeGauge
