/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNormaliser

/-!
# The normalised chart of a member of `IsBlockAverage` on one torus

T. Bałaban, CMP 98 (1985) 17, (63), (89), (105), (121)–(125), with a member `𝓐` of
`IsBlockAverage` (a rule on `SU(n)` fields known near the flat field through its germ) in place of
the double-contour average (0.4); at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed. A piece of O1 of review RV95, Ruling 6: one torus, traceless
directions, radius per torus.

* `exists_tracelessProjection` — the traceless projection `X ↦ X - (tr X / n) 1` as a continuous
  linear map.
* `analyticAt_exp_neg_mul_exp_mul_exp` — the normalised product `exp (-a) exp (i g) exp b` is
  analytic and `1` at a common zero of analytic `a`, `g`, `b`.
* `IsBlockAverage.exists_normalisedChart` — **the member's normalised chart on a torus `M ≥ M₀`**:
  from the germ `G` of `analytic` (on the traceless fields), the chart
  `T z c = -i log (exp (-ν(z)(c₋)) exp (i G (z - tr z / n) c) exp (ν(z)(c₊)))`, `ν` the contour
  average of the logarithms of the contour variables (the normaliser of (0.4), average-independent;
  CMP 98 (62)/(105) with the mean over the contour family of CMP 109 p. 252 in place of the single
  contour `Γ_{y,x}`) is holomorphic and bounded by `1` on a ball, `0` at `0`; its linear part is the
  line sums on the traceless directions (CMP 98 (125), by `fderiv_normalised_apply_eq_lineSum`); and
  on `SU(n)` fields `exp (i Z)`, `Z` Hermitian traceless in the ball, `exp (i T Z c)` is the
  normalised member `exp (-ν(c₋)) 𝓐 (exp (i Z)) c exp (ν(c₊))` (CMP 98 (63), (89) with `𝓐`). The
  last clause ties `T` to `𝓐`: without it the line sums themselves would satisfy the others.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Projection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The traceless projection** `X ↦ X - (tr X / n) 1` of `n × n` matrices, as a continuous linear
map: its values are traceless, it fixes traceless matrices, and it removes the central part. -/
theorem exists_tracelessProjection :
    ∃ τ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ, (∀ X, (τ X).trace = 0) ∧
      (∀ X, X.trace = 0 → τ X = X) ∧
        ∀ X, X - τ X = ((Fintype.card n : ℂ)⁻¹ * X.trace) • (1 : Matrix n n ℂ) := by
  set τ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := ContinuousLinearMap.id ℂ (Matrix n n ℂ) -
    ((Fintype.card n : ℂ)⁻¹ • LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap n ℂ ℂ)).smulRight (1 : Matrix n n ℂ) with hτdef
  have hτ : ∀ X, τ X = X - ((Fintype.card n : ℂ)⁻¹ * X.trace) • (1 : Matrix n n ℂ) := fun X ↦ by
    simp [hτdef]
  refine ⟨τ, fun X ↦ ?_, fun X hX ↦ ?_, fun X ↦ ?_⟩
  · rw [hτ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    rcases eq_or_ne (Fintype.card n) 0 with hn | hn
    · have : IsEmpty n := Fintype.card_eq_zero_iff.1 hn
      simp [Matrix.trace]
    · have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
      rw [mul_assoc, mul_comm X.trace, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_self]
  · rw [hτ, hX, mul_zero, zero_smul, sub_zero]
  · rw [hτ, sub_sub_cancel]

end Projection

section Product

variable {A : Type*} [CStarAlgebra A]

/-- **The normalised product is analytic** (the argument of `log` in the normalised chart of one
link, CMP 98 (63), (89)): if `a`, `g`, `b` are analytic at `x` and vanish there,
`w ↦ exp (-a w) exp (i g w) exp (b w)` is analytic at `x` with value `1` there. -/
theorem analyticAt_exp_neg_mul_exp_mul_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a g b : E → A} {x : E} (ha : AnalyticAt ℂ a x) (hg : AnalyticAt ℂ g x)
    (hb : AnalyticAt ℂ b x) (ha0 : a x = 0) (hg0 : g x = 0) (hb0 : b x = 0) :
    AnalyticAt ℂ
      (fun w ↦ NormedSpace.exp (-a w) * NormedSpace.exp (I • g w) * NormedSpace.exp (b w)) x ∧
      NormedSpace.exp (-a x) * NormedSpace.exp (I • g x) * NormedSpace.exp (b x) = 1 := by
  refine ⟨(((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq ha.fun_neg rfl).fun_mul
      ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq (hg.fun_const_smul (c := I)) rfl)).fun_mul
      ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq hb rfl), ?_⟩
  rw [ha0, hg0, hb0, neg_zero, smul_zero, NormedSpace.exp_zero, mul_one, mul_one]

end Product

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The normalised chart of a member on one torus** (a piece of O1 of review RV95, Ruling 6: one
torus, traceless directions, radius per torus; CMP 98 (63), (89), (105), (121)–(125) with the
member `𝓐` in place of (0.4); at the flat background (`U₀ = 1`), the §F use of CMP 102b; the
regular-background form is owed). On a torus `M ≥ M₀` there are a chart `T` of the fine fields and
`r > 0` such that `T` is holomorphic and bounded by `1` on the ball of radius `r`, `T 0 = 0`, the
derivative of `T` at `0` is the line sums `L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} w(x + t e_μ, μ)` in every
traceless direction `w` (CMP 98 (125)), and on the ball `T` is the logarithm of the NORMALISED
member: for `Z` Hermitian traceless with `‖Z‖ < r`,
`exp (i T Z c) = exp (-ν(c₋)) 𝓐 M (exp (i Z)) c exp (ν(c₊))`, `ν` the contour average of the
logarithms of the contour variables of `exp (i Z)` at the block centres (CMP 98 (62)/(105) with the
mean over the contour family of CMP 109 p. 252 in place of the single contour `Γ_{y,x}`). The chart
is `-i log (exp (-ν(c₋)) exp (i G (z - tr z / n) c) exp (ν(c₊)))` with `G` the germ of `analytic`
(field of the class); the linear part by `fderiv_normalised_apply_eq_lineSum`. Only the field
`analytic` is used. -/
theorem IsBlockAverage.exists_normalisedChart
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) {M : ℕ} [NeZero M] (hM : M₀ ≤ M) :
    ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ, ∃ r > 0,
      AnalyticOnNhd ℂ T (ball 0 r) ∧
      (∀ w ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) r, ‖T w‖ ≤ 1) ∧
      T 0 = 0 ∧
      (∀ w ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι),
        ∀ c : LatticeLink (ι → ZMod M) ι,
          fderiv ℂ T 0 w c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, w ⟨x + t • Pi.single c.dir 1, c.dir⟩) ∧
      ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
        (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < r →
        ∀ c : LatticeLink (ι → ZMod M) ι,
          NormedSpace.exp (I • T Z c) =
            NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                (expField Z) (torusBlockCenter L M c.site)) *
              ((𝓐 M (specialUnitaryField Z hZ htr) c : Matrix.specialUnitaryGroup n ℂ) :
                Matrix n n ℂ) *
              NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1)))) := by
  classical
  obtain ⟨τ, hτ0, hτfix, -⟩ := exists_tracelessProjection (n := n)
  set π : (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →L[ℂ]
      ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) :=
    (ContinuousLinearMap.pi fun l ↦ τ.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (L * M)) ι ↦ Matrix n n ℂ) l)).codRestrict _
      fun w l ↦ hτ0 (w l) with hπdef
  have hπfix : ∀ w ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι),
      ((π w : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) :
        LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = w :=
    fun w hw ↦ funext fun l ↦ hτfix _ (hw l)
  obtain ⟨G, hG0, hGa, hGlin, hGsu⟩ := h𝓐.analytic M hM
  have hD : ∀ h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)),
      fderiv ℂ G 0 h =
        linearAverageC L M (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) :=
    fun h ↦ fderiv_apply_eq_of_hasDerivAt_real_line hGa.differentiableAt (by simpa using hGlin h)
  have hgA : AnalyticAt ℂ (fun z ↦ G (π z)) 0 := hGa.comp_of_eq (π.analyticAt 0) (map_zero π)
  have hg0 : G (π 0) = 0 := by rw [map_zero, hG0]
  have hν : ∀ y : ι → ZMod (L * M), AnalyticAt ℂ
      (fun z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ ↦
        relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField z) y) 0 ∧
      relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
        (expField (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) y = 0 :=
    fun y ↦ analyticAt_relativeLogAverageUnits_one_expField (A := Matrix n n ℂ) (ι := ι)
      (L := L) (M := M) contourFamily y
  have hm : ∀ c : LatticeLink (ι → ZMod M) ι, AnalyticAt ℂ (fun z ↦ G (π z) c) 0 := fun c ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ Matrix n n ℂ)
      c).analyticAt _).comp_of_eq hgA rfl
  have hmc0 : ∀ c : LatticeLink (ι → ZMod M) ι, G (π 0) c = 0 := fun c ↦ by rw [hg0]; rfl
  set T : (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix n n ℂ := fun z c ↦ -(I • localLog ℂ (Matrix n n ℂ)
        (NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField z)
            (torusBlockCenter L M c.site)) *
          NormedSpace.exp (I • G (π z) c) *
          NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField z)
            (torusBlockCenter L M (c.target (Pi.single · 1)))))) with hTdef
  have hTc : ∀ c : LatticeLink (ι → ZMod M) ι, AnalyticAt ℂ (fun z ↦ T z c) 0 ∧ T 0 c = 0 :=
    fun c ↦ analyticAt_localLog_exp_neg_mul_exp_mul_exp (hν _).1 (hm c) (hν _).1 (hν _).2
      (hmc0 c) (hν _).2
  have hTa : AnalyticAt ℂ T 0 := analyticAt_pi_iff.2 fun c ↦ (hTc c).1
  have hT0 : T 0 = 0 := funext fun c ↦ (hTc c).2
  obtain ⟨r₁, hr₁, han⟩ := hTa.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hbd⟩ := Metric.continuousAt_iff.1 hTa.continuousAt 1 one_pos
  have hSU : ∀ᶠ z in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar ((π z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) :
          LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = (π z : _))
        (c : LatticeLink (ι → ZMod M) ι),
        ((𝓐 M (specialUnitaryField (π z : _) hZ (π z).2) c : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) = NormedSpace.exp (Complex.I • G (π z) c) :=
    (π.continuous.tendsto' 0 0 (map_zero π)).eventually hGsu
  have hlog : ∀ᶠ z in 𝓝 (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      ∀ c : LatticeLink (ι → ZMod M) ι,
        NormedSpace.exp (localLog ℂ (Matrix n n ℂ)
          (NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField z) (torusBlockCenter L M c.site)) *
            NormedSpace.exp (I • G (π z) c) *
            NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField z) (torusBlockCenter L M (c.target (Pi.single · 1)))))) =
          NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField z) (torusBlockCenter L M c.site)) *
            NormedSpace.exp (I • G (π z) c) *
            NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField z) (torusBlockCenter L M (c.target (Pi.single · 1)))) := by
    refine Filter.eventually_all.2 fun c ↦ ?_
    obtain ⟨hpa, hp1⟩ := analyticAt_exp_neg_mul_exp_mul_exp (hν _).1 (hm c) (hν _).1 (hν _).2
      (hmc0 c) (hν _).2
    have ht := hpa.continuousAt.tendsto
    rw [hp1] at ht
    exact ht.eventually (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.2
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 (hSU.and hlog)
  refine ⟨T, min (min r₁ r₂) ε, lt_min (lt_min hr₁ hr₂) hε,
    han.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))), fun w hw ↦ ?_, hT0,
    fun w hw c ↦ ?_, fun Z hZ htr hZn c ↦ ?_⟩
  · have hw2 : dist w 0 < r₂ := by
      rw [mem_ball] at hw
      exact hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h := hbd hw2
    rw [hT0, dist_zero_right] at h
    exact h.le
  · have h' : HasFDerivAt G (fderiv ℂ G 0) (π 0) := by
      rw [map_zero]
      exact hGa.differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (fun z ↦ G (π z))
        ((fderiv ℂ G 0).comp (π : (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →L[ℂ]
          ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)))) 0 :=
      h'.comp 0 π.hasFDerivAt
    have hw' : fderiv ℂ (fun z ↦ G (π z)) 0 w = linearAverageC L M w := by
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hD, hπfix w hw]
    exact fderiv_normalised_apply_eq_lineSum (g := fun z ↦ G (π z)) hgA.differentiableAt hg0 hw' c
  · obtain ⟨hsu, hl⟩ := hεb Z (mem_ball_zero_iff.2 (hZn.trans_le (min_le_right _ _)))
    have hπZ := hπfix Z htr
    have hZ' : fieldStar ((π Z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) :
        LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = (π Z : _) := by
      rw [hπZ]
      exact hZ
    have heqSU : specialUnitaryField ((π Z : ↥(tracelessFields n
        (LatticeLink (ι → ZMod (L * M)) ι))) : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)
        hZ' (π Z).2 = specialUnitaryField Z hZ htr :=
      funext fun l ↦ Subtype.ext (by rw [coe_specialUnitaryField, coe_specialUnitaryField, hπZ])
    calc NormedSpace.exp (I • T Z c)
        = NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField Z) (torusBlockCenter L M c.site)) *
            NormedSpace.exp (I • G (π Z) c) *
            NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1)))) := by
          simp only [hTdef]
          rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
          exact hl c
      _ = _ := by rw [← heqSU, hsu hZ' c]

/-- **Witness at (0.4)** (the carrier's member `torusSpecialUnitaryBlockAverageMap`, threshold `1`):
on every torus the normalised chart of the double-contour average exists, with the line sums as
linear part on the traceless directions and `exp (i T Z c)` the normalised average
`exp (-ν(c₋)) M(exp (i Z)) c exp (ν(c₊))` on `SU(n)` fields near the flat field. -/
theorem exists_normalisedChart_torusSpecialUnitaryBlockAverageMap {M : ℕ} [NeZero M] :
    ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ, ∃ r > 0,
      AnalyticOnNhd ℂ T (ball 0 r) ∧ T 0 = 0 ∧
      (∀ w ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι),
        ∀ c : LatticeLink (ι → ZMod M) ι,
          fderiv ℂ T 0 w c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, w ⟨x + t • Pi.single c.dir 1, c.dir⟩) ∧
      ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
        (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < r →
        ∀ c : LatticeLink (ι → ZMod M) ι,
          NormedSpace.exp (I • T Z c) =
            NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                (expField Z) (torusBlockCenter L M c.site)) *
              ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
              NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1)))) := by
  obtain ⟨T, r, hr, han, -, h0, hlin, hag⟩ :=
    IsBlockAverage.exists_normalisedChart
      (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) (L := L)) (M := M)
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne M))
  exact ⟨T, r, hr, han, h0, hlin, hag⟩

end Member

end LatticeGauge
