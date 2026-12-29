/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassStepChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassNormalisedChart

/-!
# A chart family on every torus from a chart on one torus

T. Bałaban, CMP 98 (1985) 17, (121)–(125); at the flat background (`U₀ = 1`), the §F use of CMP
102b; the regular-background form is owed. A chart `T₀` on ONE torus `M₁ ≥ 3` of the traceless
fields, holomorphic and bounded on a ball, `0` at `0`, with the line sums as linear part on the
traceless directions, is carried to EVERY torus: on a coarse link `c` of `(ℤ/M)^d`,

  `T M z c = T₀ (P_{M,c} (τ ∘ z)) c₁ + ls_M (z - τ ∘ z) c`,

`c₁ = (0, c.dir)`, `P_{M,c}` the transport of the double block
(`exists_transport_doubleBlockLinks`), `τ` the traceless projection and `ls_M` the line sums
`L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} w(x + t e_μ, μ)` (CMP 98 (125)) on the central part `z - τ ∘ z`.
The central part carries the line sums because the step of (0.4) has the line sums as linear
part in EVERY complex direction (`fderiv_stepChart_stepNewAverageUnits_one`), central ones
included, while a rule on `SU(n)` fields says nothing about them.

* `norm_lineSum_le` — the line sums have norm at most `L ‖z‖`.
* `exists_chartFamily_of_transport` — **the chart family**: holomorphic and bounded by
  `B₀ + L r₀` on the ball of radius `r₀ / (‖τ‖ + 1)` on every torus (uniform), `0` at `0`, the line
  sums as linear part in every direction, reading the double block, and on traceless fields equal
  to `T₀` at the transported field.
* `exists_isStepChart_stepOfChart_of_transport` — the step built from that family
  (`stepOfChart`) satisfies `IsStepChart` (`IsStepChart.of_chart`) and on a ball is `exp (i T M z)`.
  This is the bundle only: it says nothing about a rule until the chart `T₀` is tied to it (the
  agreement clause of `IsBlockAverage.exists_isStepChart`).
* Witness: `exists_chartFamily_of_transport_lineSum` — at `T₀` the line sums of `M₁`, the family
  is the line sums on the traceless fields of every torus.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section LineSum

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [LinearOrder ι] in
/-- **The line sums have norm at most `L`** (sup norms): `L^{-d}` times a sum of `L^d · L`
values. -/
theorem norm_lineSum_le [DecidableEq ι] {M : ℕ} [NeZero M]
    (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    ‖((L : ℂ) ^ Fintype.card ι)⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ ≤ L * ‖z‖ := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ‖∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩‖
      ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖z‖ := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun t _ ↦ norm_le_pi_norm z _))
    _ = L * ‖z‖ := by
        rw [sum_const, sum_const, card_range,
          LargeField.card_filter_torusBlockIndex_eq_pow L c.site]
        simp only [nsmul_eq_mul, Nat.cast_pow]
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL0), one_mul]

end LineSum

section Family

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The chart family on every torus from a chart on one torus** (CMP 98 (121)–(125); at the flat
background (`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed). Let `T₀` be a
chart of the fine fields of a torus `M₁ ≥ 3`, holomorphic and bounded by `B₀` on the ball of radius
`r₀`, `0` at `0`, whose derivative at `0` is the line sums in every traceless direction. Then there
is a family `T M` over all tori and a radius `r > 0` (independent of `M`) such that on every torus
`M ≠ 0`: `T M` is holomorphic and bounded by `B₀ + L r₀` on the ball of radius `r`, `T M 0 = 0`, its
derivative at `0` is the line sums in EVERY direction, `T M z c` reads `z` on the double block of
`c` only, and for every coarse link `c` there is a transport `P` of the double block of `c` to that
of `c₁ = (0, c.dir)` on `M₁` (norm at most `1`, reading `z` on the double block, equal to `z` on the
box of the pair read from the centres) with `T M z c = T₀ (P z) c₁` for traceless `z`. The family is
`T M z c = T₀ (P (τ ∘ z)) c₁ + ls_M (z - τ ∘ z) c`, `τ` the traceless projection. -/
theorem exists_chartFamily_of_transport {M₁ : ℕ} [NeZero M₁] (h3 : 3 ≤ M₁)
    {T₀ : (LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod M₁) ι → Matrix n n ℂ} {r₀ B₀ : ℝ} (hr₀ : 0 < r₀)
    (han : AnalyticOnNhd ℂ T₀ (ball 0 r₀))
    (hB : ∀ w ∈ ball (0 : LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ) r₀, ‖T₀ w‖ ≤ B₀)
    (h0 : T₀ 0 = 0)
    (hlin : ∀ w ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι),
      ∀ c : LatticeLink (ι → ZMod M₁) ι,
        fderiv ℂ T₀ 0 w c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M₁ x = c.site),
            ∑ t ∈ range L, w ⟨x + t • Pi.single c.dir 1, c.dir⟩) :
    ∃ T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ, ∃ r > 0,
      ∀ (M : ℕ) [NeZero M],
        AnalyticOnNhd ℂ (T M) (ball 0 r) ∧
        (∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) r,
          ‖T M z‖ ≤ B₀ + L * r₀) ∧
        T M 0 = 0 ∧
        (∀ (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)
            (c : LatticeLink (ι → ZMod M) ι),
          fderiv ℂ (T M) 0 z c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩) ∧
        (∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) r,
          ∀ z' ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) r,
            ∀ c : LatticeLink (ι → ZMod M) ι,
              (∀ l ∈ LargeField.doubleBlockLinks L M c, z l = z' l) → T M z c = T M z' c) ∧
        ∀ c : LatticeLink (ι → ZMod M) ι,
          ∃ P : (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →L[ℂ]
              (LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ),
            (∀ z, ‖P z‖ ≤ ‖z‖) ∧
            (∀ z l, l ∉ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩ → P z l = 0) ∧
            (∀ l ∈ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩,
              ∃ l' ∈ LargeField.doubleBlockLinks L M c, l'.dir = l.dir ∧ ∀ z, P z l = z l') ∧
            (∀ (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (v : ι → ℤ) (ν : ι),
              v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
                (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
              v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
                (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
              P z ⟨torusBlockCenter L M₁ 0 + ZMod.torusCast (L * M₁) v, ν⟩ =
                z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩) ∧
            ∀ z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι),
              T M z c = T₀ (P z) ⟨0, c.dir⟩ := by
  classical
  obtain ⟨τ, hτ0, hτfix, -⟩ := exists_tracelessProjection (n := n)
  -- the traceless projection of fields, linkwise
  obtain ⟨τf, hτf⟩ : ∃ τf : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      ∀ (M : ℕ) (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) l, τf M z l = τ (z l) :=
    ⟨fun M ↦ ContinuousLinearMap.pi fun l ↦ τ.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (L * M)) ι ↦ Matrix n n ℂ) l), fun _ _ _ ↦ rfl⟩
  have hτfn : ∀ (M : ℕ) [NeZero M] (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      ‖τf M z‖ ≤ ‖τ‖ * ‖z‖ := fun M _ z ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ by
      rw [hτf]
      exact (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm z l)
        (norm_nonneg τ))
  have hτffix : ∀ (M : ℕ), ∀ z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι),
      τf M z = z := fun M z hz ↦ funext fun l ↦ (hτf M z l).trans (hτfix _ (hz l))
  -- the transports and the line sums on every torus
  have hPex := fun (M : ℕ) (hM : M ≠ 0) (c : LatticeLink (ι → ZMod M) ι) ↦
    haveI : NeZero M := ⟨hM⟩
    exists_transport_doubleBlockLinks (A := Matrix n n ℂ) (L := L) (M := M) h3 c
  choose P hP using hPex
  have hΛex := fun (M : ℕ) (hM : M ≠ 0) ↦
    haveI : NeZero M := ⟨hM⟩
    exists_continuousLinearMap_lineSum (A := Matrix n n ℂ) (L := L) (ι := ι) M
  choose Λ hΛ using hΛex
  obtain ⟨T, hT⟩ : ∃ T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix n n ℂ, ∀ (M : ℕ) (hM : M ≠ 0) z c,
        T M z c = T₀ (P M hM c (τf M z)) ⟨0, c.dir⟩ + Λ M hM (z - τf M z) c :=
    ⟨fun M z c ↦ if h : M = 0 then 0 else
      T₀ (P M h c (τf M z)) ⟨0, c.dir⟩ + Λ M h (z - τf M z) c,
      fun _ hM _ _ ↦ dite_eq_right hM⟩
  have hk : 0 < ‖τ‖ + 1 := by positivity
  have hsmall : ∀ (M : ℕ) [NeZero M] (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      z ∈ ball 0 (r₀ / (‖τ‖ + 1)) → ‖τ‖ * ‖z‖ + ‖z‖ < r₀ := fun M _ z hz ↦ by
    have h := (lt_div_iff₀ hk).1 (mem_ball_zero_iff.1 hz)
    nlinarith [norm_nonneg z]
  have hPball : ∀ (M : ℕ) [NeZero M] (hM : M ≠ 0) (c : LatticeLink (ι → ZMod M) ι)
      (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      z ∈ ball 0 (r₀ / (‖τ‖ + 1)) → P M hM c (τf M z) ∈ ball 0 r₀ := fun M _ hM c z hz ↦ by
    have h := hsmall M z hz
    exact mem_ball_zero_iff.2 (lt_of_le_of_lt (((hP M hM c).1 _).trans (hτfn M z))
      (by nlinarith [norm_nonneg z]))
  have hPtr : ∀ (M : ℕ) (hM : M ≠ 0) (c : LatticeLink (ι → ZMod M) ι)
      (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ),
      P M hM c (τf M z) ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι) :=
    fun M hM c z l ↦ by
      by_cases hl : l ∈ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩
      · obtain ⟨l', -, -, hl'⟩ := (hP M hM c).2.2.1 l hl
        rw [hl', hτf]
        exact hτ0 _
      · rw [(hP M hM c).2.1 _ l hl]
        exact Matrix.trace_zero n ℂ
  refine ⟨T, r₀ / (‖τ‖ + 1), div_pos hr₀ hk, fun M _ ↦ ?_⟩
  have hM0 : M ≠ 0 := NeZero.ne M
  have hTM : T M = fun z c ↦ T₀ (P M hM0 c (τf M z)) ⟨0, c.dir⟩ + Λ M hM0 (z - τf M z) c :=
    funext fun z ↦ funext fun c ↦ hT M hM0 z c
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ?_, fun z c ↦ ?_, fun z _ z' _ c h ↦ ?_, fun c ↦
    ⟨P M hM0 c, (hP M hM0 c).1, (hP M hM0 c).2.1, (hP M hM0 c).2.2.1, (hP M hM0 c).2.2.2.1,
      fun z hz ↦ ?_⟩⟩
  · -- (s1): holomorphic on the ball
    rw [hTM]
    refine analyticAt_pi_iff.2 fun c ↦ ?_
    have hA1 : AnalyticAt ℂ (fun z ↦ T₀ (P M hM0 c (τf M z))) z :=
      (han _ (hPball M hM0 c z hz)).comp_of_eq (((P M hM0 c).comp (τf M)).analyticAt z) rfl
    have hA1' : AnalyticAt ℂ (fun z ↦ T₀ (P M hM0 c (τf M z)) ⟨0, c.dir⟩) z :=
      ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod M₁) ι ↦ Matrix n n ℂ)
          ⟨0, c.dir⟩).analyticAt _).comp_of_eq hA1 rfl
    have hD : ⇑((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ Matrix n n ℂ) c).comp
          ((Λ M hM0).comp (ContinuousLinearMap.id ℂ
            (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) - τf M))) =
        fun z ↦ Λ M hM0 (z - τf M z) c := funext fun z ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        _root_.sub_apply, ContinuousLinearMap.id_apply]
    have hA2 : AnalyticAt ℂ (fun z ↦ Λ M hM0 (z - τf M z) c) z := by
      rw [← hD]
      exact ContinuousLinearMap.analyticAt _ z
    exact hA1'.fun_add hA2
  · -- (s1): the bound
    have hB0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB 0 (mem_ball_self hr₀))
    have h := hsmall M z hz
    refine (pi_norm_le_iff_of_nonneg
      (add_nonneg hB0 (mul_nonneg (Nat.cast_nonneg L) hr₀.le))).2 fun c ↦ ?_
    have hls : ‖Λ M hM0 (z - τf M z) c‖ ≤ L * ‖z - τf M z‖ := by
      rw [hΛ M hM0]
      exact norm_lineSum_le (z - τf M z) c
    have hzt : ‖z - τf M z‖ ≤ r₀ := by
      have h1 := norm_sub_le z (τf M z)
      have h2 := hτfn M z
      linarith
    have hT1 : ‖T₀ (P M hM0 c (τf M z)) ⟨0, c.dir⟩‖ ≤ B₀ :=
      (norm_le_pi_norm _ _).trans (hB _ (hPball M hM0 c z hz))
    have hT2 : ‖Λ M hM0 (z - τf M z) c‖ ≤ L * r₀ :=
      hls.trans (mul_le_mul_of_nonneg_left hzt (Nat.cast_nonneg L))
    rw [hT M hM0]
    exact (norm_add_le _ _).trans (add_le_add hT1 hT2)
  · -- `T M 0 = 0`
    funext c
    rw [hT M hM0]
    simp [h0]
  · -- (s2): the line sums in every direction
    have hT0d : HasFDerivAt T₀ (fderiv ℂ T₀ 0) 0 :=
      (han 0 (mem_ball_self hr₀)).differentiableAt.hasFDerivAt
    have hcomp : ∀ c : LatticeLink (ι → ZMod M) ι, HasFDerivAt
        (fun z ↦ T₀ (P M hM0 c (τf M z)) ⟨0, c.dir⟩ + Λ M hM0 (z - τf M z) c)
        ((ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : LatticeLink (ι → ZMod M₁) ι ↦ Matrix n n ℂ) ⟨0, c.dir⟩).comp
            ((fderiv ℂ T₀ 0).comp ((P M hM0 c).comp (τf M))) +
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ Matrix n n ℂ) c).comp
            ((Λ M hM0).comp (ContinuousLinearMap.id ℂ
              (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) - τf M))) 0 := fun c ↦ by
      have h1 : HasFDerivAt T₀ (fderiv ℂ T₀ 0) (((P M hM0 c).comp (τf M)) 0) := by
        rw [map_zero]
        exact hT0d
      have h2 := h1.comp (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)
        ((P M hM0 c).comp (τf M)).hasFDerivAt
      have h3 := (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod M₁) ι ↦ Matrix n n ℂ) ⟨0, c.dir⟩).hasFDerivAt.comp
          (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) h2
      exact h3.add ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ Matrix n n ℂ) c).comp
          ((Λ M hM0).comp (ContinuousLinearMap.id ℂ
              (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) - τf M))).hasFDerivAt
    have hfd : HasFDerivAt (T M) (ContinuousLinearMap.pi fun c ↦
        (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : LatticeLink (ι → ZMod M₁) ι ↦ Matrix n n ℂ) ⟨0, c.dir⟩).comp
            ((fderiv ℂ T₀ 0).comp ((P M hM0 c).comp (τf M))) +
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ Matrix n n ℂ) c).comp
            ((Λ M hM0).comp (ContinuousLinearMap.id ℂ
              (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) - τf M))) 0 := by
      rw [hTM]
      exact hasFDerivAt_pi.2 hcomp
    have h5 : ((L : ℂ) ^ Fintype.card ι)⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M₁ x =
          (⟨0, c.dir⟩ : LatticeLink (ι → ZMod M₁) ι).site),
          ∑ t ∈ range L, P M hM0 c (τf M z) ⟨x + t • Pi.single
            (⟨0, c.dir⟩ : LatticeLink (ι → ZMod M₁) ι).dir 1,
            (⟨0, c.dir⟩ : LatticeLink (ι → ZMod M₁) ι).dir⟩ = Λ M hM0 (τf M z) c := by
      rw [hΛ M hM0 (τf M z) c]
      congr 1
      exact (hP M hM0 c).2.2.2.2 (τf M z)
    have h6 : fderiv ℂ T₀ 0 (P M hM0 c (τf M z)) ⟨0, c.dir⟩ = Λ M hM0 (τf M z) c :=
      (hlin _ (hPtr M hM0 c z) ⟨0, c.dir⟩).trans h5
    have h7 : Λ M hM0 (τf M z) c + Λ M hM0 (z - τf M z) c = Λ M hM0 z c := by
      rw [← Pi.add_apply, ← map_add, add_sub_cancel]
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.pi_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.sub_apply, ContinuousLinearMap.id_apply]
    rw [h6, h7, hΛ M hM0 z c]
  · -- (s3) on the ball: the double block of `c` only
    have hPz : P M hM0 c (τf M z) = P M hM0 c (τf M z') := by
      funext l
      by_cases hl : l ∈ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩
      · obtain ⟨l', hl'm, -, hl'⟩ := (hP M hM0 c).2.2.1 l hl
        rw [hl', hl', hτf, hτf, h l' hl'm]
      · rw [(hP M hM0 c).2.1 _ l hl, (hP M hM0 c).2.1 _ l hl]
    have hΛz : Λ M hM0 (z - τf M z) c = Λ M hM0 (z' - τf M z') c := by
      rw [hΛ M hM0, hΛ M hM0]
      congr 1
      refine sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦ ?_
      have hzz := h _ (lineLink_mem_doubleBlockLinks c (mem_filter.1 hx).2 (mem_range.1 ht))
      rw [Pi.sub_apply, Pi.sub_apply, hτf, hτf, hzz]
    rw [hT M hM0, hT M hM0, hPz, hΛz]
  · -- traceless fields: the transported chart
    rw [hT M hM0, hτffix M z hz, sub_self, map_zero, Pi.zero_apply, add_zero]

/-- **The step built from the chart family is a step chart** (`IsStepChart.of_chart` at
`exists_chartFamily_of_transport`; CMP 98 (121)–(125); at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed). On a ball uniform over the tori the built step at
`exp (i z)` is `exp (i T M z)`, and on traceless fields `T M z c` is `T₀` at the transported field.
THE BUNDLE ONLY: a statement about a rule needs `T₀` tied to it
(`IsBlockAverage.exists_isStepChart`). -/
theorem exists_isStepChart_stepOfChart_of_transport (M₀ : ℕ) {M₁ : ℕ} [NeZero M₁] (h3 : 3 ≤ M₁)
    {T₀ : (LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod M₁) ι → Matrix n n ℂ} {r₀ B₀ : ℝ} (hr₀ : 0 < r₀)
    (han : AnalyticOnNhd ℂ T₀ (ball 0 r₀))
    (hB : ∀ w ∈ ball (0 : LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ) r₀, ‖T₀ w‖ ≤ B₀)
    (h0 : T₀ 0 = 0)
    (hlin : ∀ w ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M₁)) ι),
      ∀ c : LatticeLink (ι → ZMod M₁) ι,
        fderiv ℂ T₀ 0 w c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M₁ x = c.site),
            ∑ t ∈ range L, w ⟨x + t • Pi.single c.dir 1, c.dir⟩) :
    ∃ T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ, ∃ r > 0,
      IsStepChart L M₀ (stepOfChart T) r (B₀ + L * r₀) ∧
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        (∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) r,
          stepOfChart T M (expField z) = expField (T M z)) ∧
        ∀ c : LatticeLink (ι → ZMod M) ι,
          ∃ P : (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →L[ℂ]
              (LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ),
            (∀ z, ‖P z‖ ≤ ‖z‖) ∧
            (∀ z l, l ∉ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩ → P z l = 0) ∧
            (∀ l ∈ LargeField.doubleBlockLinks L M₁ ⟨0, c.dir⟩,
              ∃ l' ∈ LargeField.doubleBlockLinks L M c, l'.dir = l.dir ∧ ∀ z, P z l = z l') ∧
            (∀ (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (v : ι → ℤ) (ν : ι),
              v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
                (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
              v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
                (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
              P z ⟨torusBlockCenter L M₁ 0 + ZMod.torusCast (L * M₁) v, ν⟩ =
                z ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩) ∧
            ∀ z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι),
              T M z c = T₀ (P z) ⟨0, c.dir⟩ := by
  obtain ⟨T, r, hr, hT⟩ := exists_chartFamily_of_transport h3 hr₀ han hB h0 hlin
  obtain ⟨r', hr', -, hS, hSe⟩ := exists_isStepChart_stepOfChart (M₀ := M₀) (T := T) hr
    (fun M _ _ ↦ (hT M).1) (fun M _ _ ↦ (hT M).2.1) (fun M _ _ ↦ (hT M).2.2.1)
    (fun M _ _ ↦ (hT M).2.2.2.1) (fun M _ _ ↦ (hT M).2.2.2.2.1)
  exact ⟨T, r', hr', hS, fun M _ hM ↦ ⟨fun z hz ↦ (hSe M hM z hz).1, (hT M).2.2.2.2.2⟩⟩

omit [DecidableEq n] in
/-- **Witness: the line sums of one torus give the line sums on every torus** (CMP 98 (125)): at
`T₀` the line sums of the torus `M₁ ≥ 3` (holomorphic, bounded by `L` on the unit ball, `0` at `0`,
its own derivative), the chart family of `exists_chartFamily_of_transport` has the line sums as
linear part and on traceless fields IS the line sums
`L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} z(x + t e_μ, μ)` on every torus: the transport carries the
pattern (`lineSum_eq_of_box`). -/
theorem exists_chartFamily_of_transport_lineSum {M₁ : ℕ} [NeZero M₁] (h3 : 3 ≤ M₁) :
    ∃ T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ,
      ∀ (M : ℕ) [NeZero M],
        (∀ (z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)
            (c : LatticeLink (ι → ZMod M) ι),
          fderiv ℂ (T M) 0 z c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
            ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
              ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩) ∧
        ∀ z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι),
          ∀ c : LatticeLink (ι → ZMod M) ι,
            T M z c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
              ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩ := by
  classical
  obtain ⟨Λ₁, hΛ₁⟩ :=
    exists_continuousLinearMap_lineSum (A := Matrix n n ℂ) (L := L) (ι := ι) M₁
  have hB : ∀ w ∈ ball (0 : LatticeLink (ι → ZMod (L * M₁)) ι → Matrix n n ℂ) 1,
      ‖Λ₁ w‖ ≤ L := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg L)).2 fun c ↦ ?_
    rw [hΛ₁]
    exact (norm_lineSum_le w c).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) L, norm_nonneg w])
  obtain ⟨T, r, -, hT⟩ := exists_chartFamily_of_transport h3 one_pos (Λ₁.analyticOnNhd _) hB
    (map_zero Λ₁) fun w _ c ↦ by rw [Λ₁.fderiv]; exact hΛ₁ w c
  refine ⟨T, fun M _ ↦ ⟨(hT M).2.2.2.1, fun z hz c ↦ ?_⟩⟩
  obtain ⟨P, -, -, -, hbox, hPT⟩ := (hT M).2.2.2.2.2 c
  rw [hPT z hz, hΛ₁]
  congr 1
  exact lineSum_eq_of_box (P z) z ⟨0, c.dir⟩ c rfl (hbox z)

end Family

end LatticeGauge
