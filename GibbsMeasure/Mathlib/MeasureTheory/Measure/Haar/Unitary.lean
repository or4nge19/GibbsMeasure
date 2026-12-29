/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Chart
public import GibbsMeasure.Mathlib.MeasureTheory.Function.Jacobian
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Haar measure on the unitary group in exponential coordinates

Let `A` be a finite-dimensional C⋆-algebra (for `U(n)`, the `n × n` matrices). Its self-adjoint
elements form a finite-dimensional real vector space (`selfAdjoint.instFiniteDimensional`). The
**exponential chart** `Unitary.expChart r` of the unitary group is `x ↦ exp (i x)` on the
self-adjoint elements of norm `< r`, with inverse the argument `Unitary.argSelfAdjoint`: the
restriction of Mathlib's `Unitary.openPartialHomeomorph`. Its source lies within `r` of `1`
(`Unitary.norm_sub_one_lt_of_mem_expChart_source`).

Near `1` the argument is `-i ℓ` for the analytic local logarithm `ℓ` of
`NormedSpace.exists_localLog` (`Unitary.exists_argSelfAdjoint_eq_log`), so for all small `r` the
left translations are differentiable in the chart
(`Unitary.eventually_differentiableOn_expChart`). Hence **Haar measure on the unitary group and
Lebesgue measure in exponential coordinates have the same null sets**: for every left-invariant
measure `μ` positive on open sets (a Haar measure) and every Haar measure `ν` of the self-adjoint
elements, a set of unitaries in the source of the chart is `μ`-null if and only if its set of
arguments is `ν`-null (`Unitary.eventually_measure_expChart_source_inter_preimage_eq_zero_iff`);
equivalently, `μ` on the source and the image of `ν` under `x ↦ exp (i x)` are mutually
absolutely continuous (`Unitary.eventually_absolutelyContinuous_expChart`). Near any other
unitary the same holds by left translation
(`OpenPartialHomeomorph.measure_preimage_mul_source_inter_eq_zero_iff`). A unitary within `2` of
`1` is within `‖arg u‖` of `1` (`Unitary.norm_sub_one_le_norm_argSelfAdjoint`); conversely
`‖arg u‖ ≤ π / 2 ‖u - 1‖` for every unitary (`Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one`),
and `‖exp (i x) - 1‖ ≤ ‖x‖` for every self-adjoint `x` (`Unitary.norm_expUnitary_sub_one_le`).

**Exponential averages of translates.** The exponential average of translates
`Unitary.expAverage A w a b K P : g ↦ exp (i (∑ k, w k arg (a k g b k) + K)) P` is continuous
where the translates are within `2` of `1` (`Unitary.continuousOn_expUnitary_sum`), which holds
near the base when the translates `a k (a k₀)⁻¹` and `(b k₀)⁻¹ b k` are close to `1`
(`Unitary.mapsTo_mul_mul_ball`). That they pull back null sets near the base, on the unitary
group and on its subgroups, is `Unitary.exists_measure_inter_preimage_expUnitary_sum_eq_zero`
and `Unitary.exists_measure_inter_preimage_eq_zero_of_apply_eq_expAverage`
(`GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.UnitarySubgroup`).
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real

variable {A : Type*} [CStarAlgebra A]

/-- The self-adjoint elements of a finite-dimensional C⋆-algebra form a finite-dimensional real
vector space. -/
instance selfAdjoint.instFiniteDimensional [FiniteDimensional ℂ A] :
    FiniteDimensional ℝ (selfAdjoint A) :=
  let f : selfAdjoint A →ₗ[ℝ] A :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Module.Finite.of_injective f Subtype.val_injective

namespace Unitary

/-- **The exponential chart of the unitary group** on the ball of radius `r`: the argument
`argSelfAdjoint` on the unitaries within `2` of `1` whose argument has norm `< r`, with inverse
`x ↦ exp (i x)` on the self-adjoint elements of norm `< min π r`. -/
noncomputable def expChart (r : ℝ) : OpenPartialHomeomorph (unitary A) (selfAdjoint A) :=
  (Unitary.openPartialHomeomorph.symm.restrOpen (ball 0 r) isOpen_ball).symm

@[simp]
theorem coe_expChart (r : ℝ) : ⇑(expChart (A := A) r) = argSelfAdjoint := rfl

@[simp]
theorem coe_expChart_symm (r : ℝ) : ⇑(expChart (A := A) r).symm = selfAdjoint.expUnitary := rfl

theorem expChart_source (r : ℝ) :
    (expChart (A := A) r).source = ball 1 2 ∩ argSelfAdjoint ⁻¹' ball 0 r := rfl

theorem expChart_target (r : ℝ) : (expChart (A := A) r).target = ball 0 π ∩ ball 0 r := rfl

/-- A unitary within `2` of `1` is within `‖arg u‖` of `1`:
`‖exp (i x) - 1‖² = 2 (1 - cos ‖x‖) ≤ ‖x‖²`. -/
theorem norm_sub_one_le_norm_argSelfAdjoint {u : unitary A} (hu : ‖(u : A) - 1‖ < 2) :
    ‖(u : A) - 1‖ ≤ ‖argSelfAdjoint u‖ := by
  have hsq : ‖(u : A) - 1‖ ^ 2 ≤ ‖argSelfAdjoint u‖ ^ 2 := by
    rw [← two_mul_one_sub_cos_norm_argSelfAdjoint hu]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := ‖argSelfAdjoint u‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- **The argument of a unitary is at most `π / 2` times its distance to `1`**:
`‖u - 1‖² = 4 sin² (‖arg u‖ / 2)` and `sin t ≥ 2 t / π` on `[0, π / 2]`. -/
theorem norm_argSelfAdjoint_le_mul_norm_sub_one (u : unitary A) :
    ‖argSelfAdjoint u‖ ≤ π / 2 * ‖(u : A) - 1‖ := by
  have hπ := norm_argSelfAdjoint_le_pi u
  have hx0 : 0 ≤ ‖argSelfAdjoint u‖ := norm_nonneg _
  rcases lt_or_ge ‖(u : A) - 1‖ 2 with hu | hu
  · set x := ‖argSelfAdjoint u‖ with hx
    have hsin : 2 / π * (x / 2) ≤ Real.sin (x / 2) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hsq := two_mul_one_sub_cos_norm_argSelfAdjoint hu
    rw [← hx, hcos] at hsq
    have hs0 : 0 ≤ 2 / π * (x / 2) := by positivity
    have hs2 : (2 / π * (x / 2)) ^ 2 ≤ Real.sin (x / 2) ^ 2 := pow_le_pow_left₀ hs0 hsin 2
    have h4 : (2 * x / π) ^ 2 ≤ ‖(u : A) - 1‖ ^ 2 := by
      have he : 2 * x / π = 2 * (2 / π * (x / 2)) := by field_simp
      rw [he]
      nlinarith
    have h5 : 2 * x / π ≤ ‖(u : A) - 1‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h4
    rw [div_le_iff₀ Real.pi_pos] at h5
    nlinarith [Real.pi_pos]
  · calc ‖argSelfAdjoint u‖ ≤ π := hπ
      _ = π / 2 * 2 := by ring
      _ ≤ π / 2 * ‖(u : A) - 1‖ := by gcongr

/-- **A unitary exponential is within `‖x‖` of `1`**: `‖exp (i x) - 1‖² = 2 (1 - cos ‖x‖) ≤ ‖x‖²`
for `‖x‖ ≤ π`, and `‖exp (i x) - 1‖ ≤ 2 < π` otherwise. -/
theorem norm_expUnitary_sub_one_le (x : selfAdjoint A) :
    ‖(selfAdjoint.expUnitary x : A) - 1‖ ≤ ‖x‖ := by
  nontriviality A
  rcases le_or_gt ‖x‖ π with hx | hx
  · have hsq : ‖(selfAdjoint.expUnitary x : A) - 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [selfAdjoint.norm_sq_expUnitary_sub_one hx]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := ‖x‖)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  · calc ‖(selfAdjoint.expUnitary x : A) - 1‖ ≤ ‖(selfAdjoint.expUnitary x : A)‖ + ‖(1 : A)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [CStarRing.norm_coe_unitary, norm_one]; norm_num
      _ ≤ ‖x‖ := by linarith [Real.two_le_pi]

/-- **The exponential of `r t₀` is within `|r| ‖t₀‖` of `1`.** -/
theorem norm_expUnitary_smul_sub_one_le (r : ℝ) (t₀ : selfAdjoint A) :
    ‖(selfAdjoint.expUnitary (r • t₀) : A) - 1‖ ≤ |r| * ‖t₀‖ :=
  (norm_expUnitary_sub_one_le _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])

/-- The source of the exponential chart of radius `r` lies within `r` of `1`. -/
theorem norm_sub_one_lt_of_mem_expChart_source {r : ℝ} {u : unitary A}
    (hu : u ∈ (expChart (A := A) r).source) : ‖(u : A) - 1‖ < r := by
  obtain ⟨hu₂, hur⟩ := hu
  have hu₂' : ‖(u : A) - 1‖ < 2 := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hu₂
  have hur' : ‖argSelfAdjoint u‖ < r := by simpa using hur
  exact (norm_sub_one_le_norm_argSelfAdjoint hu₂').trans_lt hur'

theorem argSelfAdjoint_one : argSelfAdjoint (1 : unitary A) = 0 := by
  simpa [selfAdjoint.expUnitary_zero] using
    argSelfAdjoint_expUnitary (A := A) (x := 0) (by simpa using Real.pi_pos)

/-- The argument is small near `1`. -/
theorem exists_norm_argSelfAdjoint_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : unitary A, ‖(u : A) - 1‖ < δ → ‖argSelfAdjoint u‖ < ε := by
  have hcont : ContinuousAt (argSelfAdjoint : unitary A → selfAdjoint A) 1 :=
    continuousOn_argSelfAdjoint.continuousAt (isOpen_ball.mem_nhds (mem_ball_self two_pos))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (ball_mem_nhds _ hε))
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have := h (y := u) (by rwa [Subtype.dist_eq, dist_eq_norm])
  rwa [argSelfAdjoint_one, dist_zero_right] at this

/-- **The argument near `1` is an analytic function of the element**: there are a function `ℓ`
of the elements of `A`, analytic within `r` of `1` and inverse to `exp` on the ball of radius `r`
(the local logarithm `NormedSpace.exists_localLog`), and `arg u = -i ℓ u` for every unitary
within `r` of `1`. -/
theorem exists_argSelfAdjoint_eq_log : ∃ ℓ : A → A, ∃ r > 0,
    (∀ a : A, ‖a - 1‖ < r → AnalyticAt ℂ ℓ a) ∧
      (∀ x : A, ‖x‖ < r → ℓ (NormedSpace.exp x) = x) ∧
        ∀ u : unitary A, ‖(u : A) - 1‖ < r → (argSelfAdjoint u : A) = -(I • ℓ u) := by
  obtain ⟨ℓ, han, -, -, hle, -⟩ := NormedSpace.exists_localLog ℂ A
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 han.eventually_analyticAt
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 hle
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_norm_argSelfAdjoint_lt (A := A) hε₂
  refine ⟨ℓ, min (min ε₁ ε₂) (min ε₃ 2), by positivity, fun a ha ↦ h₁ ?_, fun x hx ↦ h₂ ?_,
    fun u hu ↦ ?_⟩
  · rw [dist_eq_norm]
    exact ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · rw [dist_zero_right]
    exact hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  · have hu₂ : ‖(u : A) - 1‖ < 2 := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have harg : ‖(argSelfAdjoint u : A)‖ < ε₂ :=
      h₃ u (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hℓ : ℓ (u : A) = I • (argSelfAdjoint u : A) := by
      conv_lhs => rw [← expUnitary_argSelfAdjoint hu₂, selfAdjoint.expUnitary_coe]
      refine h₂ ?_
      rw [dist_zero_right, norm_smul, norm_I, one_mul]
      exact harg
    rw [hℓ, smul_smul, I_mul_I, neg_one_smul, neg_neg]

/-- **The left translations are differentiable in the exponential chart**, for all small `r`:
the transition map `x ↦ arg (g exp (i x))` is `x ↦ ℜ (-i ℓ (g exp (i x)))` for the analytic
logarithm `ℓ` near `1` (`exists_argSelfAdjoint_eq_log`). -/
theorem eventually_differentiableOn_expChart [FiniteDimensional ℂ A] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : unitary A,
      DifferentiableOn ℝ (fun x ↦ expChart r (g * (expChart r).symm x))
        ((expChart r).target ∩ (expChart r).symm ⁻¹' ((g * ·) ⁻¹' (expChart r).source)) := by
  obtain ⟨ℓ, r₀, hr₀, han, -, harg⟩ := exists_argSelfAdjoint_eq_log (A := A)
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr g
  obtain ⟨-, hr⟩ := hr
  let ι : selfAdjoint A →L[ℝ] A := (selfAdjoint.submodule ℝ A).subtypeL
  let P : A →L[ℝ] selfAdjoint A := LinearMap.toContinuousLinearMap realPart
  let F : selfAdjoint A → selfAdjoint A :=
    fun x ↦ P (-(I • ℓ ((g : A) * NormedSpace.exp (I • ι x))))
  have hcoe (x : selfAdjoint A) :
      ((g * selfAdjoint.expUnitary x : unitary A) : A) = (g : A) * NormedSpace.exp (I • ι x) := by
    simp only [Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
    rfl
  refine DifferentiableOn.congr (f := F) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · -- `F` is differentiable at the points of the domain
    have hsrc : g * selfAdjoint.expUnitary x ∈ (expChart (A := A) r).source := hx.2
    have hnear : ‖(g : A) * NormedSpace.exp (I • ι x) - 1‖ < r₀ := by
      rw [← hcoe]
      exact (norm_sub_one_lt_of_mem_expChart_source hsrc).trans_le hr
    have hexp : DifferentiableAt ℝ (fun y : A ↦ NormedSpace.exp y) (I • ι x) :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).differentiableAt
    have hin : DifferentiableAt ℝ (fun y : selfAdjoint A ↦ (g : A) * NormedSpace.exp (I • ι y))
        x :=
      (hexp.comp x (ι.differentiableAt.const_smul I)).const_mul _
    exact (P.differentiableAt.comp x
      ((((han _ hnear).differentiableAt.restrictScalars ℝ).comp x hin).const_smul I).neg)
      |>.differentiableWithinAt
  · -- on the domain, `F` is the transition map
    have hsrc : g * selfAdjoint.expUnitary x ∈ (expChart (A := A) r).source := hx.2
    have hn := (norm_sub_one_lt_of_mem_expChart_source hsrc).trans_le hr
    change argSelfAdjoint (g * selfAdjoint.expUnitary x) = F x
    ext
    simp only [F, ← hcoe]
    rw [← harg _ hn, LinearMap.coe_toContinuousLinearMap', selfAdjoint.realPart_coe]

variable [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A] (μ : Measure (unitary A))
  [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (ν : Measure (selfAdjoint A))
  [ν.IsAddHaarMeasure]

/-- **Haar measure on the unitary group and Lebesgue measure in exponential coordinates have the
same null sets**: for all small `r`, a set of unitaries in the source of the exponential chart is
`μ`-null if and only if its set of arguments is `ν`-null. -/
theorem eventually_measure_expChart_source_inter_preimage_eq_zero_iff :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : Set (selfAdjoint A),
      μ ((expChart r).source ∩ expChart r ⁻¹' s) = 0 ↔ ν ((expChart r).target ∩ s) = 0 := by
  filter_upwards [eventually_differentiableOn_expChart (A := A)] with r hr s
  exact OpenPartialHomeomorph.measure_source_inter_preimage_eq_zero_iff μ ν hr s

/-- **Haar measure and Lebesgue measure in exponential coordinates are mutually absolutely
continuous** on the exponential chart, for all small `r`. -/
theorem eventually_absolutelyContinuous_expChart :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ν.restrict (expChart r).target).map selfAdjoint.expUnitary ≪ μ ∧
        μ.restrict (expChart r).source ≪
          (ν.restrict (expChart r).target).map selfAdjoint.expUnitary := by
  filter_upwards [eventually_differentiableOn_expChart (A := A)] with r hr
  exact ⟨OpenPartialHomeomorph.map_symm_restrict_absolutelyContinuous μ ν hr,
    OpenPartialHomeomorph.restrict_absolutelyContinuous_map_symm μ ν hr⟩

variable (A) in
/-- **The exponential average of translates** `g ↦ exp (i (∑ k, w k arg (a k g b k) + K)) P`. -/
noncomputable def expAverage {κ : Type*} [Fintype κ] (w : κ → ℝ) (a b : κ → unitary A)
    (K : selfAdjoint A) (P : unitary A) (g : unitary A) : unitary A :=
  selfAdjoint.expUnitary (∑ k, w k • argSelfAdjoint (a k * g * b k) + K) * P

omit [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A] in
/-- Near the base, the translates `a k g b k` stay within `2` of `1`: if `a k (a k₀)⁻¹` and
`(b k₀)⁻¹ b k` are within `δ ≤ 1/2` of `1` and `a k₀ g b k₀` is within `δ` of `1`, then
`‖a k g b k - 1‖ < 3 δ < 2`. -/
theorem mapsTo_mul_mul_ball {κ : Type*} (a b : κ → unitary A) (k₀ : κ) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hα : ∀ k, ‖((a k * (a k₀)⁻¹ : unitary A) : A) - 1‖ < δ)
    (hβ : ∀ k, ‖(((b k₀)⁻¹ * b k : unitary A) : A) - 1‖ < δ) (k : κ) :
    MapsTo (fun g ↦ a k * g * b k) {g | ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ}
      (ball 1 2) := by
  intro g hg
  have hg' : ‖((a k₀ * g * b k₀ : unitary A) : A) - 1‖ < δ := hg
  have hsplit : a k * g * b k = (a k * (a k₀)⁻¹) * (a k₀ * g * b k₀) * ((b k₀)⁻¹ * b k) := by
    group
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm, OneMemClass.coe_one]
  change ‖((a k * g * b k : unitary A) : A) - 1‖ < 2
  rw [hsplit]
  refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans_lt ?_
  linarith [hα k, hβ k]

omit [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A] in
/-- **Exponential averages of translates are continuous** where every translate is within `2` of
`1`. -/
theorem continuousOn_expUnitary_sum {κ : Type*} [Fintype κ] (w : κ → ℝ) (a b : κ → unitary A)
    (K : selfAdjoint A) (P : unitary A) {O : Set (unitary A)}
    (hO : ∀ k, MapsTo (fun g ↦ a k * g * b k) O (ball 1 2)) :
    ContinuousOn (expAverage A w a b K P) O := by
  have h1 (k : κ) : ContinuousOn (fun g ↦ argSelfAdjoint (a k * g * b k)) O :=
    continuousOn_argSelfAdjoint.comp
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn (hO k)
  exact (selfAdjoint.continuous_expUnitary.comp_continuousOn
    ((continuousOn_finsetSum _ fun k _ ↦ (h1 k).const_smul (w k)).add continuousOn_const)).mul
      continuousOn_const

end Unitary
