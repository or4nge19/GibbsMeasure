/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Covariance
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryMinimum

/-!
# Gauge covariance of the `SU(n)` background field

T. Bałaban, CMP 102 (1985), (181): `U(V^v) = U(V)^ṽ`, the background field of gauge transformed
coarse data is the gauge transform of the background field by the fine transformation `ṽ`
constant on the blocks, for the gauge group `SU(n)`. On the torus `(ℤ/LN)^ι`, one averaging step,
`A = M_n(ℂ)` with the `L²` operator norm, `τ = Tr`, in the exponential coordinates of a chart of
the `SU(n)` problem (`IsSpecialUnitaryBackgroundFieldChart`), for traceless generators `ω` of
coarse frames `v = exp (i ω)` near `1`. The `U(n)` statement is `BackgroundField/Covariance.lean`.

**Transport of constrained critical points** (`fderiv_apply_eq_zero_of_eventually_comp_eq`): a
local chart `Φ` with a local inverse, leaving the objective invariant and intertwining the
constraint with a chart `Φc` with a local left inverse, carries the kernel condition
`f′(x) = 0` on `ker g′(x)` from `x` to `Φ x`.

**Traceless and Hermitian data.** Near the flat field the link chart
`-i log (exp (i a) exp (i z) exp (-i a'))` has trace `tr a + tr z - tr a'`
(`eventually_trace_linkChart_eq_add`, by `Matrix.det_exp` and continuity), so that of traceless
data is traceless (`eventually_trace_linkChart`), and that of Hermitian
data is Hermitian (`eventually_star_linkChart`: the product is unitary); so are the gauge charts
of fields (`eventually_gaugeChart_mem_tracelessFields`,
`eventually_coarseGaugeChart_mem_tracelessFields`, `eventually_fieldStar_coarseGaugeChart`). The
traceless gauge charts `tracelessAxialGaugeChart` (projected by `tracelessAxialProj`) and
`tracelessCoarseGaugeChart` (projected by `tracelessProj`) are the gauge charts near the flat
field (`eventually_coe_tracelessAxialGaugeChart`, `eventually_coe_tracelessCoarseGaugeChart`),
analytic there, and inverted by `-ω`; the `SU(n)` objective is invariant
(`eventually_tracelessAxialWilson_tracelessAxialGaugeChart`) and the `SU(n)` constraint covariant
(`eventually_tracelessAxialConstraint_tracelessAxialGaugeChart`).

**Theorem** (`IsSpecialUnitaryBackgroundFieldChart.eventually_tracelessAxialGaugeChart`). For the
chart of a coarse constraint `G` covariant under the gauge charts near `0` (at (0.4) `coarseLogC`,
`eventually_coarseLogC_gaugeChart`) and traceless `(ω, b)` near `(0, 0)`,
`ψ (b^ω) = (Z(b)^ω, tracelessMultiplier (Z(b)^ω))`. In the group variables
(`IsSpecialUnitaryBackgroundFieldChart.eventually_expField_gaugeTransform`):
`exp (i b^ω) = (exp (i b))^v` and `exp (i Z(b^ω)) = (exp (i Z(b)))^ṽ`. For Hermitian traceless
`ω` and `b` (`IsSpecialUnitaryBackgroundFieldChart.eventually_specialUnitaryField_gaugeTransform`):
`b^ω` is Hermitian, and the special unitary background field of `b^ω` is the gauge transform of
that of `b` by the block-constant `SU(n)`-valued frames `exp (i ω (block x))`.

**Difference from the quoted statement.** CMP 102 (181) holds for all gauge transformations `v`,
the background field being defined on gauge orbits; here `v = exp (i ω)` is close to `1`, the
coordinates being exponential coordinates at the flat field.
-/

@[expose] public section

open Complex Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

/-! ### Constrained critical points are carried by equivariant charts -/

section Transport

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **Constrained critical points are carried by equivariant charts.** Let `Φ` be a local chart at
`x` with a local inverse `Ψ` near `Φ x`, leaving `f` invariant near `x` and intertwining the
constraint `g` with a chart `Φc` at `g x` that has a local left inverse `Ψc`. If `f′(x)` vanishes
on the kernel of `g′(x)`, then `f′(Φ x)` vanishes on the kernel of `g′(Φ x)`. -/
theorem fderiv_apply_eq_zero_of_eventually_comp_eq {f : E → G} {g : E → F} {Φ Ψ : E → E}
    {Φc Ψc : F → F} {x : E} (hf : DifferentiableAt ℂ f (Φ x)) (hg : DifferentiableAt ℂ g x)
    (hg' : DifferentiableAt ℂ g (Φ x)) (hΦ : DifferentiableAt ℂ Φ x)
    (hΨ : DifferentiableAt ℂ Ψ (Φ x)) (hΦc : DifferentiableAt ℂ Φc (g x))
    (hΨc : DifferentiableAt ℂ Ψc (Φc (g x))) (hfΦ : ∀ᶠ y in 𝓝 x, f (Φ y) = f y)
    (hgΦ : ∀ᶠ y in 𝓝 x, g (Φ y) = Φc (g y)) (hΦΨ : ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y)
    (hΨΦ : Ψ (Φ x) = x) (hΨcΦc : ∀ᶠ y in 𝓝 (g x), Ψc (Φc y) = y)
    (hker : ∀ k, fderiv ℂ g x k = 0 → fderiv ℂ f x k = 0) :
    ∀ k, fderiv ℂ g (Φ x) k = 0 → fderiv ℂ f (Φ x) k = 0 := by
  have K1 : fderiv ℂ Φ x ∘L fderiv ℂ Ψ (Φ x) = ContinuousLinearMap.id ℂ E := by
    have h := LatticeGauge.fderiv_comp_eq_of_eventuallyEq (φ := Φ) (χ := Ψ) (θ := id)
      (x := Φ x) (by rw [hΨΦ]; exact hΦ) hΨ hΦΨ
    rwa [hΨΦ, fderiv_id] at h
  have K2 : fderiv ℂ g (Φ x) ∘L fderiv ℂ Φ x = fderiv ℂ Φc (g x) ∘L fderiv ℂ g x := by
    rw [LatticeGauge.fderiv_comp_eq_of_eventuallyEq hg' hΦ hgΦ]
    exact fderiv_fun_comp x hΦc hg
  have K3 : fderiv ℂ Ψc (Φc (g x)) ∘L fderiv ℂ Φc (g x) = ContinuousLinearMap.id ℂ F := by
    have h := LatticeGauge.fderiv_comp_eq_of_eventuallyEq (φ := Ψc) (χ := Φc) (θ := id)
      (x := g x) hΨc hΦc hΨcΦc
    rwa [fderiv_id] at h
  have K4 : fderiv ℂ f (Φ x) ∘L fderiv ℂ Φ x = fderiv ℂ f x :=
    LatticeGauge.fderiv_comp_eq_of_eventuallyEq hf hΦ hfΦ
  intro k hk
  set k₀ := fderiv ℂ Ψ (Φ x) k
  have h1 : fderiv ℂ Φ x k₀ = k := by
    simpa using congrArg (fun T ↦ T k) K1
  have h2 : fderiv ℂ Φc (g x) (fderiv ℂ g x k₀) = 0 := by
    have h := congrArg (fun T ↦ T k₀) K2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h
    rw [← h, h1, hk]
  have h3 : fderiv ℂ g x k₀ = 0 := by
    have h := congrArg (fun T ↦ T (fderiv ℂ g x k₀)) K3
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq] at h
    rw [← h, h2, map_zero]
  have h4 := congrArg (fun T ↦ T k₀) K4
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h4
  rw [← h1, h4, hker k₀ h3]

end Transport

namespace LatticeGauge

/-! ### The gauge charts of Hermitian data are Hermitian -/

section Hermitian

variable {A : Type*} [CStarAlgebra A]

/-- **The link chart of Hermitian data is Hermitian** near the flat field:
`exp (i a) exp (i z) exp (-i a')` is unitary, and the local logarithm of a unitary near `1` is
`i` times its argument (`eventually_localLog_coe_unitary`). -/
theorem eventually_star_linkChart :
    ∀ᶠ p : A × A × A in 𝓝 0, star p.1 = p.1 → star p.2.1 = p.2.1 → star p.2.2 = p.2.2 →
      star (linkChart p.1 p.2.1 p.2.2) = linkChart p.1 p.2.1 p.2.2 := by
  filter_upwards [tendsto_conjExp.eventually (eventually_localLog_coe_unitary (A := A))] with
    p hp h₁ h₂ h₃
  set u : unitary A := selfAdjoint.expUnitary ⟨p.1, h₁⟩ * selfAdjoint.expUnitary ⟨p.2.1, h₂⟩ *
    star (selfAdjoint.expUnitary ⟨p.2.2, h₃⟩) with hu_def
  have hu : (u : A) = conjExp p.1 p.2.1 p.2.2 := by
    rw [hu_def, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star, selfAdjoint.expUnitary_coe,
      selfAdjoint.expUnitary_coe, selfAdjoint.expUnitary_coe, star_exp, star_smul, h₃,
      Complex.star_def, conj_I, neg_smul, conjExp]
  rw [linkChart, hp u hu, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  exact selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint u).2

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {N : ℕ} [NeZero N]

omit [Fintype ι] in
/-- The coarse gauge chart of Hermitian generators and Hermitian data is Hermitian near `0`. -/
theorem eventually_fieldStar_coarseGaugeChart [Finite ι] :
    ∀ᶠ q : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
      fieldStar q.1 = q.1 → fieldStar q.2 = q.2 →
        fieldStar (coarseGaugeChart q.1 q.2) = coarseGaugeChart q.1 q.2 := by
  have := Fintype.ofFinite ι
  have h (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ q : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
        fieldStar q.1 = q.1 → fieldStar q.2 = q.2 →
          star (coarseGaugeChart q.1 q.2 c) = coarseGaugeChart q.1 q.2 c := by
    have ht : Tendsto (coarseLinkTriple A c) (𝓝 0) (𝓝 0) := by
      simpa using (coarseLinkTriple A c).continuous.tendsto 0
    filter_upwards [ht.eventually eventually_star_linkChart] with q hq h₁ h₂
    exact hq (congrFun h₁ _) (congrFun h₂ c) (congrFun h₁ _)
  filter_upwards [Filter.eventually_all.2 h] with q hq h₁ h₂
  funext c
  exact hq c h₁ h₂

end Hermitian

/-! ### The gauge charts of traceless data are traceless -/

section Traceless

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The trace of the link chart is additive** near the flat field:
`tr (-i log (e^{ia} e^{iz} e^{-ia′})) = tr a + tr z - tr a′` for `n × n` matrices near `0`. Both
sides have the same `exp (i ·)`, by Lie's formula `det (exp X) = exp (tr X)` (`Matrix.det_exp`),
so they differ by `2π ℤ`, and by `0` near `0` by continuity. -/
theorem eventually_trace_linkChart_eq_add :
    ∀ᶠ p : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ in 𝓝 0,
      (linkChart p.1 p.2.1 p.2.2).trace = p.1.trace + p.2.1.trace - p.2.2.trace := by
  set f : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ → ℂ := fun p ↦
    (linkChart p.1 p.2.1 p.2.2).trace - (p.1.trace + p.2.1.trace - p.2.2.trace) with hf
  have hfc : ContinuousAt f 0 := by
    have h1 : ContinuousAt (fun p : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ ↦
        linkChart p.1 p.2.1 p.2.2) 0 := analyticAt_linkChart.continuousAt
    have h2 : Continuous (fun M : Matrix n n ℂ ↦ M.trace) :=
      (Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional
    refine (h2.continuousAt.comp h1).sub ?_
    exact ((h2.comp continuous_fst).add (h2.comp (continuous_fst.comp continuous_snd))).sub
      (h2.comp (continuous_snd.comp continuous_snd)) |>.continuousAt
  have hf0 : f 0 = 0 := by
    simp [hf, linkChart_self_zero]
  have hsmall : ∀ᶠ p in 𝓝 (0 : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ),
      ‖f p‖ < 2 * Real.pi := by
    have h2π : ‖f 0‖ < 2 * Real.pi := by rw [hf0, norm_zero]; positivity
    exact hfc.norm.eventually (gt_mem_nhds h2π)
  filter_upwards [eventually_exp_linkChart, hsmall] with p hp hps
  have hdet := congrArg Matrix.det hp
  rw [Matrix.det_exp, conjExp, Matrix.det_mul, Matrix.det_mul, Matrix.det_exp, Matrix.det_exp,
    Matrix.det_exp] at hdet
  simp only [Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul, ← Complex.exp_eq_exp_ℂ] at hdet
  rw [← Complex.exp_add, ← Complex.exp_add] at hdet
  have hexp : Complex.exp (I * f p) = 1 := by
    rw [hf]
    simp only
    rw [mul_sub, Complex.exp_sub, hdet, ← Complex.exp_sub]
    convert Complex.exp_zero using 2
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
  have hfk : f p = k * (2 * Real.pi) := by
    have hI : I ≠ 0 := I_ne_zero
    have : I * f p = I * (k * (2 * Real.pi)) := by rw [hk]; ring
    exact mul_left_cancel₀ hI this
  have hk0 : k = 0 := by
    have h2π : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hfk, norm_mul, h2π] at hps
    have : ‖(k : ℂ)‖ < 1 := by
      have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
      nlinarith [norm_nonneg (k : ℂ)]
    rw [Complex.norm_intCast] at this
    have : |(k : ℝ)| < 1 := this
    have := abs_lt.1 this
    have h1 : (k : ℝ) < 1 := this.2
    have h2 : (-1 : ℝ) < k := this.1
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    omega
  have : f p = 0 := by rw [hfk, hk0]; simp
  rw [hf] at this
  exact sub_eq_zero.1 this

/-- **The link chart of traceless data is traceless** near the flat field
(`eventually_trace_linkChart_eq_add`). -/
theorem eventually_trace_linkChart :
    ∀ᶠ p : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ in 𝓝 0, p.1.trace = 0 →
      p.2.1.trace = 0 → p.2.2.trace = 0 → (linkChart p.1 p.2.1 p.2.2).trace = 0 := by
  filter_upwards [eventually_trace_linkChart_eq_add] with p hp h₁ h₂ h₃
  rw [hp, h₁, h₂, h₃, add_zero, sub_zero]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- The gauge chart of traceless generators and a traceless field is traceless near `0`. -/
theorem eventually_gaugeChart_mem_tracelessFields [Finite ι] :
    ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in
      𝓝 0, q.1 ∈ tracelessFields n (ι → ZMod N) → q.2 ∈ tracelessFields n _ →
        gaugeChart L N q.1 q.2 ∈ tracelessFields n _ := by
  have := Fintype.ofFinite ι
  have h (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in
        𝓝 0, q.1 ∈ tracelessFields n (ι → ZMod N) → q.2 ∈ tracelessFields n _ →
          (gaugeChart L N q.1 q.2 l).trace = 0 := by
    have ht : Tendsto (linkTriple (Matrix n n ℂ) L N l) (𝓝 0) (𝓝 0) := by
      simpa using (linkTriple (Matrix n n ℂ) L N l).continuous.tendsto 0
    filter_upwards [ht.eventually eventually_trace_linkChart] with q hq h₁ h₂
    exact hq (h₁ _) (h₂ l) (h₁ _)
  filter_upwards [Filter.eventually_all.2 h] with q hq h₁ h₂ l
  exact hq l h₁ h₂

omit [Fintype ι] [NeZero L] in
/-- The coarse gauge chart of traceless generators and traceless data is traceless near `0`. -/
theorem eventually_coarseGaugeChart_mem_tracelessFields [Finite ι] :
    ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) in 𝓝 0,
      q.1 ∈ tracelessFields n (ι → ZMod N) → q.2 ∈ tracelessFields n _ →
        coarseGaugeChart q.1 q.2 ∈ tracelessFields n _ := by
  have := Fintype.ofFinite ι
  have h (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ q : ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) in 𝓝 0,
        q.1 ∈ tracelessFields n (ι → ZMod N) → q.2 ∈ tracelessFields n _ →
          (coarseGaugeChart q.1 q.2 c).trace = 0 := by
    have ht : Tendsto (coarseLinkTriple (Matrix n n ℂ) c) (𝓝 0) (𝓝 0) := by
      simpa using (coarseLinkTriple (Matrix n n ℂ) c).continuous.tendsto 0
    filter_upwards [ht.eventually eventually_trace_linkChart] with q hq h₁ h₂
    exact hq (h₁ _) (h₂ c) (h₁ _)
  filter_upwards [Filter.eventually_all.2 h] with q hq h₁ h₂ c
  exact hq c h₁ h₂

end Traceless

/-! ### The gauge charts on the traceless fields -/

section Charts

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The traceless projection of an axial field is axial. -/
theorem coe_tracelessProj_mem_axialFields
    {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ}
    (hW : W ∈ axialFields (Matrix n n ℂ) L N o) :
    (tracelessProj n _ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∈
      axialFields (Matrix n n ℂ) L N o := fun l hl ↦ by
  rw [coe_tracelessProj_apply, hW l hl, Matrix.trace_zero, zero_div, zero_smul, sub_zero]

variable (n L N o) in
/-- **The projection onto the traceless axial fields**: the traceless projection of the
projection onto the axial fields (`axialProj`). -/
noncomputable def tracelessAxialProj :
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →L[ℂ] tracelessAxialFields n L N o :=
  ((tracelessFields n _).subtypeL ∘L tracelessProj n _ ∘L
      (axialFields (Matrix n n ℂ) L N o).subtypeL ∘L axialProj (Matrix n n ℂ) L N o).codRestrict
    _ fun W ↦ (mem_tracelessAxialFields o).2
      ⟨coe_tracelessProj_mem_axialFields (axialProj (Matrix n n ℂ) L N o W).2,
        (tracelessProj n _ _).2⟩

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coe_tracelessAxialProj_of_mem {W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ}
    (hW : W ∈ tracelessAxialFields n L N o) :
    (tracelessAxialProj n L N o W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = W := by
  have h := (mem_tracelessAxialFields o).1 hW
  change ((tracelessProj n _ (axialProj (Matrix n n ℂ) L N o W :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) : tracelessFields n _) :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = W
  rw [coe_axialProj_of_mem h.1, tracelessProj_of_mem h.2]

variable (o) in
/-- **The gauge chart on the traceless axial fields** of traceless generators `ω`: the projection
of the gauge chart `gaugeChart L N ω Z` (exponential coordinates of the gauge transform of
`exp (i Z)` by the block-constant frames `exp (i ω (block x))`), which it is near the flat field
(`eventually_coe_tracelessAxialGaugeChart`). -/
noncomputable def tracelessAxialGaugeChart (ω : tracelessFields n (ι → ZMod N))
    (Z : tracelessAxialFields n L N o) : tracelessAxialFields n L N o :=
  tracelessAxialProj n L N o (gaugeChart L N (ω : (ι → ZMod N) → Matrix n n ℂ)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))

/-- **The coarse gauge chart on the traceless coarse fields**: the traceless projection of the
coarse gauge chart `coarseGaugeChart ω b`, which it is near the flat field
(`eventually_coe_tracelessCoarseGaugeChart`). -/
noncomputable def tracelessCoarseGaugeChart (ω : tracelessFields n (ι → ZMod N))
    (b : tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
    tracelessFields n (LatticeLink (ι → ZMod N) ι) :=
  tracelessProj n _ (coarseGaugeChart (ω : (ι → ZMod N) → Matrix n n ℂ)
    (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem tendsto_coe_prod_tracelessAxialFields :
    Tendsto (fun q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o ↦
      ((q.1 : (ι → ZMod N) → Matrix n n ℂ),
        (q.2 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))) (𝓝 0) (𝓝 0) := by
  have h₁ : Tendsto (fun q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o ↦
      (q.1 : (ι → ZMod N) → Matrix n n ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.comp continuous_fst).tendsto
      (0 : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o)
  have h₂ : Tendsto (fun q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o ↦
      (q.2 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.comp continuous_snd).tendsto
      (0 : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o)
  rw [← Prod.mk_zero_zero]
  exact h₁.prodMk_nhds h₂

omit [DecidableEq n] [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem tendsto_coe_prod_tracelessFields :
    Tendsto (fun q : tracelessFields n (ι → ZMod N) ×
        tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
      ((q.1 : (ι → ZMod N) → Matrix n n ℂ),
        (q.2 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))) (𝓝 0) (𝓝 0) := by
  have h₁ : Tendsto (fun q : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        (q.1 : (ι → ZMod N) → Matrix n n ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.comp continuous_fst).tendsto
      (0 : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have h₂ : Tendsto (fun q : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        (q.2 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.comp continuous_snd).tendsto
      (0 : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι))
  rw [← Prod.mk_zero_zero]
  exact h₁.prodMk_nhds h₂

omit [Fintype ι] in
/-- Near the flat field the traceless gauge chart is the gauge chart. -/
theorem eventually_coe_tracelessAxialGaugeChart [Finite ι] (ho : o.Nodup) :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o in 𝓝 0,
      (tracelessAxialGaugeChart o q.1 q.2 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
        gaugeChart L N (q.1 : (ι → ZMod N) → Matrix n n ℂ)
          (q.2 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) := by
  have := Fintype.ofFinite ι
  filter_upwards [tendsto_coe_prod_tracelessAxialFields.eventually
    eventually_gaugeChart_mem_tracelessFields] with q hq
  exact coe_tracelessAxialProj_of_mem ((mem_tracelessAxialFields o).2
    ⟨gaugeChart_mem_axialFields ho _ (coe_mem_axialFields o q.2),
      hq q.1.2 (coe_mem_tracelessFields o q.2)⟩)

omit [Fintype ι] [NeZero L] in
/-- Near the flat field the traceless coarse gauge chart is the coarse gauge chart. -/
theorem eventually_coe_tracelessCoarseGaugeChart [Finite ι] :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι) in
      𝓝 0, (tracelessCoarseGaugeChart q.1 q.2 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) =
        coarseGaugeChart (q.1 : (ι → ZMod N) → Matrix n n ℂ)
          (q.2 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) := by
  have := Fintype.ofFinite ι
  filter_upwards [tendsto_coe_prod_tracelessFields.eventually
    eventually_coarseGaugeChart_mem_tracelessFields] with q hq
  rw [tracelessCoarseGaugeChart, tracelessProj_of_mem (hq q.1.2 q.2.2)]

/-- The traceless gauge chart is analytic in the field near the flat field. -/
theorem eventually_analyticAt_tracelessAxialGaugeChart :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o in 𝓝 0,
      AnalyticAt ℂ (tracelessAxialGaugeChart o q.1) q.2 := by
  filter_upwards [tendsto_coe_prod_tracelessAxialFields.eventually
    (analyticAt_gaugeChart (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N)).eventually_analyticAt]
    with q hq
  have hin : AnalyticAt ℂ (fun Z : tracelessAxialFields n L N o ↦
      (((q.1 : (ι → ZMod N) → Matrix n n ℂ),
        (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) :
          ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)))
      q.2 :=
    analyticAt_const.prod ((tracelessAxialFields n L N o).subtypeL.analyticAt _)
  exact ((tracelessAxialProj n L N o).analyticAt _).comp
    (AnalyticAt.comp (g := fun p : ((ι → ZMod N) → Matrix n n ℂ) ×
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ↦ gaugeChart L N p.1 p.2)
      (f := fun Z : tracelessAxialFields n L N o ↦
        (((q.1 : (ι → ZMod N) → Matrix n n ℂ),
          (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) :
            ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)))
      (x := q.2) hq hin)

omit [NeZero L] in
/-- The traceless coarse gauge chart is analytic in the data near the flat field. -/
theorem eventually_analyticAt_tracelessCoarseGaugeChart :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι) in
      𝓝 0, AnalyticAt ℂ (tracelessCoarseGaugeChart q.1) q.2 := by
  filter_upwards [tendsto_coe_prod_tracelessFields.eventually
    (analyticAt_coarseGaugeChart (A := Matrix n n ℂ) (ι := ι) (N := N)).eventually_analyticAt]
    with q hq
  have hin : AnalyticAt ℂ (fun b : tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
      (((q.1 : (ι → ZMod N) → Matrix n n ℂ), (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) :
        ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))) q.2 :=
    analyticAt_const.prod ((tracelessFields n (LatticeLink (ι → ZMod N) ι)).subtypeL.analyticAt _)
  exact ((tracelessProj n _).analyticAt _).comp
    (AnalyticAt.comp (g := fun p : ((ι → ZMod N) → Matrix n n ℂ) ×
      (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ↦ coarseGaugeChart p.1 p.2)
      (f := fun b : tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        (((q.1 : (ι → ZMod N) → Matrix n n ℂ), (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) :
          ((ι → ZMod N) → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)))
      (x := q.2) hq hin)

omit [Fintype ι] in
/-- The traceless gauge chart tends to `0` at the flat field, jointly. -/
theorem tendsto_tracelessAxialGaugeChart [Finite ι] :
    Tendsto (fun q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o ↦
      tracelessAxialGaugeChart o q.1 q.2) (𝓝 0) (𝓝 0) := by
  have := Fintype.ofFinite ι
  have h := ((tracelessAxialProj n L N o).continuous.tendsto _).comp
    ((analyticAt_gaugeChart (A := Matrix n n ℂ) (ι := ι) (L := L)
      (N := N)).continuousAt.tendsto.comp (tendsto_coe_prod_tracelessAxialFields (n := n) (o := o)))
  simpa [Function.comp_def, gaugeChart_zero_zero, tracelessAxialGaugeChart] using h

omit [Fintype ι] [NeZero L] in
/-- The traceless coarse gauge chart tends to `0` at the flat field, jointly. -/
theorem tendsto_tracelessCoarseGaugeChart [Finite ι] :
    Tendsto (fun q : tracelessFields n (ι → ZMod N) ×
        tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
      tracelessCoarseGaugeChart q.1 q.2) (𝓝 0) (𝓝 0) := by
  have := Fintype.ofFinite ι
  have h := ((tracelessProj n (LatticeLink (ι → ZMod N) ι)).continuous.tendsto _).comp
    ((analyticAt_coarseGaugeChart (A := Matrix n n ℂ) (ι := ι)
      (N := N)).continuousAt.tendsto.comp (tendsto_coe_prod_tracelessFields (n := n)))
  simpa [Function.comp_def, coarseGaugeChart_zero_zero, tracelessCoarseGaugeChart] using h

/-! ### Invariance of the objective and covariance of the constraint on the traceless fields -/

/-- The `SU(n)` objective is invariant under the traceless gauge chart near the flat field. -/
theorem eventually_tracelessAxialWilson_tracelessAxialGaugeChart (ho : o.Nodup) :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o in 𝓝 0,
      tracelessAxialWilson n L N o (tracelessAxialGaugeChart o q.1 q.2) =
        tracelessAxialWilson n L N o q.2 := by
  filter_upwards [eventually_coe_tracelessAxialGaugeChart ho,
    tendsto_coe_prod_tracelessAxialFields.eventually
      (eventually_wilsonActionC_gaugeChart (τ := traceCLM n) (ι := ι) (L := L) (N := N)
        traceCLM_mul_comm)] with q h₁ h₂
  change wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
      (tracelessAxialGaugeChart o q.1 q.2 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
    wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
      (q.2 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)
  rw [h₁]
  exact h₂

omit [Fintype ι] in
/-- **Covariance of the `SU(n)` constraint under the traceless gauge charts** near the flat
field, for a coarse constraint `G` covariant under the gauge charts near `0` and mapping
traceless fields to traceless fields near `0` (at (0.4) `eventually_coarseLogC_gaugeChart`,
`eventually_coarseLogC_mem_tracelessFields`). -/
theorem eventually_tracelessAxialConstraint_tracelessAxialGaugeChart [Finite ι] (ho : o.Nodup)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2)) :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o in 𝓝 0,
      tracelessAxialConstraint n L N o G (tracelessAxialGaugeChart o q.1 q.2) =
        tracelessCoarseGaugeChart q.1 (tracelessAxialConstraint n L N o G q.2) := by
  have := Fintype.ofFinite ι
  have h₂ : Tendsto (fun q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o ↦
      (q.2 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_snd.tendsto (0 : ((ι → ZMod N) → Matrix n n ℂ) ×
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))).comp
        (tendsto_coe_prod_tracelessAxialFields (n := n) (o := o))
  filter_upwards [eventually_coe_tracelessAxialGaugeChart ho,
    tendsto_coe_prod_tracelessAxialFields.eventually hGω, h₂.eventually hGt] with q h₁ h₂ h₃
  rw [tracelessAxialConstraint_apply, tracelessAxialConstraint_apply, h₁, h₂,
    tracelessCoarseGaugeChart, tracelessProj_of_mem (h₃ (coe_mem_tracelessFields o q.2))]

omit [Fintype ι] in
/-- **The traceless gauge chart of the opposite generators inverts the traceless gauge chart**
near the flat field (`eventually_gaugeChart_neg_gaugeChart`). -/
theorem eventually_tracelessAxialGaugeChart_neg_tracelessAxialGaugeChart [Finite ι] (ho : o.Nodup) :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessAxialFields n L N o in 𝓝 0,
      tracelessAxialGaugeChart o (-q.1) (tracelessAxialGaugeChart o q.1 q.2) = q.2 := by
  have := Fintype.ofFinite ι
  filter_upwards [eventually_coe_tracelessAxialGaugeChart ho,
    tendsto_coe_prod_tracelessAxialFields.eventually
      (eventually_gaugeChart_neg_gaugeChart (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N))]
    with q h₁ h₂
  apply Subtype.ext
  change (tracelessAxialProj n L N o (gaugeChart L N ((-q.1 : tracelessFields n (ι → ZMod N)) :
    (ι → ZMod N) → Matrix n n ℂ) (tracelessAxialGaugeChart o q.1 q.2 :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) :
        LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = q.2
  rw [h₁, Submodule.coe_neg, h₂, coe_tracelessAxialProj_of_mem q.2.2]

omit [Fintype ι] [NeZero L] in
/-- The traceless coarse gauge chart of the opposite generators inverts the traceless coarse
gauge chart near the flat field. -/
theorem eventually_tracelessCoarseGaugeChart_neg_tracelessCoarseGaugeChart [Finite ι] :
    ∀ᶠ q : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι) in
      𝓝 0, tracelessCoarseGaugeChart (-q.1) (tracelessCoarseGaugeChart q.1 q.2) = q.2 := by
  have := Fintype.ofFinite ι
  filter_upwards [eventually_coe_tracelessCoarseGaugeChart,
    tendsto_coe_prod_tracelessFields.eventually
      (eventually_coarseGaugeChart_neg_coarseGaugeChart (A := Matrix n n ℂ) (ι := ι) (N := N))]
    with q h₁ h₂
  change tracelessProj n _ (coarseGaugeChart ((-q.1 : tracelessFields n (ι → ZMod N)) :
    (ι → ZMod N) → Matrix n n ℂ) (tracelessCoarseGaugeChart q.1 q.2 :
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) = q.2
  rw [h₁, Submodule.coe_neg, h₂, tracelessProj_coe]

end Charts

/-! ### Gauge covariance of the `SU(n)` background field -/

section Covariance

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}

/-- **Gauge covariance of the `SU(n)` background field** (T. Bałaban, CMP 102 (1985), (181):
`U(V^v) = U(V)^ṽ`, gauge group `SU(n)`, in exponential coordinates). For a chart `ψ` of the
constrained critical points of the `SU(n)` problem for a coarse constraint `G` (vanishing and
analytic at `0` with linearisation `linearAverageC`, traceless near `0`, covariant under the gauge
charts near `0`: at (0.4) `coarseLogC`, `eventually_coarseLogC_gaugeChart`) and traceless
generators `ω` near `0` of coarse frames `v = exp (i ω)` (in `SL(n, ℂ)`; in `SU(n)` for Hermitian
`ω`), with block-constant fine frames `ṽ = exp (i ω (block x))`: for traceless coarse data `b`
near `0`, the background field of the gauge transformed data `b^ω = tracelessCoarseGaugeChart ω b`
is the gauge transform `Z(b)^ω = tracelessAxialGaugeChart o ω Z(b)` of the background field of
`b`, with multiplier `tracelessMultiplier n L N o G (Z(b)^ω)`. The proof: the gauge chart carries
constrained critical points to constrained critical points
(`fderiv_apply_eq_zero_of_eventually_comp_eq`, the objective being invariant and the constraint
covariant), and near `(0, 0, 0)` the chart is the only one. -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_tracelessAxialGaugeChart
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ G) (ho : o.Nodup)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2)) :
    ∀ᶠ p : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι) in
      𝓝 0, ψ (tracelessCoarseGaugeChart p.1 p.2) = (tracelessAxialGaugeChart o p.1 (ψ p.2).1,
        tracelessMultiplier n L N o G (tracelessAxialGaugeChart o p.1 (ψ p.2).1)) := by
  have hp1 : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ p.1) (𝓝 0) (𝓝 0) := by
    simpa using continuous_fst.tendsto (0 : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have hp2 : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ p.2) (𝓝 0) (𝓝 0) := by
    simpa using continuous_snd.tendsto (0 : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have hZb := hψ.tendsto_fst.comp hp2
  have hT : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ (p.1, (ψ p.2).1)) (𝓝 0) (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    exact hp1.prodMk_nhds hZb
  have hZp : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        tracelessAxialGaugeChart o p.1 (ψ p.2).1) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_tracelessAxialGaugeChart (n := n) (ι := ι) (L := L) (N := N) (o := o)).comp hT
  have hT' : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        (-p.1, tracelessAxialGaugeChart o p.1 (ψ p.2).1)) (𝓝 0) (𝓝 0) := by
    have h := hp1.neg.prodMk_nhds hZp
    rwa [neg_zero, Prod.mk_zero_zero] at h
  have hc : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ tracelessCoarseGaugeChart p.1 p.2) (𝓝 0)
      (𝓝 0) := tendsto_tracelessCoarseGaugeChart (n := n) (ι := ι) (N := N)
  have hb'' : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
        (-p.1, tracelessCoarseGaugeChart p.1 p.2)) (𝓝 0) (𝓝 0) := by
    have h := hp1.neg.prodMk_nhds hc
    rwa [neg_zero, Prod.mk_zero_zero] at h
  have hS : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ (tracelessCoarseGaugeChart p.1 p.2,
        (tracelessAxialGaugeChart o p.1 (ψ p.2).1,
          tracelessMultiplier n L N o G (tracelessAxialGaugeChart o p.1 (ψ p.2).1))))
      (𝓝 0) (𝓝 (0, (0, 0))) := by
    have hm : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
        tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
          tracelessMultiplier n L N o G (tracelessAxialGaugeChart o p.1 (ψ p.2).1)) (𝓝 0)
            (𝓝 0) := by
      simpa only [Function.comp_def] using (tendsto_tracelessMultiplier (n := n) (L := L)
        (N := N) (G := G) o hG.2.1 hG.2.2).comp hZp
    exact hc.prodMk_nhds (hZp.prodMk_nhds hm)
  have Jg : ∀ᶠ Z in 𝓝 (0 : tracelessAxialFields n L N o),
      AnalyticAt ℂ (tracelessAxialConstraint n L N o G) Z :=
    (analyticAt_tracelessAxialConstraint_zero (n := n) (L := L) (N := N) (G := G) o
      hG.2.1).eventually_analyticAt
  filter_upwards [hp2.eventually hψ.2.2.1, hS.eventually hψ.2.2.2,
    hZp.eventually (eventually_isUnit_tracelessConstraintFace (n := n) (L := L) (N := N)
      (G := G) o hG.2.1 hG.2.2),
    hT.eventually (eventually_nhds_slice
      (eventually_tracelessAxialWilson_tracelessAxialGaugeChart ho)),
    hT.eventually (eventually_nhds_slice
      (eventually_tracelessAxialConstraint_tracelessAxialGaugeChart ho hGt hGω)),
    hT'.eventually (eventually_nhds_slice
      (eventually_tracelessAxialGaugeChart_neg_tracelessAxialGaugeChart ho)),
    hT.eventually (eventually_tracelessAxialGaugeChart_neg_tracelessAxialGaugeChart ho),
    eventually_nhds_slice (eventually_tracelessCoarseGaugeChart_neg_tracelessCoarseGaugeChart
      (n := n) (ι := ι) (N := N)),
    hT.eventually (eventually_analyticAt_tracelessAxialGaugeChart (o := o)),
    hT'.eventually (eventually_analyticAt_tracelessAxialGaugeChart (o := o)),
    eventually_analyticAt_tracelessCoarseGaugeChart (n := n) (ι := ι) (N := N),
    hb''.eventually (eventually_analyticAt_tracelessCoarseGaugeChart (n := n) (ι := ι) (N := N)),
    hZb.eventually Jg, hZp.eventually Jg] with
    p e1 e2 e3 s1 s2 s3 s4 s5 a1 a2 a3 a4 g1 g2
  have hgZb : tracelessAxialConstraint n L N o G (ψ p.2).1 = p.2 := e1.1
  have hker := fderiv_apply_eq_zero_of_eventually_comp_eq
    (f := tracelessAxialWilson n L N o) (g := tracelessAxialConstraint n L N o G)
    (Φ := tracelessAxialGaugeChart o p.1) (Ψ := tracelessAxialGaugeChart o (-p.1))
    (Φc := tracelessCoarseGaugeChart p.1) (Ψc := tracelessCoarseGaugeChart (-p.1))
    (x := (ψ p.2).1) (analyticAt_tracelessAxialWilson o _).differentiableAt
    g1.differentiableAt g2.differentiableAt a1.differentiableAt a2.differentiableAt
    (by rw [hgZb]; exact a3.differentiableAt) (by rw [hgZb]; exact a4.differentiableAt) s1 s2
    (s3.mono fun y hy ↦ by simpa only [neg_neg] using hy) s4 (by rw [hgZb]; exact s5)
    fun k hk ↦ by rw [e1.2, ContinuousLinearMap.comp_apply, hk, map_zero]
  have hcrit := eq_tracelessMultiplier_comp_of_isUnit o e3 hker
  have hcon : tracelessAxialConstraint n L N o G
      (tracelessAxialGaugeChart o p.1 (ψ p.2).1) =
      tracelessCoarseGaugeChart p.1 p.2 := by
    rw [s2.self_of_nhds, hgZb]
  exact e2.1 ⟨hcon, hcrit⟩

/-- **(181) for `SU(n)` in the group variables**: near the flat field and `v = 1`, the coarse
data `exp (i b^ω)` are the gauge transform `(exp (i b))^v` of `exp (i b)` by `v = exp (i ω)`, and
the background field `exp (i Z(b^ω))` is the gauge transform `(exp (i Z(b)))^ṽ` by the
block-constant frames `ṽ = exp (i ω (block x))`: `U(V^v) = U(V)^ṽ`, for traceless generators
`ω` and traceless data `b`, for the chart of a constraint `G` as in
`IsSpecialUnitaryBackgroundFieldChart.eventually_tracelessAxialGaugeChart`. -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_expField_gaugeTransform
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ G) (ho : o.Nodup)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2)) :
    ∀ᶠ p : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι) in
      𝓝 0,
      expField (tracelessCoarseGaugeChart p.1 p.2 :
          LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (coarseFrames (p.1 : (ι → ZMod N) → Matrix n n ℂ))
          (expField (p.2 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) ∧
      expField ((ψ (tracelessCoarseGaugeChart p.1 p.2)).1 :
          LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (blockFrames L N (p.1 : (ι → ZMod N) → Matrix n n ℂ))
          (expField ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) := by
  have hp1 : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ p.1) (𝓝 0) (𝓝 0) := by
    simpa using continuous_fst.tendsto (0 : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have hp2 : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ p.2) (𝓝 0) (𝓝 0) := by
    simpa using continuous_snd.tendsto (0 : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have hT : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ (p.1, (ψ p.2).1)) (𝓝 0) (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    exact hp1.prodMk_nhds (hψ.tendsto_fst.comp hp2)
  have hTc : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ ((p.1 : (ι → ZMod N) → Matrix n n ℂ),
        ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_coe_prod_tracelessAxialFields (n := n) (o := o)).comp hT
  filter_upwards [hψ.eventually_tracelessAxialGaugeChart ho hG hGt hGω,
    eventually_coe_tracelessCoarseGaugeChart (n := n) (ι := ι) (N := N),
    tendsto_coe_prod_tracelessFields.eventually
      (eventually_expField_coarseGaugeChart (A := Matrix n n ℂ) (ι := ι) (N := N)),
    hT.eventually (eventually_coe_tracelessAxialGaugeChart ho),
    hTc.eventually
      (eventually_expField_gaugeChart (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N))] with
    p h₁ h₂ h₃ h₄ h₅
  refine ⟨by rw [h₂]; exact h₃, ?_⟩
  rw [h₁, h₄]
  exact h₅

/-- The inverse of a special unitary field is `exp (-i Z)`. -/
theorem coe_specialUnitaryField_inv {Y : Type*} (Z : Y → Matrix n n ℂ) (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n Y) (l : Y) :
    (((specialUnitaryField Z hZ htr l)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      exp (-(I • Z l)) := by
  change ((star (specialUnitaryField Z hZ htr l) : Matrix.specialUnitaryGroup n ℂ) :
    Matrix n n ℂ) = _
  rw [Matrix.specialUnitaryGroup.coe_star, coe_specialUnitaryField, star_exp, star_smul,
    ← fieldStar_apply, hZ, Complex.star_def, conj_I,
    neg_smul]

omit [Fintype ι] [LinearOrder ι] in
/-- **Gauge transforms of exponential fields in `SU(n)`**: if `exp (i Z′)` is the gauge transform
of `exp (i Z)` by the frames `exp (i ω (f x))`, for Hermitian traceless `Z`, `Z′`, `ω`, then the
special unitary field of `Z′` is the gauge transform of that of `Z` by the `SU(n)`-valued frames
`exp (i ω (f x))`. -/
theorem specialUnitaryField_eq_gaugeTransform_of_expField_eq {X S : Type*} [AddCommGroup X]
    {e : ι → X} (f : X → S) {ω : S → Matrix n n ℂ} (hω : fieldStar ω = ω)
    (hωtr : ω ∈ tracelessFields n S) {Z Z' : LatticeLink X ι → Matrix n n ℂ}
    (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (hZ' : fieldStar Z' = Z')
    (htr' : Z' ∈ tracelessFields n _)
    (h : expField Z' = gaugeTransform LatticeLink.site (LatticeLink.target e)
      (fun x ↦ expUnit (I • ω (f x))) (expField Z)) :
    specialUnitaryField Z' hZ' htr' = gaugeTransform LatticeLink.site (LatticeLink.target e)
      (specialUnitaryField ω hω hωtr ∘ f) (specialUnitaryField Z hZ htr) := by
  funext l
  apply Subtype.ext
  have hl := congrArg (fun U ↦ ((U l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) h
  simp only [coe_expField, gaugeTransform_apply, Units.val_mul, coe_expUnit, coe_expUnit_inv] at hl
  rw [coe_specialUnitaryField, hl, gaugeTransform_apply, Submonoid.coe_mul, Submonoid.coe_mul,
    Function.comp_apply, Function.comp_apply, coe_specialUnitaryField_inv,
    coe_specialUnitaryField, coe_specialUnitaryField]

/-- **(181) for `SU(n)` with special unitary frames** (T. Bałaban, CMP 102 (1985), (181):
`U(V^v) = U(V)^ṽ`). For Hermitian traceless generators `ω` near `0`, so that the coarse frames
`v = exp (i ω)` are in `SU(n)`, and Hermitian traceless coarse data `b` near `0`, so that
`V = exp (i b)` is special unitary: the gauge transformed data `b^ω = tracelessCoarseGaugeChart ω b`
are Hermitian with `exp (i b^ω) = V^v`, and the special unitary background field of `b^ω` is the
gauge transform of that of `b` by the block-constant `SU(n)`-valued frames
`ṽ = exp (i ω (block x))`; for the chart of a constraint `G` as in
`IsSpecialUnitaryBackgroundFieldChart.eventually_tracelessAxialGaugeChart` commuting with the
adjoint near `0`. -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_specialUnitaryField_gaugeTransform
    {ψ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
      tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hψ : IsSpecialUnitaryBackgroundFieldChart n L N o ψ G) (ho : o.Nodup)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGω : ∀ᶠ p : ((ι → ZMod N) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) in 𝓝 0,
      G (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (G p.2))
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c)) :
    ∀ᶠ p : tracelessFields n (ι → ZMod N) × tracelessFields n (LatticeLink (ι → ZMod N) ι) in
      𝓝 0, ∀ (hω : fieldStar (p.1 : (ι → ZMod N) → Matrix n n ℂ) = p.1)
        (hb : fieldStar (p.2 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = p.2),
      ∃ (hb' : fieldStar (tracelessCoarseGaugeChart p.1 p.2 :
          LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = tracelessCoarseGaugeChart p.1 p.2)
        (hZ : fieldStar ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
          (ψ p.2).1)
        (hZ' : fieldStar ((ψ (tracelessCoarseGaugeChart p.1 p.2)).1 :
          LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
            (ψ (tracelessCoarseGaugeChart p.1 p.2)).1),
        specialUnitaryField _ hb' (tracelessCoarseGaugeChart p.1 p.2).2 =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (specialUnitaryField _ hω p.1.2) (specialUnitaryField _ hb p.2.2) ∧
          specialUnitaryField _ hZ' (coe_mem_tracelessFields o _) =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (specialUnitaryField _ hω p.1.2 ∘ torusBlockIndex L N)
              (specialUnitaryField _ hZ (coe_mem_tracelessFields o _)) := by
  have hp2 : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ p.2) (𝓝 0) (𝓝 0) := by
    simpa using continuous_snd.tendsto (0 : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι))
  have hc : Tendsto (fun p : tracelessFields n (ι → ZMod N) ×
      tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦ tracelessCoarseGaugeChart p.1 p.2) (𝓝 0)
      (𝓝 0) := tendsto_tracelessCoarseGaugeChart (n := n) (ι := ι) (N := N)
  filter_upwards [hψ.eventually_expField_gaugeTransform ho hG hGt hGω,
    eventually_coe_tracelessCoarseGaugeChart (n := n) (ι := ι) (N := N),
    tendsto_coe_prod_tracelessFields.eventually
      (eventually_fieldStar_coarseGaugeChart (A := Matrix n n ℂ) (ι := ι) (N := N)),
    hp2.eventually (hψ.eventually_tracelessAxialStar hG.2.1 hGs),
    hc.eventually (hψ.eventually_tracelessAxialStar hG.2.1 hGs)] with p hE hcoe hH hZ hZ' hω hb
  have hb' : fieldStar (tracelessCoarseGaugeChart p.1 p.2 :
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) = tracelessCoarseGaugeChart p.1 p.2 := by
    rw [hcoe]
    exact hH hω hb
  obtain ⟨hZs, -⟩ := hZ (Subtype.ext hb)
  obtain ⟨hZs', -⟩ := hZ' (Subtype.ext hb')
  exact ⟨hb', congrArg Subtype.val hZs, congrArg Subtype.val hZs',
    specialUnitaryField_eq_gaugeTransform_of_expField_eq id hω p.1.2 _ _ _ _ hE.1,
    specialUnitaryField_eq_gaugeTransform_of_expField_eq (torusBlockIndex L N) hω p.1.2 _ _ _ _
      hE.2⟩

end Covariance

end LatticeGauge
