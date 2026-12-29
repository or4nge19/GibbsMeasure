/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Minimum
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog

/-!
# Gauge covariance of the background field

T. Bałaban, CMP 102 (1985), (181): `U(V^v) = U(V)^ṽ`, the background field of gauge transformed
coarse data is the gauge transform of the background field, by the fine gauge transformation
`ṽ` constant on the blocks. On the torus `(ℤ/LN)^ι`, one averaging step, in the exponential
coordinates of the background-field chart (`IsBackgroundFieldChart`), for coarse frames
`v = exp (i ω)` close to `1` in `G^c`.

**Objects.** The link chart `linkChart a z a' = -i log (exp (i a) exp (i z) exp (-i a'))`
(`conjExp`), analytic at `0` (`analyticAt_linkChart`), inverted by the inverse frames
(`eventually_linkChart_neg_linkChart`). The gauge chart of a fine field (`gaugeChart L N ω Z`,
with the block-constant frames `blockFrames L N ω`) and of a coarse field
(`coarseGaugeChart ω b`, with the frames `coarseFrames ω`): near the flat field, their
exponentials are the gauge transforms (`eventually_expField_gaugeChart`,
`eventually_expField_coarseGaugeChart`), they are analytic jointly in `(ω, Z)`
(`analyticAt_gaugeChart`, `analyticAt_coarseGaugeChart`) and inverted by `-ω`. The fine chart
preserves the axial gauge (`gaugeChart_mem_axialFields`: the frames are constant on the blocks);
on the axial fields it is `axialGaugeChart` (with the projection `axialProj`).

**Invariance and covariance.** The holomorphic Wilson action is gauge invariant
(`wilsonActionC_eq_of_expField_eq`), and the constraint is covariant: the block average of the
block-constant gauge transform is the coarse gauge transform of the block average
(`eventually_coarseLogC_gaugeChart`; the loops of (0.4) are conjugated by the frame at the block
centre, `NormedSpace.eventually_localLog_exp_mul_mul_exp_neg`, and the straight transport by the
frames of the two block centres).

**Theorem** (`IsBackgroundFieldChart.eventually_axialGaugeChart`). For `(ω, b)` near `(0, 0)`,
`ψ (b^ω) = (Z(b)^ω, multiplier (Z(b)^ω))`: the gauge chart maps constrained critical points to
constrained critical points (the kernel of the derivative of the constraint is carried along by
the derivatives of the charts, which are invertible), and the chart is the only constrained
critical point near the flat field. In the group variables
(`IsBackgroundFieldChart.eventually_expField_gaugeTransform`):
`exp (i b^ω) = (exp (i b))^v` and `exp (i Z(b^ω)) = (exp (i Z(b)))^ṽ`.

**Difference from the quoted statement.** CMP 102 (181) holds for all gauge transformations
`v`, the background field being defined on gauge orbits; here `v` is close to `1` (generators
`ω` near `0`), the coordinates being exponential coordinates at the flat field.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The gauge chart of a link -/

section Conj

/-- The conjugate `exp (i a) exp (i z) exp (-i a')` of `exp (i z)` by the frames `exp (i a)`,
`exp (i a')`. -/
noncomputable def conjExp (a z a' : A) : A :=
  exp (I • a) * exp (I • z) * exp (-(I • a'))

/-- The gauge chart of a link: `-i log (exp (i a) exp (i z) exp (-i a'))`. -/
noncomputable def linkChart (a z a' : A) : A :=
  -(I • localLog ℂ A (conjExp a z a'))

theorem exp_mul_exp_neg_cstar (a : A) : exp a * exp (-a) = 1 := by
  simpa using exp_neg_mul_exp_cstar (-a)

theorem conjExp_zero : conjExp (0 : A) 0 0 = 1 := by
  simp [conjExp]

theorem conjExp_self_zero (a : A) : conjExp a 0 a = 1 := by
  rw [conjExp, smul_zero, NormedSpace.exp_zero, mul_one, exp_mul_exp_neg_cstar]

theorem linkChart_self_zero (a : A) : linkChart a 0 a = 0 := by
  rw [linkChart, conjExp_self_zero, (localLog_spec ℂ A).2.1, smul_zero, neg_zero]

theorem continuous_conjExp : Continuous fun p : A × A × A ↦ conjExp p.1 p.2.1 p.2.2 := by
  unfold conjExp
  exact ((continuous_exp_cstar.comp (continuous_fst.const_smul I)).mul
    (continuous_exp_cstar.comp ((continuous_fst.comp continuous_snd).const_smul I))).mul
    (continuous_exp_cstar.comp ((continuous_snd.comp continuous_snd).const_smul I).neg)

theorem analyticAt_conjExp (q : A × A × A) :
    AnalyticAt ℂ (fun p : A × A × A ↦ conjExp p.1 p.2.1 p.2.2) q := by
  have h₁ : AnalyticAt ℂ (fun p : A × A × A ↦ I • p.1) q :=
    (I • ContinuousLinearMap.fst ℂ A (A × A)).analyticAt q
  have h₂ : AnalyticAt ℂ (fun p : A × A × A ↦ I • p.2.1) q :=
    (I • (ContinuousLinearMap.fst ℂ A A).comp (ContinuousLinearMap.snd ℂ A (A × A))).analyticAt q
  have h₃ : AnalyticAt ℂ (fun p : A × A × A ↦ -(I • p.2.2)) q :=
    (-(I • (ContinuousLinearMap.snd ℂ A A).comp
      (ContinuousLinearMap.snd ℂ A (A × A)))).analyticAt q
  unfold conjExp
  exact (((exp_analytic (𝕂 := ℂ) _).comp h₁).mul ((exp_analytic (𝕂 := ℂ) _).comp h₂)).mul
    ((exp_analytic (𝕂 := ℂ) _).comp h₃)

/-- **The link chart is analytic at the flat field.** -/
theorem analyticAt_linkChart :
    AnalyticAt ℂ (fun p : A × A × A ↦ linkChart p.1 p.2.1 p.2.2) 0 := by
  have h0 : conjExp (0 : A × A × A).1 (0 : A × A × A).2.1 (0 : A × A × A).2.2 = 1 :=
    conjExp_zero
  have hl : AnalyticAt ℂ (localLog ℂ A)
      (conjExp (0 : A × A × A).1 (0 : A × A × A).2.1 (0 : A × A × A).2.2) := by
    rw [h0]
    exact (localLog_spec ℂ A).1
  have h := AnalyticAt.comp (g := localLog ℂ A)
    (f := fun p : A × A × A ↦ conjExp p.1 p.2.1 p.2.2) hl (analyticAt_conjExp 0)
  have h' : AnalyticAt ℂ (fun p : A × A × A ↦ -(I • localLog ℂ A (conjExp p.1 p.2.1 p.2.2))) 0 :=
    (h.fun_const_smul (c := I)).fun_neg
  exact h'

theorem tendsto_conjExp :
    Tendsto (fun p : A × A × A ↦ conjExp p.1 p.2.1 p.2.2) (𝓝 0) (𝓝 1) := by
  have h := continuous_conjExp.tendsto (0 : A × A × A)
  rwa [show conjExp (0 : A × A × A).1 (0 : A × A × A).2.1 (0 : A × A × A).2.2 = 1 from
    conjExp_zero] at h

/-- Near the flat field the exponential of the link chart is the conjugate. -/
theorem eventually_exp_linkChart :
    ∀ᶠ p : A × A × A in 𝓝 0, exp (I • linkChart p.1 p.2.1 p.2.2) = conjExp p.1 p.2.1 p.2.2 := by
  filter_upwards [tendsto_conjExp.eventually (localLog_spec ℂ A).2.2.2.2] with p hp
  rw [linkChart, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, hp]

/-- **The link chart of the inverse frames inverts the link chart** near the flat field. -/
theorem eventually_linkChart_neg_linkChart :
    ∀ᶠ p : A × A × A in 𝓝 0, linkChart (-p.1) (linkChart p.1 p.2.1 p.2.2) (-p.2.2) = p.2.1 := by
  have hz : Tendsto (fun p : A × A × A ↦ I • p.2.1) (𝓝 0) (𝓝 0) := by
    have := ((continuous_fst.comp continuous_snd).const_smul I).tendsto (0 : A × A × A)
    simpa [Function.comp_def, Pi.smul_def] using this
  filter_upwards [eventually_exp_linkChart, hz.eventually (localLog_spec ℂ A).2.2.2.1] with p hp hl
  have hc : conjExp (-p.1) (linkChart p.1 p.2.1 p.2.2) (-p.2.2) = exp (I • p.2.1) := by
    rw [conjExp, hp, conjExp, smul_neg, smul_neg, neg_neg]
    calc exp (-(I • p.1)) * (exp (I • p.1) * exp (I • p.2.1) * exp (-(I • p.2.2))) *
          exp (I • p.2.2)
        = (exp (-(I • p.1)) * exp (I • p.1)) * exp (I • p.2.1) *
            (exp (-(I • p.2.2)) * exp (I • p.2.2)) := by noncomm_ring
      _ = exp (I • p.2.1) := by rw [exp_neg_mul_exp_cstar, exp_neg_mul_exp_cstar, one_mul,
            mul_one]
  rw [linkChart, hc, hl, smul_smul, I_mul_I, neg_one_smul, neg_neg]

end Conj

/-! ### Invariance of the action -/

section Action

variable {X : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]

/-- **The holomorphic Wilson action is gauge invariant**: if `exp (i W)` is the gauge transform
of `exp (i Z)` by frames `u` in `G^c`, the actions agree, for a trace. -/
theorem wilsonActionC_eq_of_expField_eq (e : ι → X) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {W Z : LatticeLink X ι → A} (u : X → Aˣ)
    (h : expField W = gaugeTransform LatticeLink.site (LatticeLink.target e) u (expField Z)) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) W =
        wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z := by
  have hc (g : Aˣ) (a : A) : τ (g * (a * ↑g⁻¹)) = τ a := by
    rw [hτ, mul_assoc, Units.inv_mul, mul_one]
  simp only [wilsonActionC_one, h, plaquetteHolonomy_gaugeTransform, mul_inv_rev, inv_inv,
    Units.val_mul, mul_assoc, hc]

end Action

/-! ### The gauge charts of the fields -/

section Field

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The gauge chart of a fine field**: the exponential coordinates
`-i log (exp (i ω(x)) exp (i Z(l)) exp (-i ω(x′)))` of the gauge transform of `exp (i Z)` by the
block-constant frames `exp (i ω (block x))` (`ω` a coarse field of generators), on the link `l`
from `x` to `x′`. -/
noncomputable def gaugeChart (ω : (ι → ZMod N) → A)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) : LatticeLink (ι → ZMod (L * N)) ι → A :=
  fun l ↦ linkChart (ω (torusBlockIndex L N l.site)) (Z l)
    (ω (torusBlockIndex L N (l.target (Pi.single · 1))))

/-- **The coarse gauge chart**: the exponential coordinates of the gauge transform of
`exp (i b)` by the frames `exp (i ω)`. -/
noncomputable def coarseGaugeChart (ω : (ι → ZMod N) → A) (b : LatticeLink (ι → ZMod N) ι → A) :
    LatticeLink (ι → ZMod N) ι → A :=
  fun c ↦ linkChart (ω c.site) (b c) (ω (c.target (Pi.single · 1)))

variable (L N) in
/-- The block-constant frames `exp (i ω (block x))` of a coarse field of generators `ω`. -/
noncomputable def blockFrames (ω : (ι → ZMod N) → A) : (ι → ZMod (L * N)) → Aˣ :=
  fun x ↦ expUnit (I • ω (torusBlockIndex L N x))

/-- The frames `exp (i ω (z))` of a coarse field of generators. -/
noncomputable def coarseFrames (ω : (ι → ZMod N) → A) : (ι → ZMod N) → Aˣ :=
  fun z ↦ expUnit (I • ω z)

variable (A L N) in
/-- The data of a link of the gauge chart: the generators at its two ends and the field on it. -/
noncomputable def linkTriple (l : LatticeLink (ι → ZMod (L * N)) ι) :
    (((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A)) →L[ℂ] A × A × A :=
  ((ContinuousLinearMap.proj (torusBlockIndex L N l.site)).comp
      (ContinuousLinearMap.fst ℂ _ _)).prod
    (((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℂ _ _)).prod
      ((ContinuousLinearMap.proj (torusBlockIndex L N (l.target (Pi.single · 1)))).comp
        (ContinuousLinearMap.fst ℂ _ _)))

variable (A) in
/-- The data of a coarse link of the coarse gauge chart. -/
noncomputable def coarseLinkTriple (c : LatticeLink (ι → ZMod N) ι) :
    (((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A)) →L[ℂ] A × A × A :=
  ((ContinuousLinearMap.proj c.site).comp (ContinuousLinearMap.fst ℂ _ _)).prod
    (((ContinuousLinearMap.proj c).comp (ContinuousLinearMap.snd ℂ _ _)).prod
      ((ContinuousLinearMap.proj (c.target (Pi.single · 1))).comp
        (ContinuousLinearMap.fst ℂ _ _)))

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem gaugeChart_apply (ω : (ι → ZMod N) → A) (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    gaugeChart L N ω Z l = linkChart (linkTriple A L N l (ω, Z)).1 (linkTriple A L N l (ω, Z)).2.1
      (linkTriple A L N l (ω, Z)).2.2 :=
  rfl

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coarseGaugeChart_apply (ω : (ι → ZMod N) → A) (b : LatticeLink (ι → ZMod N) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) :
    coarseGaugeChart ω b c = linkChart (coarseLinkTriple A c (ω, b)).1
      (coarseLinkTriple A c (ω, b)).2.1 (coarseLinkTriple A c (ω, b)).2.2 :=
  rfl

/-- **The gauge chart is analytic at the flat field**, jointly in the generators and the field. -/
theorem analyticAt_gaugeChart :
    AnalyticAt ℂ (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) ↦
      gaugeChart L N p.1 p.2) 0 := by
  refine analyticAt_pi_iff.2 fun l ↦ ?_
  have h := AnalyticAt.comp (g := fun q : A × A × A ↦ linkChart q.1 q.2.1 q.2.2)
    (f := linkTriple A L N l)
    (x := (0 : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A)))
    (by rw [map_zero]; exact analyticAt_linkChart)
    ((linkTriple A L N l).analyticAt 0)
  exact h

omit [NeZero L] in
theorem analyticAt_coarseGaugeChart :
    AnalyticAt ℂ (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      coarseGaugeChart p.1 p.2) 0 := by
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  have h := AnalyticAt.comp (g := fun q : A × A × A ↦ linkChart q.1 q.2.1 q.2.2)
    (f := coarseLinkTriple A c)
    (x := (0 : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A)))
    (by rw [map_zero]; exact analyticAt_linkChart)
    ((coarseLinkTriple A c).analyticAt 0)
  exact h

omit [Fintype ι] in
/-- **The exponential of the gauge chart is the gauge transform** by the block-constant frames,
near the flat field. -/
theorem eventually_expField_gaugeChart [Finite ι] :
    ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
      expField (gaugeChart L N p.1 p.2) = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (blockFrames L N p.1) (expField p.2) := by
  have := Fintype.ofFinite ι
  have h (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
        exp (I • gaugeChart L N p.1 p.2 l) = conjExp (linkTriple A L N l p).1
          (linkTriple A L N l p).2.1 (linkTriple A L N l p).2.2 := by
    have ht : Tendsto (linkTriple A L N l) (𝓝 0) (𝓝 0) := by
      simpa using (linkTriple A L N l).continuous.tendsto 0
    exact ht.eventually eventually_exp_linkChart
  filter_upwards [Filter.eventually_all.2 h] with p hp
  funext l
  apply Units.ext
  rw [coe_expField, hp l, gaugeTransform_apply, Units.val_mul, Units.val_mul]
  simp [blockFrames, conjExp, linkTriple]

omit [Fintype ι] [NeZero L] in
/-- The exponential of the coarse gauge chart is the coarse gauge transform. -/
theorem eventually_expField_coarseGaugeChart [Finite ι] :
    ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
      expField (coarseGaugeChart p.1 p.2) = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (coarseFrames p.1) (expField p.2) := by
  have := Fintype.ofFinite ι
  have h (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
        exp (I • coarseGaugeChart p.1 p.2 c) = conjExp (coarseLinkTriple A c p).1
          (coarseLinkTriple A c p).2.1 (coarseLinkTriple A c p).2.2 := by
    have ht : Tendsto (coarseLinkTriple A c) (𝓝 0) (𝓝 0) := by
      simpa using (coarseLinkTriple A c).continuous.tendsto 0
    exact ht.eventually eventually_exp_linkChart
  filter_upwards [Filter.eventually_all.2 h] with p hp
  funext c
  apply Units.ext
  rw [coe_expField, hp c, gaugeTransform_apply, Units.val_mul, Units.val_mul]
  simp [coarseFrames, conjExp, coarseLinkTriple]

omit [Fintype ι] in
/-- **The gauge chart of the inverse frames inverts the gauge chart** near the flat field. -/
theorem eventually_gaugeChart_neg_gaugeChart [Finite ι] :
    ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
      gaugeChart L N (-p.1) (gaugeChart L N p.1 p.2) = p.2 := by
  have := Fintype.ofFinite ι
  have h (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
        gaugeChart L N (-p.1) (gaugeChart L N p.1 p.2) l = p.2 l := by
    have ht : Tendsto (linkTriple A L N l) (𝓝 0) (𝓝 0) := by
      simpa using (linkTriple A L N l).continuous.tendsto 0
    filter_upwards [ht.eventually eventually_linkChart_neg_linkChart] with p hp
    exact hp
  filter_upwards [Filter.eventually_all.2 h] with p hp
  exact funext hp

omit [Fintype ι] [NeZero L] in
theorem eventually_coarseGaugeChart_neg_coarseGaugeChart [Finite ι] :
    ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
      coarseGaugeChart (-p.1) (coarseGaugeChart p.1 p.2) = p.2 := by
  have := Fintype.ofFinite ι
  have h (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
        coarseGaugeChart (-p.1) (coarseGaugeChart p.1 p.2) c = p.2 c := by
    have ht : Tendsto (coarseLinkTriple A c) (𝓝 0) (𝓝 0) := by
      simpa using (coarseLinkTriple A c).continuous.tendsto 0
    filter_upwards [ht.eventually eventually_linkChart_neg_linkChart] with p hp
    exact hp
  filter_upwards [Filter.eventually_all.2 h] with p hp
  exact funext hp

omit [Fintype ι] in
/-- **The gauge chart preserves the axial gauge**: the frames are constant on the blocks, so the
links of the axial trees keep the value `1`. -/
theorem gaugeChart_mem_axialFields {o : List ι} (ho : o.Nodup)
    (ω : (ι → ZMod N) → A) {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : Z ∈ axialFields A L N o) : gaugeChart L N ω Z ∈ axialFields A L N o := by
  intro l hl
  obtain ⟨x, hx⟩ := hl
  obtain ⟨s, hs, -⟩ := Option.map_eq_some_iff.1 hx
  have hpar := (torusBlockIndex_torusBlockOffset_torusAxialParent (o := o) hs).1
  have hends : torusBlockIndex L N l.site =
      torusBlockIndex L N (l.target (Pi.single · 1)) := by
    rcases (torusAxialLink_spec ho x l hx).1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, hpar]
    · rw [h₁, h₂, hpar]
  rw [gaugeChart, hZ l ⟨x, hx⟩, hends, linkChart_self_zero]

end Field

/-! ### Covariance of the constraint -/

section Constraint

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
theorem coe_blockFrames_torusBlockCenter (ω : (ι → ZMod N) → A) (z : ι → ZMod N) :
    (blockFrames L N ω (torusBlockCenter L N z) : A) = exp (I • ω z) := by
  rw [blockFrames, torusBlockIndex_torusBlockCenter, coe_expUnit]

omit [Fintype ι] [LinearOrder ι] in
theorem coe_blockFrames_inv_torusBlockCenter (ω : (ι → ZMod N) → A) (z : ι → ZMod N) :
    ((blockFrames L N ω (torusBlockCenter L N z))⁻¹ : Aˣ) = exp (-(I • ω z)) := by
  rw [blockFrames, torusBlockIndex_torusBlockCenter, coe_expUnit_inv]

omit [Fintype ι] in
theorem pathEnd_replicate_torusBlockCenter (z : ι → ZMod N) (μ : ι) :
    pathEnd (Pi.single · 1) (torusBlockCenter L N z) (List.replicate L (μ, true)) =
      torusBlockCenter L N (z + Pi.single μ 1) := by
  rw [pathEnd_replicate, torusBlockCenter_add_single]

/-- **Covariance of the constraint under the gauge chart**: near the flat field,
`-i log M(exp (i Z^ω)) = (-i log M(exp (i Z)))^ω`, the block average of the block-constant gauge
transform being the coarse gauge transform. -/
theorem eventually_coarseLogC_gaugeChart :
    ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
      coarseLogC L N (gaugeChart L N p.1 p.2) = coarseGaugeChart p.1 (coarseLogC L N p.2) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hsnd : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) ↦
      p.2) (𝓝 0) (𝓝 0) := by simpa using continuous_snd.tendsto (0 : ((ι → ZMod N) → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A))
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
        coarseLogC L N (gaugeChart L N p.1 p.2) c =
          coarseGaugeChart p.1 (coarseLogC L N p.2) c := by
    set z := c.site
    set μ := c.dir
    set y := torusBlockCenter L N z
    have hω : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) ↦
        I • p.1 z) (𝓝 0) (𝓝 0) := by
      have := (((continuous_apply z).comp continuous_fst).const_smul I).tendsto
        (0 : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A))
      simpa [Function.comp_def, Pi.smul_def] using this
    have hloop (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :
        ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
          localLog ℂ A (exp (I • p.1 z) *
            ((pathHolonomy (Pi.single · 1) (expField p.2) y (blockLoopWord L μ t.2.1 t.2.2) :
              Aˣ) : A) * exp (-(I • p.1 z))) =
          exp (I • p.1 z) * localLog ℂ A ((pathHolonomy (Pi.single · 1) (expField p.2) y
            (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) * exp (-(I • p.1 z)) := by
      have ht := hω.prodMk_nhds ((tendsto_pathHolonomy_expField_zero (Pi.single · 1) y
        (blockLoopWord L μ t.2.1 t.2.2)).comp hsnd)
      exact ht.eventually (eventually_localLog_exp_mul_mul_exp_neg ℂ A)
    have hM := (hsnd.eventually (eventually_exp_coarseLogC (A := A) (ι := ι) (L := L) (N := N)))
    filter_upwards [eventually_expField_gaugeChart, (loopIndex (ι := ι) L).eventually_all.2
      fun t _ ↦ hloop t, hM] with p hE hl hMp
    set a := I • p.1 z with ha
    set a' := I • p.1 (z + Pi.single μ 1) with ha'
    have hu₀ : (blockFrames L N p.1 y : A) = exp a := coe_blockFrames_torusBlockCenter _ _
    have hu₀' : ((blockFrames L N p.1 y)⁻¹ : Aˣ) = exp (-a) :=
      coe_blockFrames_inv_torusBlockCenter _ _
    have hhol (w : List (ι × Bool)) :
        ((pathHolonomy (Pi.single · 1) (expField (gaugeChart L N p.1 p.2)) y w : Aˣ) : A) =
          (blockFrames L N p.1 y : A) *
            ((pathHolonomy (Pi.single · 1) (expField p.2) y w : Aˣ) : A) *
            ((blockFrames L N p.1 (pathEnd (Pi.single · 1) y w))⁻¹ : Aˣ) := by
      rw [hE, pathHolonomy_gaugeTransform, Units.val_mul, Units.val_mul]
    have hY : averageLogC (Pi.single · 1) L (gaugeChart L N p.1 p.2) y μ =
        exp a * averageLogC (Pi.single · 1) L p.2 y μ * exp (-a) := by
      simp only [averageLogC, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨-, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
      rw [hhol, pathEnd_blockLoopWord hΓ hΓ', hu₀, hu₀', hl t ht]
    have hR : ((pathHolonomy (Pi.single · 1) (expField (gaugeChart L N p.1 p.2)) y
        (List.replicate L (μ, true)) : Aˣ) : A) =
        exp a * ((pathHolonomy (Pi.single · 1) (expField p.2) y
          (List.replicate L (μ, true)) : Aˣ) : A) * exp (-a') := by
      rw [hhol, pathEnd_replicate_torusBlockCenter, hu₀, coe_blockFrames_inv_torusBlockCenter]
    have hB : blockAverageC (Pi.single · 1) L (gaugeChart L N p.1 p.2) y μ =
        exp a * blockAverageC (Pi.single · 1) L p.2 y μ * exp (-a') := by
      have hconj := exp_units_conj (expUnit a) (averageLogC (Pi.single · 1) L p.2 y μ)
      rw [coe_expUnit, coe_expUnit_inv] at hconj
      rw [blockAverageC, blockAverageC, hY, hconj, hR]
      calc exp a * exp (averageLogC (Pi.single · 1) L p.2 y μ) * exp (-a) *
            (exp a * ((pathHolonomy (Pi.single · 1) (expField p.2) y
              (List.replicate L (μ, true)) : Aˣ) : A) * exp (-a'))
          = exp a * exp (averageLogC (Pi.single · 1) L p.2 y μ) * (exp (-a) * exp a) *
            ((pathHolonomy (Pi.single · 1) (expField p.2) y
              (List.replicate L (μ, true)) : Aˣ) : A) * exp (-a') := by noncomm_ring
        _ = _ := by rw [exp_neg_mul_exp_cstar, mul_one]; noncomm_ring
    simp only [coarseLogC]
    rw [hB, coarseGaugeChart, linkChart, conjExp, ← ha, show c.target (Pi.single · 1) =
      z + Pi.single μ 1 from rfl, ← ha', hMp c]
  filter_upwards [Filter.eventually_all.2 hc] with p hp
  exact funext hp

end Constraint

/-! ### The gauge chart on the axial fields -/

section Axial

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

open Classical in
variable (A L N o) in
/-- The projection of the fields onto the axial fields, setting the axial tree links to `0`. -/
noncomputable def axialProj :
    (LatticeLink (ι → ZMod (L * N)) ι → A) →L[ℂ] axialFields A L N o where
  toFun W := ⟨fun l ↦ if l ∈ axialLinks L N o then 0 else W l, fun l hl ↦ by simp [hl]⟩
  map_add' W W' := by
    apply Subtype.ext
    funext l
    by_cases h : l ∈ axialLinks L N o <;> simp [h]
  map_smul' c W := by
    apply Subtype.ext
    funext l
    by_cases h : l ∈ axialLinks L N o <;> simp [h]
  cont := continuous_induced_rng.2 (continuous_pi fun l ↦ by
    change Continuous fun W : LatticeLink (ι → ZMod (L * N)) ι → A ↦
      if l ∈ axialLinks L N o then 0 else W l
    by_cases h : l ∈ axialLinks L N o
    · simp only [h, ↓reduceIte]
      exact continuous_const
    · simp only [h, ↓reduceIte]
      exact continuous_apply l)

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coe_axialProj_of_mem {W : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hW : W ∈ axialFields A L N o) :
    ((axialProj A L N o W : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) = W := by
  classical
  funext l
  change (if l ∈ axialLinks L N o then 0 else W l) = W l
  split_ifs with h
  · exact (hW l h).symm
  · rfl

variable (o) in
/-- **The gauge chart on the axial fields.** -/
noncomputable def axialGaugeChart (ω : (ι → ZMod N) → A) (Z : axialFields A L N o) :
    axialFields A L N o :=
  axialProj A L N o (gaugeChart L N ω Z)

omit [Fintype ι] in
theorem coe_axialGaugeChart (ho : o.Nodup) (ω : (ι → ZMod N) → A) (Z : axialFields A L N o) :
    ((axialGaugeChart o ω Z : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
      gaugeChart L N ω Z :=
  coe_axialProj_of_mem (gaugeChart_mem_axialFields ho ω Z.2)

/-- The gauge chart on the axial fields is analytic near the flat field, jointly. -/
theorem eventually_analyticAt_axialGaugeChart :
    ∀ᶠ q : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
      ∀ hq : q.2 ∈ axialFields A L N o,
        AnalyticAt ℂ (axialGaugeChart o q.1) ⟨q.2, hq⟩ := by
  filter_upwards [(analyticAt_gaugeChart (A := A) (L := L) (N := N)).eventually_analyticAt] with
    q hq hq₂
  have hin : AnalyticAt ℂ (fun Z : axialFields A L N o ↦
      ((q.1, (Z : LatticeLink (ι → ZMod (L * N)) ι → A)) :
        ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A))) ⟨q.2, hq₂⟩ :=
    analyticAt_const.prod ((axialFields A L N o).subtypeL.analyticAt _)
  have h := AnalyticAt.comp (g := fun p : ((ι → ZMod N) → A) ×
    (LatticeLink (ι → ZMod (L * N)) ι → A) ↦ gaugeChart L N p.1 p.2) (by exact hq) hin
  exact (axialProj A L N o).analyticAt _ |>.comp h

end Axial

/-! ### Gauge covariance of the background field -/

section Covariance

/-- A neighbourhood property of a pair gives, at every nearby pair, a neighbourhood property of
the second coordinate. -/
theorem eventually_nhds_slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : X × Y → Prop} {q₀ : X × Y} (h : ∀ᶠ q in 𝓝 q₀, P q) :
    ∀ᶠ q in 𝓝 q₀, ∀ᶠ y in 𝓝 q.2, P (q.1, y) :=
  h.eventually_nhds.mono fun q hq ↦
    (show ∀ᶠ q' in 𝓝 (q.1, q.2), P q' from hq).curry_nhds.self_of_nhds

/-- The derivative of a composite that agrees near `x` with another map. -/
theorem fderiv_comp_eq_of_eventuallyEq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {φ : F → G} {χ : E → F} {θ : E → G} {x : E} (hφ : DifferentiableAt ℂ φ (χ x))
    (hχ : DifferentiableAt ℂ χ x) (h : ∀ᶠ y in 𝓝 x, φ (χ y) = θ y) :
    fderiv ℂ φ (χ x) ∘L fderiv ℂ χ x = fderiv ℂ θ x :=
  ((HasFDerivAt.comp (g := φ) (f := χ) x hφ.hasFDerivAt hχ.hasFDerivAt).congr_of_eventuallyEq
    (h.mono fun _ hy ↦ hy.symm)).fderiv.symm

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {τ : A →L[ℂ] ℂ} [FiniteDimensional ℂ A]

omit [Fintype ι] [NeZero L] [NeZero N] [FiniteDimensional ℂ A] in
theorem gaugeChart_zero_zero :
    gaugeChart L N (0 : (ι → ZMod N) → A) (0 : LatticeLink (ι → ZMod (L * N)) ι → A) = 0 := by
  funext l
  exact linkChart_self_zero 0

omit [Fintype ι] [NeZero N] [FiniteDimensional ℂ A] in
theorem coarseGaugeChart_zero_zero :
    coarseGaugeChart (0 : (ι → ZMod N) → A) (0 : LatticeLink (ι → ZMod N) ι → A) = 0 := by
  funext c
  exact linkChart_self_zero 0

omit [FiniteDimensional ℂ A] in
/-- The holomorphic Wilson action is invariant under the gauge chart near the flat field. -/
theorem eventually_wilsonActionC_gaugeChart (hτ : ∀ a b, τ (a * b) = τ (b * a)) :
    ∀ᶠ q : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
      wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 (gaugeChart L N q.1 q.2) =
        wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 q.2 := by
  filter_upwards [eventually_expField_gaugeChart] with q hq
  exact wilsonActionC_eq_of_expField_eq _ τ hτ _ hq

/-- **Gauge covariance of the background field** (T. Bałaban, CMP 102 (1985), (181):
`U(V^v) = U(V)^ṽ`). For a chart `ψ` of the constrained critical points and generators `ω` of
coarse frames `v = exp (i ω)` near `1`, with block-constant fine frames `ṽ = exp (i ω (block x))`:
for coarse data `b` near `0`, the background field of the gauge transformed data
`b^ω = coarseGaugeChart ω b` (`exp (i b^ω) = (exp (i b))^v`,
`eventually_expField_coarseGaugeChart`) is the gauge transform `Z(b)^ω = axialGaugeChart o ω Z(b)`
(`exp (i Z^ω) = (exp (i Z))^ṽ`, `eventually_expField_gaugeChart`) of the background field of
`b`, and its multiplier is `multiplier A L N o τ (Z(b)^ω)`. -/
theorem IsBackgroundFieldChart.eventually_axialGaugeChart
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (hτ : ∀ a b, τ (a * b) = τ (b * a)) :
    ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
      ψ (coarseGaugeChart p.1 p.2) = (axialGaugeChart o p.1 (ψ p.2).1,
        multiplier A L N o τ (axialGaugeChart o p.1 (ψ p.2).1)) := by
  -- limits along the coarse data and the generators
  have hp1 : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦ p.1)
      (𝓝 0) (𝓝 0) := by
    have h := continuous_fst.tendsto
      (0 : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A))
    simpa using h
  have hp2 : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦ p.2)
      (𝓝 0) (𝓝 0) := by
    have h := continuous_snd.tendsto
      (0 : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A))
    simpa using h
  have hZb := hψ.tendsto_fst.comp hp2
  have hZbf : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((axialFields A L N o).subtypeL.continuous.tendsto 0).comp hZb
  have hT : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      (p.1, ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → A))) (𝓝 0) (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    exact hp1.prodMk_nhds hZbf
  have hchart : Tendsto (fun q : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) ↦
      gaugeChart L N q.1 q.2) (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_gaugeChart (ι := ι) (A := A) (L := L) (N := N)).continuousAt.tendsto
    simpa [gaugeChart_zero_zero] using h
  have hZpf : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      ((axialGaugeChart o p.1 (ψ p.2).1 : axialFields A L N o) :
        LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) :=
    (hchart.comp hT).congr fun p ↦ (coe_axialGaugeChart ho _ _).symm
  have hZp : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      axialGaugeChart o p.1 (ψ p.2).1) (𝓝 0) (𝓝 0) := by
    refine tendsto_subtype_rng.2 ?_
    rw [ZeroMemClass.coe_zero]
    exact hZpf
  have hT' : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      (-p.1, ((axialGaugeChart o p.1 (ψ p.2).1 : axialFields A L N o) :
        LatticeLink (ι → ZMod (L * N)) ι → A))) (𝓝 0) (𝓝 0) := by
    have h := hp1.neg.prodMk_nhds hZpf
    rwa [neg_zero, Prod.mk_zero_zero] at h
  have hcoarse : Tendsto (fun q : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      coarseGaugeChart q.1 q.2) (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_coarseGaugeChart (ι := ι) (A := A) (N := N)).continuousAt.tendsto
    simpa [coarseGaugeChart_zero_zero] using h
  have hb'' : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      (-p.1, coarseGaugeChart p.1 p.2)) (𝓝 0) (𝓝 0) := by
    have h := hp1.neg.prodMk_nhds hcoarse
    rwa [neg_zero, Prod.mk_zero_zero] at h
  have hS : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      (coarseGaugeChart p.1 p.2, (axialGaugeChart o p.1 (ψ p.2).1,
        multiplier A L N o τ (axialGaugeChart o p.1 (ψ p.2).1)))) (𝓝 0) (𝓝 (0, (0, 0))) :=
    hcoarse.prodMk_nhds (hZp.prodMk_nhds ((tendsto_multiplier τ).comp hZp))
  -- joint statements, sliced
  have Jc : ∀ᶠ q : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
      AnalyticAt ℂ (fun c ↦ coarseGaugeChart q.1 c) q.2 := by
    filter_upwards [(analyticAt_coarseGaugeChart (ι := ι) (A := A)
      (N := N)).eventually_analyticAt] with
      q hq
    have hin : AnalyticAt ℂ (fun c : LatticeLink (ι → ZMod N) ι → A ↦ (q.1, c)) q.2 :=
      analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := fun q' : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      coarseGaugeChart q'.1 q'.2) (by exact hq) hin
  have Jg : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      AnalyticAt ℂ (coarseLogC L N) Z :=
    (analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := N)).eventually_analyticAt
  filter_upwards [hp2.eventually hψ.2.2.1, hS.eventually hψ.2.2.2,
    hZp.eventually (eventually_isUnit_constraintFace (A := A) (L := L) (N := N) (o := o)),
    hT.eventually (eventually_nhds_slice
      (eventually_wilsonActionC_gaugeChart (ι := ι) (L := L) (N := N) hτ)),
    hT.eventually (eventually_nhds_slice
      (eventually_coarseLogC_gaugeChart (ι := ι) (A := A) (L := L) (N := N))),
    hT'.eventually (eventually_nhds_slice
      (eventually_gaugeChart_neg_gaugeChart (ι := ι) (A := A) (L := L) (N := N))),
    hT.eventually (eventually_gaugeChart_neg_gaugeChart (ι := ι) (A := A) (L := L) (N := N)),
    eventually_nhds_slice
      (eventually_coarseGaugeChart_neg_coarseGaugeChart (ι := ι) (A := A) (N := N)),
    hT.eventually (eventually_analyticAt_axialGaugeChart (o := o)),
    hT'.eventually (eventually_analyticAt_axialGaugeChart (o := o)), Jc, hb''.eventually Jc,
    hZbf.eventually Jg, hZpf.eventually Jg] with
    p e1 e2 e3 s1 s2 s3 s4 s5 a1 a2 a3 a4 g1 g2
  set Zb := (ψ p.2).1 with hZbdef
  set Z' := axialGaugeChart o p.1 Zb with hZ'def
  set Φ := axialGaugeChart (A := A) (L := L) (N := N) o p.1 with hΦ
  set Ψ := axialGaugeChart (A := A) (L := L) (N := N) o (-p.1) with hΨ
  set Φc := fun c : LatticeLink (ι → ZMod N) ι → A ↦ coarseGaugeChart p.1 c with hΦc
  set Ψc := fun c : LatticeLink (ι → ZMod N) ι → A ↦ coarseGaugeChart (-p.1) c with hΨc
  set f := axialWilson A L N o τ with hf
  set g := axialConstraint A L N o (coarseLogC L N) with hg
  have hΦa : AnalyticAt ℂ Φ Zb := a1 Zb.2
  have hΨa : AnalyticAt ℂ Ψ Z' := a2 Z'.2
  have hfa (W : axialFields A L N o) : DifferentiableAt ℂ f W :=
    (analyticAt_axialWilson (L := L) (N := N) o τ W).differentiableAt
  have hga (W : axialFields A L N o)
      (hW : AnalyticAt ℂ (coarseLogC L N) (W : LatticeLink (ι → ZMod (L * N)) ι → A)) :
      DifferentiableAt ℂ g W :=
    (AnalyticAt.comp (g := coarseLogC L N)
      (f := fun W : axialFields A L N o ↦ (W : LatticeLink (ι → ZMod (L * N)) ι → A)) hW
      ((axialFields A L N o).subtypeL.analyticAt W)).differentiableAt
  have hsub (W : axialFields A L N o) :
      ((Φ W : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
        gaugeChart L N p.1 W := coe_axialGaugeChart ho _ _
  have hsub' (W : axialFields A L N o) :
      ((Ψ W : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
        gaugeChart L N (-p.1) W := coe_axialGaugeChart ho _ _
  have hval (W : axialFields A L N o) : Tendsto (fun W' : axialFields A L N o ↦
      (W' : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 W) (𝓝 W) :=
    continuous_subtype_val.tendsto W
  have S1a : ∀ᶠ W in 𝓝 Zb, f (Φ W) = f W := by
    filter_upwards [(hval Zb).eventually s1] with W hW
    simp only [hf, axialWilson, hsub]
    exact hW
  have S2a : ∀ᶠ W in 𝓝 Zb, g (Φ W) = Φc (g W) := by
    filter_upwards [(hval Zb).eventually s2] with W hW
    simp only [hg, hΦc, axialConstraint, hsub]
    exact hW
  have S3a : ∀ᶠ W in 𝓝 Z', Φ (Ψ W) = W := by
    filter_upwards [(hval Z').eventually s3] with W hW
    apply Subtype.ext
    rw [hsub, hsub']
    rw [neg_neg] at hW
    exact hW
  have S4a : Ψ Z' = Zb := by
    apply Subtype.ext
    rw [hsub', hZ'def, coe_axialGaugeChart ho]
    exact s4
  have hgZb : g Zb = p.2 := e1.1
  have K1 : fderiv ℂ Φ Zb ∘L fderiv ℂ Ψ Z' = ContinuousLinearMap.id ℂ _ := by
    have h := fderiv_comp_eq_of_eventuallyEq (φ := Φ) (χ := Ψ) (θ := id) (x := Z')
      (by rw [S4a]; exact hΦa.differentiableAt) hΨa.differentiableAt S3a
    rwa [S4a, fderiv_id] at h
  have K2 : fderiv ℂ g Z' ∘L fderiv ℂ Φ Zb = fderiv ℂ Φc p.2 ∘L fderiv ℂ g Zb := by
    have h₁ := fderiv_comp_eq_of_eventuallyEq (φ := g) (χ := Φ) (θ := fun W ↦ Φc (g W))
      (x := Zb) (hga _ g2) hΦa.differentiableAt S2a
    have h₂ : fderiv ℂ (fun W ↦ Φc (g W)) Zb = fderiv ℂ Φc (g Zb) ∘L fderiv ℂ g Zb :=
      fderiv_fun_comp Zb (by rw [hgZb]; exact a3.differentiableAt) (hga _ g1)
    rw [h₁, h₂, hgZb]
  have K3 : fderiv ℂ Ψc (Φc p.2) ∘L fderiv ℂ Φc p.2 = ContinuousLinearMap.id ℂ _ := by
    have h := fderiv_comp_eq_of_eventuallyEq (φ := Ψc) (χ := Φc) (θ := id) (x := p.2)
      a4.differentiableAt a3.differentiableAt s5
    rwa [fderiv_id] at h
  have K4 : fderiv ℂ f Z' ∘L fderiv ℂ Φ Zb = fderiv ℂ f Zb :=
    fderiv_comp_eq_of_eventuallyEq (φ := f) (χ := Φ) (θ := f) (x := Zb) (hfa _)
      hΦa.differentiableAt S1a
  have hker : ∀ k, fderiv ℂ g Z' k = 0 → fderiv ℂ f Z' k = 0 := by
    intro k hk
    set k₀ := fderiv ℂ Ψ Z' k
    have h1 : fderiv ℂ Φ Zb k₀ = k := by
      have := congrArg (fun T ↦ T k) K1
      simpa using this
    have h2 : fderiv ℂ Φc p.2 (fderiv ℂ g Zb k₀) = 0 := by
      have := congrArg (fun T ↦ T k₀) K2
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at this
      rw [← this, h1, hk]
    have h3 : fderiv ℂ g Zb k₀ = 0 := by
      have := congrArg (fun T ↦ T (fderiv ℂ g Zb k₀)) K3
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_id', id_eq] at this
      rw [← this, h2, map_zero]
    have h4 := congrArg (fun T ↦ T k₀) K4
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h4
    rw [← h1, h4, e1.2, ContinuousLinearMap.comp_apply, h3, map_zero]
  have hcrit := eq_multiplier_comp_of_isUnit τ e3 hker
  have hcon : g Z' = coarseGaugeChart p.1 p.2 := by
    change g (Φ Zb) = coarseGaugeChart p.1 p.2
    rw [S2a.self_of_nhds, hgZb]
  exact e2.1 ⟨hcon, hcrit⟩

/-- **(181) in the group variables**: near the flat field and `v = 1`, the coarse data
`exp (i b^ω)` are the gauge transform `(exp (i b))^v` of `exp (i b)` by `v = exp (i ω)`, and the
background field `exp (i Z(b^ω))` is the gauge transform `(exp (i Z(b)))^ṽ` by the
block-constant frames `ṽ = exp (i ω (block x))`: `U(V^v) = U(V)^ṽ`. -/
theorem IsBackgroundFieldChart.eventually_expField_gaugeTransform
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (hτ : ∀ a b, τ (a * b) = τ (b * a)) :
    ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) in 𝓝 0,
      expField (coarseGaugeChart p.1 p.2) = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (coarseFrames p.1) (expField p.2) ∧
      expField (((ψ (coarseGaugeChart p.1 p.2)).1 : axialFields A L N o) :
        LatticeLink (ι → ZMod (L * N)) ι → A) = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (blockFrames L N p.1)
          (expField (((ψ p.2).1 : axialFields A L N o) :
            LatticeLink (ι → ZMod (L * N)) ι → A)) := by
  have hp1 : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦ p.1)
      (𝓝 0) (𝓝 0) := by
    have h := continuous_fst.tendsto
      (0 : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A))
    simpa using h
  have hp2 : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦ p.2)
      (𝓝 0) (𝓝 0) := by
    have h := continuous_snd.tendsto
      (0 : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A))
    simpa using h
  have hZbf : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((axialFields A L N o).subtypeL.continuous.tendsto 0).comp (hψ.tendsto_fst.comp hp2)
  have hT : Tendsto (fun p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod N) ι → A) ↦
      (p.1, ((ψ p.2).1 : LatticeLink (ι → ZMod (L * N)) ι → A))) (𝓝 0) (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    exact hp1.prodMk_nhds hZbf
  filter_upwards [hψ.eventually_axialGaugeChart ho hτ, eventually_expField_coarseGaugeChart,
    hT.eventually (eventually_expField_gaugeChart (ι := ι) (A := A) (L := L) (N := N))] with
    p h₁ h₂ h₃
  refine ⟨h₂, ?_⟩
  rw [h₁, coe_axialGaugeChart ho]
  exact h₃

end Covariance

end LatticeGauge
