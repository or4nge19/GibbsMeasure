/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalBackground
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryKernel

/-!
# Functionals at the minimal configurations of one step are read through the background chart

T. Bałaban, CMP 109 (1987), (1.1), (1.20), one averaging step, gauge group `SU(n)`: a functional
`F` of the fine special unitary fields, invariant under the transformations equal to `1` at the
block centres on the gauge orbits of the selected backgrounds near the flat field (the only gauge
invariance read), with an analytic extension `E` in the logarithmic coordinates
(`F (exp (i Z)) = Re E(Z)` on the Hermitian traceless fields near `0`), takes at every minimal
configuration of a coarse field `exp (i X)` near the flat field the value
`Re E(Z(X)) = Re (specialUnitaryChartComp ψ E) X`, `ψ = specialUnitaryBackgroundField` the
`SU(n)` background-field chart (`eventually_apply_eq_re_of_isMinimalConfiguration`), and minimal
configurations exist there. For any notion of minimal configuration whose members near `0` are
the gauge orbit of the selected background this is `eventually_apply_eq_re_of_iff`; on a level of
the tower its hypothesis is `eventually_isMinimalConfiguration_levelAverage_one_iff`. The selected
background is the special unitary field of the chart
(`eventually_selectedBackground_eq_specialUnitaryField`).

**The second derivatives.** For a real function of two real variables equal near `0` to
`Re G(s u + t v)`, `G` complex analytic at `0`, the mixed derivative at `0` is `Re G″(0)(u, v)`
(`deriv_deriv_eq_re_fderiv_fderiv`). Hence (`deriv_deriv_eq_re_fderiv_fderiv_of_iff`) any choice
of a value of `F` at a minimal configuration of `exp (i (s X₁ + t X₂))` has mixed derivative
`Re (specialUnitaryChartComp ψ E)″(0)(X₁, X₂)`; for `X₁ = δ_c a`, `X₂ = δ_{c′} a` this is
`Re Π(c, a; c′, a)`, the polarisation tensor whose coefficient is a polarisation kernel
(`IsSpecialUnitaryBackgroundFieldChart.exists_isPolarizationKernel`).

**Not here.** Several averaging steps (the minimisers `U_k(V)`, CMP 102b Theorem 1, HT-C) and the
limit of the torus.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### Mixed second derivatives of the real part of an analytic function -/

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **The mixed derivative of `Re G(s u + t v)`**: for `G` complex analytic at `0` and a real
function `f` of two real variables equal near `0` to `(s, t) ↦ Re G(s u + t v)`,
`∂_s ∂_t f (0, 0) = Re G″(0)(u, v)`. -/
theorem deriv_deriv_eq_re_fderiv_fderiv {G : E → ℂ} (hG : AnalyticAt ℂ G 0) (u v : E)
    {f : ℝ → ℝ → ℝ} (hf : ∀ᶠ q : ℝ × ℝ in 𝓝 0, f q.1 q.2 = (G (q.1 • u + q.2 • v)).re) :
    deriv (fun s ↦ deriv (fun t ↦ f s t) 0) 0 = (fderiv ℂ (fderiv ℂ G) 0 u v).re := by
  have hcurve (s : ℝ) : HasDerivAt (fun t : ℝ ↦ s • u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (s • u)
  have hsu : Tendsto (fun s : ℝ ↦ s • u) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ ↦ s • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) :=
      (continuous_id.smul continuous_const : Continuous fun s : ℝ ↦ s • u).tendsto 0
    rwa [zero_smul] at this
  rw [← Prod.mk_zero_zero, nhds_prod_eq] at hf
  have hinner : ∀ᶠ s in 𝓝 (0 : ℝ),
      deriv (fun t ↦ f s t) 0 = (fderiv ℂ G (s • u) v).re := by
    filter_upwards [hf.curry, hsu.eventually hG.eventually_analyticAt] with s hs han
    have h1 : HasFDerivAt G ((fderiv ℂ G (s • u)).restrictScalars ℝ)
        ((fun t : ℝ ↦ s • u + t • v) 0) := by
      simp only [zero_smul, add_zero]
      exact han.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h1.comp_hasDerivAt (0 : ℝ) (hcurve s))
    have hd : HasDerivAt (fun t : ℝ ↦ (G (s • u + t • v)).re) (fderiv ℂ G (s • u) v).re 0 := by
      simpa [Function.comp_def] using h2
    exact (hd.congr_of_eventuallyEq (hs.mono fun t ht ↦ ht)).deriv
  have hcu : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have h1 : HasFDerivAt (fderiv ℂ G) ((fderiv ℂ (fderiv ℂ G) 0).restrictScalars ℝ)
      ((fun s : ℝ ↦ s • u) 0) := by
    simp only [zero_smul]
    exact hG.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((ContinuousLinearMap.apply ℂ ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h1.comp_hasDerivAt (0 : ℝ) hcu))
  have ho : HasDerivAt (fun s : ℝ ↦ (fderiv ℂ G (s • u) v).re)
      (fderiv ℂ (fderiv ℂ G) 0 u v).re 0 := by
    simpa [Function.comp_def] using h2
  exact (ho.congr_of_eventuallyEq hinner).deriv

end Derivative

namespace LatticeGauge.LargeField

open Matrix.specialUnitaryGroup

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-! ### The selected background is the special unitary field of the chart -/

/-- **The selected background is the special unitary field of the background-field chart** near
the flat field: `exp (i Z(X))`, `Z(X)` Hermitian and traceless, for a coarse constraint `G` with
the hypotheses of `isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField` commuting
with the adjoint near `0` (at (0.4) `coarseLogC`, `eventually_coarseLogC_star`; at (0.12)
`barycentricCoarseLogC r`, `eventually_barycentricCoarseLogC`,
`eventually_barycentricCoarseLogC_star`). -/
theorem eventually_selectedBackground_eq_specialUnitaryField (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c)) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      ∃ hZ : fieldStar (chartBackground n L N o G (lieIncl n _ X)) =
          chartBackground n L N o G (lieIncl n _ X),
        selectedBackground n L N o G X = specialUnitaryField _ hZ
          (coe_mem_tracelessFields o (specialUnitaryBackgroundField n L N o G
            (tracelessProj n _ (lieIncl n _ X))).1) := by
  have hψ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := n)
    (L := L) (N := N) ho ho' hG
  have hφ : Tendsto (fun X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n ↦
      tracelessProj n _ (lieIncl n _ X)) (𝓝 0) (𝓝 0) := by
    have h := ((tracelessProj n (LatticeLink (ι → ZMod N) ι)).continuous.comp
      (lieIncl n (LatticeLink (ι → ZMod N) ι)).continuous).tendsto 0
    simpa [Function.comp_def] using h
  filter_upwards [hφ.eventually (hψ.eventually_tracelessAxialStar hG.2.1 hGs)] with X hX
  have hmem := lieIncl_mem_tracelessFields X
  have hb : tracelessProj n _ (lieIncl n _ X) = ⟨_, hmem⟩ := tracelessProj_of_mem hmem
  have hbs : tracelessStar n _ (tracelessProj n _ (lieIncl n _ X)) =
      tracelessProj n _ (lieIncl n _ X) := by
    rw [hb]
    exact Subtype.ext (fieldStar_lieIncl X)
  have hZ : fieldStar (chartBackground n L N o G (lieIncl n _ X)) =
      chartBackground n L N o G (lieIncl n _ X) := by
    have h := congrArg Subtype.val (hX hbs).1
    rwa [coe_tracelessAxialStar] at h
  refine ⟨hZ, ?_⟩
  funext l
  apply Subtype.ext
  have h := congrFun (lieIncl_lieProj hZ (coe_mem_tracelessFields o _)) l
  simp only [selectedBackground, coe_expI]
  rw [← lieIncl_apply]
  exact congrArg (fun a : Matrix n n ℂ ↦ NormedSpace.exp (Complex.I • a)) h

/-! ### Values at the minimal configurations -/

/-- **A functional invariant on the gauge orbits of the selected backgrounds is read through the
chart at the minimal configurations**: for a coarse constraint `G` as in
`eventually_selectedBackground_eq_specialUnitaryField` (at (0.4) `coarseLogC`, at (0.12)
`barycentricCoarseLogC r`), if near `0` the minimal configurations `Min X` of `exp (i X)` are the
gauge orbit of the selected background of `G` and `F` is constant on that orbit, then near `0`
they exist and `F` takes at every one of them the value `Re E(Z(X))`, `Z` the chart of `G`. -/
theorem eventually_apply_eq_re_of_iff (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    {Min : (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) →
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → Prop}
    (hiff : ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
      ∀ U, Min X U ↔ ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) ∧
        U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (selectedBackground n L N o G X))
    (F : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ)
    (hF : ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) →
        F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (selectedBackground n L N o G X)) =
          F (selectedBackground n L N o G X))
    (E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ)
    (hFE : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        F (specialUnitaryField Z hZ htr) = (E Z).re) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      (∃ U, Min X U) ∧ ∀ U, Min X U →
        F U = (specialUnitaryChartComp (specialUnitaryBackgroundField n L N o G) E
          (lieIncl n _ X)).re := by
  obtain ⟨δ, hδ, h⟩ := hiff
  have hball : ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      ‖X‖ < δ :=
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun X hX ↦ by rwa [dist_zero_right] at hX⟩
  have hl : Tendsto (lieIncl n (LatticeLink (ι → ZMod N) ι)) (𝓝 0) (𝓝 0) := by
    simpa using (lieIncl n (LatticeLink (ι → ZMod N) ι)).continuous.tendsto 0
  have hZ0 : Tendsto (fun X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n ↦
      chartBackground n L N o G (lieIncl n _ X)) (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_chartBackground (n := n) (L := L) (N := N) ho
      ho' hG).continuousAt.tendsto.comp hl
    rwa [chartBackground_zero ho ho' hG] at h
  filter_upwards [hball, eventually_selectedBackground_eq_specialUnitaryField (L := L) ho ho' hG
      hGs, hZ0.eventually hFE, hF] with X hX hsel hE hFX
  obtain ⟨hZ, hB⟩ := hsel
  have hval : F (selectedBackground n L N o G X) =
      (specialUnitaryChartComp (specialUnitaryBackgroundField n L N o G)
        E (lieIncl n _ X)).re := by
    rw [hB]
    exact hE hZ _
  refine ⟨⟨selectedBackground n L N o G X,
    (h X hX _).2 ⟨1, fun _ ↦ rfl, (gaugeTransform_one _ _ _).symm⟩⟩, fun U hU ↦ ?_⟩
  obtain ⟨u, hu1, rfl⟩ := (h X hX U).1 hU
  rw [hFX u hu1, hval]

/-- **One averaging step**: near the flat field the minimal configurations of `exp (i X)` (Wilson
action, small-field set at spacing `L⁻¹`, averaging map `M`) exist, and a functional `F` constant
on the gauge orbits of the selected backgrounds, with analytic extension `E`, takes at every one of
them the value `Re E(Z(X))`, for `(G, M)` as in
`eventually_isMinimalConfiguration_iff_exists_gaugeTransform` (at (0.4) `coarseLogC`,
`torusSpecialUnitaryBlockAverageMap`). -/
theorem eventually_apply_eq_re_of_isMinimalConfiguration (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {M : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι))
    (hGM : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
        (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)),
          G Z = b → M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr)
    (hMG : ∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
        ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
          M (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b)
    (ha : ∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
      ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
          ‖((torusBlockAverageMap L N (toUnitaryField U) c :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - (M U c : Matrix n n ℂ)‖ ≤ C * δ)
    (hc : ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ z, u (torusBlockCenter L N z) = 1) →
        ∀ U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = M U)
    (hMc : ContinuousOn M {U | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2})
    (F : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ)
    (hF : ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) →
        F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (selectedBackground n L N o G X)) = F (selectedBackground n L N o G X))
    (E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ)
    (hFE : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        F (specialUnitaryField Z hZ htr) = (E Z).re) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      (∃ U, IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
            M
            (toUnitaryField ⁻¹' smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
              (levelSpacing L 1))
            (fun c ↦ expI (X c)) U) ∧
      ∀ U, IsMinimalConfiguration (fun V ↦ plaquetteAction (Pi.single · 1)
              (Complex.reCLM ∘L (traceCLM n).restrictScalars ℝ) Finset.univ (toUnitaryField V))
            M
            (toUnitaryField ⁻¹' smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM n) ε₀
              (levelSpacing L 1))
            (fun c ↦ expI (X c)) U →
        F U = (specialUnitaryChartComp (specialUnitaryBackgroundField n L N o G) E
          (lieIncl n _ X)).re :=
  eventually_apply_eq_re_of_iff ho ho' hG hGs
    (eventually_isMinimalConfiguration_iff_exists_gaugeTransform ho ho' hε₀ hG hGs hGt hGM hMG ha
      hc hMc) F hF E hFE

/-! ### The mixed derivatives at the minimal configurations -/

/-- **The mixed derivative of a functional at the minimal configurations is the polarisation of
the chart functional**: for `G` and minimal configurations as in `eventually_apply_eq_re_of_iff`
and any real function `V` of the coarse data equal near `0` to the value of `F` at some minimal
configuration, `∂_s ∂_t V(s X₁ + t X₂)` at `0` is `Re (specialUnitaryChartComp ψ E)″(0)(X₁, X₂)`,
`ψ` the chart of `G`. -/
theorem deriv_deriv_eq_re_fderiv_fderiv_of_iff (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    {Min : (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) →
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → Prop}
    (hiff : ∃ δ > 0, ∀ X : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n, ‖X‖ < δ →
      ∀ U, Min X U ↔ ∃ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) ∧
        U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (selectedBackground n L N o G X))
    (F : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) → ℝ)
    (hF : ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n),
      ∀ u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L N z) = 1) →
        F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (selectedBackground n L N o G X)) =
          F (selectedBackground n L N o G X))
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hEa : AnalyticAt ℂ E 0)
    (hFE : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
        F (specialUnitaryField Z hZ htr) = (E Z).re)
    {V : (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) → ℝ}
    (hV : ∀ᶠ X in 𝓝 0, (∃ U, Min X U) → ∃ U, Min X U ∧ V X = F U)
    (X₁ X₂ : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ V (s • X₁ + t • X₂)) 0) 0 =
      (fderiv ℂ (fderiv ℂ (specialUnitaryChartComp
        (specialUnitaryBackgroundField n L N o G) E)) 0
        (lieIncl n _ X₁) (lieIncl n _ X₂)).re := by
  have hψ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := n)
    (L := L) (N := N) ho ho' hG
  refine deriv_deriv_eq_re_fderiv_fderiv (hψ.analyticAt_specialUnitaryChartComp hEa) _ _ ?_
  have hq : Tendsto (fun q : ℝ × ℝ ↦ q.1 • X₁ + q.2 • X₂) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun q : ℝ × ℝ ↦ q.1 • X₁ + q.2 • X₂) (𝓝 0)
        (𝓝 ((0 : ℝ × ℝ).1 • X₁ + (0 : ℝ × ℝ).2 • X₂)) :=
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const) :
        Continuous fun q : ℝ × ℝ ↦ q.1 • X₁ + q.2 • X₂).tendsto 0
    rwa [Prod.fst_zero, Prod.snd_zero, zero_smul, zero_smul, add_zero] at this
  filter_upwards [hq.eventually (eventually_apply_eq_re_of_iff ho ho' hG hGs hiff F hF E hFE),
    hq.eventually hV] with q h₁ h₂
  obtain ⟨U, hU, hVU⟩ := h₂ h₁.1
  rw [hVU, h₁.2 U hU, map_add, map_smul, map_smul]

end LatticeGauge.LargeField
