/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauGaugeFixing
public import GibbsMeasure.Model.LatticeGauge.VacuumPolarization
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryCovariance

/-!
# The Ward–Takahashi identities of a gauge invariant functional

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
§4, (4.7)–(4.15).

Let `E` be a functional of the coarse fields `B : LatticeLink (ι → ZMod M) ι → A`, analytic at `0`
and gauge invariant near `0` (4.7): `E (G (ω, B)) = E B` for the gauge chart
`G (ω, B) = coarseGaugeChart ω B`, the exponential coordinates `-i log (e^{iω₋} e^{iB} e^{-iω₊})`
of the gauge transform of `exp (i B)` by `exp (i ω)` (`eventually_expField_coarseGaugeChart`).

* **The Ward–Takahashi identity** (4.9) at `B = 0`, differentiated once in `B`, (4.13)
  (`fderiv_fderiv_gaugeChartDeriv_add`):
  `E″(0) (∂ω, B) + E′(0) (G″(0) ((ω, 0), (0, B))) = 0`, `∂ω = G′(0) (ω, 0)`,
  `(∂ω)(c) = ω(c₋) - ω(c₊)` (`gaugeChartDeriv`): the second derivative of `E ∘ G`, which equals
  that of `E ∘ snd`, by the second-order chain rule (`fderiv_fderiv_comp_apply`).
* With (4.14), `E′(0) = 0`, it gives the first identity of (4.15), `E″(0) (∂ω, B) = 0`
  (`fderiv_fderiv_gaugeChartDeriv_eq_zero_of_fderiv_eq_zero`).
* **`U(n)`** (`A = M_n(ℂ)`). For `E` also invariant under constant unitary conjugations,
  `E′(0) = ∑_c κ(c) tr (·)(c)` (`exists_fderiv_eq_sum_trace`, the semisimple part of (4.14)), and
  `G″(0)` is traceless: the trace of the link chart is additive near `0`,
  `tr (-i log (e^{ia} e^{iz} e^{-ia′})) = tr a + tr z - tr a′`
  (`eventually_trace_linkChart_eq_add`, by Lie's formula `det (exp X) = exp (tr X)` and
  continuity, in `BackgroundField/SpecialUnitaryCovariance.lean`), so `tr ∘ G` is linear near `0`
  (`trace_fderiv_fderiv_coarseGaugeChart`). Hence **the polarisation tensor is transverse** for
  every such `E`, with no condition on `E′(0)`: `E″(0) (∂ω, B) = 0`
  (`fderiv_fderiv_gaugeChartDeriv_eq_zero`), in components
  `∑_{c′} Π(c, a; c′, (∂ω)(c′)) = 0` (`sum_polarization_gaugeChartDeriv_eq_zero`).

**Not in this file.** The higher identities of (4.15) (third and fourth derivatives, with the
commutator terms of `G″(0)` and the coefficient `k₂` of `g⁻¹`), and their use in (4.16)–(4.37),
which reads the functions `H_j` of CMP 102b (174), (179)–(180) and their tree-graph expansions
(CMP 102b §G): not on disk.
-/

@[expose] public section

open Filter Topology Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M]

/-- **The Ward–Takahashi identity** (T. Bałaban, CMP 109 (1987), (4.9), (4.13)): for `E` analytic
at `0` and gauge invariant near `0` through the gauge chart,
`E″(0) (∂ω, B) + E′(0) (G″(0) ((ω, 0), (0, B))) = 0`, `∂ω = G′(0) (ω, 0)` the infinitesimal gauge
transformation `c ↦ ω(c₋) - ω(c₊)`. -/
theorem fderiv_fderiv_gaugeChartDeriv_add (E : (LatticeLink (ι → ZMod M) ι → A) → ℂ)
    (hE : AnalyticAt ℂ E 0)
    (hinv : ∀ᶠ p : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) in 𝓝 0,
      E (coarseGaugeChart p.1 p.2) = E p.2)
    (ω : (ι → ZMod M) → A) (B : LatticeLink (ι → ZMod M) ι → A) :
    fderiv ℂ (fderiv ℂ E) 0 (gaugeChartDeriv A M (ω, 0)) B +
      fderiv ℂ E 0 (fderiv ℂ (fderiv ℂ fun p : ((ι → ZMod M) → A) ×
        (LatticeLink (ι → ZMod M) ι → A) ↦ coarseGaugeChart p.1 p.2) 0 (ω, 0) (0, B)) = 0 := by
  set G := fun p : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) ↦
    coarseGaugeChart p.1 p.2 with hG
  have hG0 : G 0 = 0 := coarseGaugeChart_zero_zero
  have hEG : AnalyticAt ℂ E (G 0) := by rw [hG0]; exact hE
  have hGa : AnalyticAt ℂ G 0 := analyticAt_coarseGaugeChart
  have h₁ := fderiv_fderiv_comp_apply hEG hGa (ω, 0) (0, B)
  have hsnd : AnalyticAt ℂ (Prod.snd : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) →
      LatticeLink (ι → ZMod M) ι → A) 0 :=
    (ContinuousLinearMap.snd ℂ ((ι → ZMod M) → A) (LatticeLink (ι → ZMod M) ι → A)).analyticAt 0
  have h₂ := fderiv_fderiv_comp_apply (g := Prod.snd) (by simpa using hE) hsnd (ω, 0) (0, B)
  have heq : (E ∘ G) =ᶠ[𝓝 0] (E ∘ Prod.snd) := hinv
  have hd : fderiv ℂ (fderiv ℂ (E ∘ G)) 0 = fderiv ℂ (fderiv ℂ (E ∘ Prod.snd)) 0 :=
    heq.fderiv.fderiv_eq
  rw [hd, h₂, hG0] at h₁
  have hD : fderiv ℂ G 0 = gaugeChartDeriv A M := hasFDerivAt_coarseGaugeChart_zero.fderiv
  have hsnd' : fderiv ℂ (Prod.snd : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) →
      LatticeLink (ι → ZMod M) ι → A) 0 = ContinuousLinearMap.snd ℂ _ _ :=
    fderiv_snd
  have hsnd'' : fderiv ℂ (fderiv ℂ (Prod.snd : ((ι → ZMod M) → A) ×
      (LatticeLink (ι → ZMod M) ι → A) → LatticeLink (ι → ZMod M) ι → A)) 0 = 0 := by
    have : fderiv ℂ (Prod.snd : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) →
        LatticeLink (ι → ZMod M) ι → A) = fun _ ↦ ContinuousLinearMap.snd ℂ _ _ :=
      funext fun _ ↦ fderiv_snd
    rw [this]
    simp
  have hB : gaugeChartDeriv A M (0, B) = B := by
    funext c
    rw [gaugeChartDeriv_apply]
    simp
  rw [hD, hB, hsnd', hsnd''] at h₁
  simp only [ContinuousLinearMap.coe_snd', zero_apply, map_zero,
    add_zero] at h₁
  rw [← h₁]

/-- **The first identity of (4.15)** (CMP 109 (1987)): for a gauge invariant `E` with
`E′(0) = 0` ((4.14), semisimple `𝔤`), `E″(0) (∂ω, B) = 0`. -/
theorem fderiv_fderiv_gaugeChartDeriv_eq_zero_of_fderiv_eq_zero
    (E : (LatticeLink (ι → ZMod M) ι → A) → ℂ) (hE : AnalyticAt ℂ E 0)
    (hinv : ∀ᶠ p : ((ι → ZMod M) → A) × (LatticeLink (ι → ZMod M) ι → A) in 𝓝 0,
      E (coarseGaugeChart p.1 p.2) = E p.2)
    (hE' : fderiv ℂ E 0 = 0) (ω : (ι → ZMod M) → A) (B : LatticeLink (ι → ZMod M) ι → A) :
    fderiv ℂ (fderiv ℂ E) 0 (gaugeChartDeriv A M (ω, 0)) B = 0 := by
  simpa [hE'] using fderiv_fderiv_gaugeChartDeriv_add E hE hinv ω B

section Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] in
/-- The trace of the second derivative of the gauge chart vanishes: the trace of the chart is
linear near `0` (`eventually_trace_linkChart_eq_add`). -/
theorem trace_fderiv_fderiv_coarseGaugeChart [Finite ι] (u v : ((ι → ZMod M) → Matrix n n ℂ) ×
    (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ)) (c : LatticeLink (ι → ZMod M) ι) :
    (fderiv ℂ (fderiv ℂ fun p : ((ι → ZMod M) → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) ↦ coarseGaugeChart p.1 p.2) 0 u v c).trace =
      0 := by
  have := Fintype.ofFinite ι
  set G := fun p : ((ι → ZMod M) → Matrix n n ℂ) ×
    (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) ↦ coarseGaugeChart p.1 p.2
  set tr : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)
  set T : (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) →L[ℂ] ℂ :=
    tr.comp (ContinuousLinearMap.proj c)
  set Lc : (((ι → ZMod M) → Matrix n n ℂ) × (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ)) →L[ℂ] ℂ :=
    tr.comp ((ContinuousLinearMap.fst ℂ (Matrix n n ℂ) (Matrix n n ℂ × Matrix n n ℂ) +
        (ContinuousLinearMap.fst ℂ (Matrix n n ℂ) (Matrix n n ℂ)).comp
          (ContinuousLinearMap.snd ℂ (Matrix n n ℂ) (Matrix n n ℂ × Matrix n n ℂ)) -
        (ContinuousLinearMap.snd ℂ (Matrix n n ℂ) (Matrix n n ℂ)).comp
          (ContinuousLinearMap.snd ℂ (Matrix n n ℂ) (Matrix n n ℂ × Matrix n n ℂ))).comp
      (coarseLinkTriple (Matrix n n ℂ) c))
  have hev : (T ∘ G) =ᶠ[𝓝 0] Lc := by
    have ht : Tendsto (coarseLinkTriple (Matrix n n ℂ) c) (𝓝 0) (𝓝 0) := by
      simpa using (coarseLinkTriple (Matrix n n ℂ) c).continuous.tendsto 0
    filter_upwards [ht.eventually eventually_trace_linkChart_eq_add] with p hp
    simp only [Function.comp_apply, T, G, tr, Lc, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.proj_apply, coarseGaugeChart_apply] at hp ⊢
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply] at hp ⊢
    rw [hp]
    simp [coarseLinkTriple, Matrix.trace_add, Matrix.trace_sub]
  have hLc : fderiv ℂ (fderiv ℂ Lc) 0 = 0 := by
    rw [show fderiv ℂ (⇑Lc) = fun _ ↦ Lc from funext fun _ ↦ Lc.fderiv]
    simp
  have hT2 : fderiv ℂ (fderiv ℂ T) (G 0) = 0 := by
    rw [show fderiv ℂ (⇑T) = fun _ ↦ T from funext fun _ ↦ T.fderiv]
    simp
  have h₁ := fderiv_fderiv_comp_apply (f := T) (g := G) (T.analyticAt _)
    analyticAt_coarseGaugeChart u v
  rw [hev.fderiv.fderiv_eq, hLc, hT2, T.fderiv] at h₁
  simpa [T, tr] using h₁.symm

/-- **The Ward–Takahashi identity for `U(n)`: the polarisation tensor is transverse** (T. Bałaban,
CMP 109 (1987), (4.15), first identity): for `E` analytic at `0`, gauge invariant near `0` through
the gauge chart and invariant near `0` under constant unitary conjugations,
`E″(0) (∂ω, B) = 0` for all generators `ω` and fields `B`. The term `E′(0) (G″(0) (·, ·))` of
(4.13) vanishes because `E′(0)` is a sum of traces (`exists_fderiv_eq_sum_trace`) and `G″(0)` is
traceless (`trace_fderiv_fderiv_coarseGaugeChart`). -/
theorem fderiv_fderiv_gaugeChartDeriv_eq_zero
    (E : (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) → ℂ) (hE : AnalyticAt ℂ E 0)
    (hinv : ∀ᶠ p : ((ι → ZMod M) → Matrix n n ℂ) × (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ)
      in 𝓝 0, E (coarseGaugeChart p.1 p.2) = E p.2)
    (hg : ∀ u : unitary (Matrix n n ℂ),
      ∀ᶠ b in 𝓝 (0 : LatticeLink (ι → ZMod M) ι → Matrix n n ℂ),
        E (fieldConj (Unitary.toUnits u) b) = E b)
    (ω : (ι → ZMod M) → Matrix n n ℂ) (B : LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) :
    fderiv ℂ (fderiv ℂ E) 0 (gaugeChartDeriv (Matrix n n ℂ) M (ω, 0)) B = 0 := by
  have h := fderiv_fderiv_gaugeChartDeriv_add E hE hinv ω B
  obtain ⟨κ, hκ⟩ := exists_fderiv_eq_sum_trace hE.differentiableAt hg
  rw [hκ] at h
  simpa [trace_fderiv_fderiv_coarseGaugeChart] using h

/-- **The polarisation tensor is transverse** (CMP 109 (4.15), first identity, in components):
`∑_{c′} Π(c, a; c′, (∂ω)(c′)) = 0` for the infinitesimal gauge transformation
`(∂ω)(c′) = ω(c′₋) - ω(c′₊)`. -/
theorem sum_polarization_gaugeChartDeriv_eq_zero
    (E : (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) → ℂ) (hE : AnalyticAt ℂ E 0)
    (hinv : ∀ᶠ p : ((ι → ZMod M) → Matrix n n ℂ) × (LatticeLink (ι → ZMod M) ι → Matrix n n ℂ)
      in 𝓝 0, E (coarseGaugeChart p.1 p.2) = E p.2)
    (hg : ∀ u : unitary (Matrix n n ℂ),
      ∀ᶠ b in 𝓝 (0 : LatticeLink (ι → ZMod M) ι → Matrix n n ℂ),
        E (fieldConj (Unitary.toUnits u) b) = E b)
    (ω : (ι → ZMod M) → Matrix n n ℂ) (c : LatticeLink (ι → ZMod M) ι) (a : Matrix n n ℂ) :
    ∑ c', polarization E c a c' (gaugeChartDeriv (Matrix n n ℂ) M (ω, 0) c') = 0 := by
  have h := fderiv_fderiv_gaugeChartDeriv_eq_zero E hE hinv hg ω (Pi.single c a)
  rw [fderiv_fderiv_apply_comm_of_analyticAt hE] at h
  rw [← h]
  conv_rhs => rw [← Finset.univ_sum_single (gaugeChartDeriv (Matrix n n ℂ) M (ω, 0))]
  rw [map_sum]
  rfl

end Matrix

end LatticeGauge
