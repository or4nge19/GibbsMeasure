/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesContraction
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Complex
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepReality

/-!
# The actual complex contour means on the printed domain

YM3/YM3_main.tex @5d883a6, I-3-28 and I-3-53 (L909–955, L1101–1110):
the contour families in `complexBlockAverageDomain` lie in the domain of the
existing `lieExpMean ⊤`, at the printed diameter threshold `1/40`. Their means
depend holomorphically on every holomorphic family of bond data. That every mean of a
family of units is a unit is `isUnit_complexContourMean_of_units` (`StepReality`).
No new averaging operation or choice of mean is introduced.

The full averaging ball and uniform counting-kernel estimates of
prop:flat-complex-averaging and I-87-84 remain separate obligations.
-/

@[expose] public section

open NormedSpace Filter

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [Nontrivial A]

/-- The actual contour family lies in the existing mean's domain at the printed
relative diameter (YM3 I-3-28, applied in I-3-48). -/
theorem complexContourMean_mem_domain (e : ι → X) (U : LatticeLink X ι → Aˣ)
    (y : X) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e U y Γ * (pathHolonomy e U y Γ')⁻¹ : Aˣ) : A) - 1‖ ≤ 1 / 40) :
    (fun Γ : contourFamily m ↦ ((pathHolonomy e U y Γ : Aˣ) : A)) ∈
      lieExpMeanDomain (⊤ : Submodule ℂ A) := by
  exact mem_lieExpMeanDomain_top_of_relative_norm_le (𝕂 := ℂ)
    (fun Γ : contourFamily m ↦ pathHolonomy e U y Γ)
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
    (fun Γ ↦ hd Γ Γ.2 _ (axialWord_mem_contourFamily m))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphy of the actual contour mean at every strictly small-diameter family
of complex bond data (YM3 I-3-28, holomorphy clause). -/
theorem analyticAt_complexContourMean (e : ι → X) (G : E → LatticeLink X ι → Aˣ)
    {p : E} (hG : ∀ l, AnalyticAt ℂ (fun q ↦ (G q l : A)) p) (y : X) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy e (G p) y Γ * (pathHolonomy e (G p) y Γ')⁻¹ : Aˣ) : A) - 1‖ <
        1 / 40) :
    AnalyticAt ℂ (fun q ↦ complexContourMean e (G q) y m) p := by
  apply analyticAt_lieExpMean_top_units
    (fun q (Γ : contourFamily m) ↦ pathHolonomy e (G q) y Γ)
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  · intro Γ
    exact analyticAt_coe_pathHolonomy_units e hG y Γ
  · intro Γ
    exact hd Γ Γ.2 _ (axialWord_mem_contourFamily m)

/-- Holomorphy of the actual complex loop when its two contour families have the
printed strict diameter bound (YM3 I-3-41, I-3-53). -/
theorem analyticAt_complexBlockLoop (e : ι → X) (L : ℕ)
    (G : E → LatticeLink X ι → Aˣ) {p : E}
    (hG : ∀ l, AnalyticAt ℂ (fun q ↦ (G q l : A)) p) (y : X) (μ : ι) (m : ι → ℤ)
    (hd : ∀ z ∈ ({y, y + L • e μ} : Set X),
      ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
        ‖((pathHolonomy e (G p) z Γ * (pathHolonomy e (G p) z Γ')⁻¹ : Aˣ) : A) - 1‖ <
          1 / 40) :
    AnalyticAt ℂ (fun q ↦ complexBlockLoop e L (G q) y μ m) p := by
  have hleft := hd y (by simp)
  have hright := hd (y + L • e μ) (by simp)
  have h1 := analyticAt_complexContourMean e G hG y m hleft
  have h2 := analyticAt_complexContourMean e G hG (y + L • e μ) m hright
  obtain ⟨u, hu⟩ := isUnit_complexContourMean_of_units e (G p) (y + L • e μ) m
  have hi := (analyticAt_inverse (𝕜 := ℂ) u).comp_of_eq h2 hu.symm
  have hb := analyticAt_coe_pathHolonomy_units (e := e) hG y (List.replicate L (μ, true))
  have hib := (analyticAt_inverse (𝕜 := ℂ) (pathHolonomy e (G p) y
    (List.replicate L (μ, true)))).comp_of_eq hb rfl
  apply (((h1.mul (analyticAt_coe_pathHolonomy_units (e := e) hG
    (y + ∑ ν, m ν • e ν) (List.replicate L (μ, true)))).mul hi).mul hib).congr
  exact Eventually.of_forall fun q ↦ by
    change complexContourMean e (G q) y m *
      ((pathHolonomy e (G q) (y + ∑ ν, m ν • e ν) (List.replicate L (μ, true)) : Aˣ) : A) *
      Ring.inverse (complexContourMean e (G q) (y + L • e μ) m) *
      Ring.inverse ((pathHolonomy e (G q) y (List.replicate L (μ, true)) : Aˣ) : A) = _
    simp only [complexBlockLoop, Ring.inverse_unit]

section Torus

variable {L N : ℕ} {U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
  {c : LatticeLink (ι → ZMod N) ι}

/-- On the actual domain `𝒪'_c`, both endpoint contour means are in the existing
mean's domain, for every offset (YM3 I-3-53). -/
theorem complexBlockAverageDomain_contourMean_mem_domain
    (hU : U ∈ complexBlockAverageDomain A L N c) {m : ι → ℤ} (hm : m ∈ blockOffsets L) :
    (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) U
      (torusBlockCenter L N c.site) Γ : Aˣ) : A)) ∈ lieExpMeanDomain (⊤ : Submodule ℂ A) ∧
    (fun Γ : contourFamily m ↦ ((pathHolonomy (Pi.single · 1) U
      (torusBlockCenter L N c.site + L • (Pi.single c.dir 1)) Γ : Aˣ) : A)) ∈
        lieExpMeanDomain (⊤ : Submodule ℂ A) := by
  exact ⟨complexContourMean_mem_domain _ U _ m (fun Γ hΓ Γ' hΓ' ↦
      ((hU m hm).1 Γ hΓ Γ' hΓ').le),
    complexContourMean_mem_domain _ U _ m (fun Γ hΓ Γ' hΓ' ↦
      ((hU m hm).2.1 Γ hΓ Γ' hΓ').le)⟩

/-- The actual complex block average is holomorphic at every point of its printed
domain along every holomorphic family of unit-valued bond data (YM3 I-3-55).
The hypothesis is exactly the existing domain at the point being read. -/
theorem analyticAt_coe_complexBlockAverage (G : E → LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    {p : E} (hG : ∀ l, AnalyticAt ℂ (fun q ↦ (G q l : A)) p)
    (hU : G p ∈ complexBlockAverageDomain A L N c) :
    AnalyticAt ℂ (fun q ↦ ((complexBlockAverage L N (G q) c : Aˣ) : A)) p := by
  have hlog (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      AnalyticAt ℂ (fun q ↦ seriesLog ℂ (complexBlockLoop (Pi.single · 1) L (G q)
        (torusBlockCenter L N c.site) c.dir m)) p := by
    have hloop := analyticAt_complexBlockLoop (Pi.single · 1) L G hG
      (torusBlockCenter L N c.site) c.dir m (fun y hy ↦ ?_)
    · exact (analyticOnNhd_seriesLog ℂ _
        (by rw [Metric.mem_ball, dist_eq_norm]; exact (hU m hm).2.2)).comp hloop
    · rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact (hU m hm).1
      · rw [Set.mem_singleton_iff] at hy
        subst y
        exact (hU m hm).2.1
  have hsum := Finset.analyticAt_fun_sum (blockOffsets L) hlog
  have hexp := (exp_analytic (𝕂 := ℂ) _).comp
    (hsum.const_smul (c := (((L : ℝ) ^ Fintype.card ι)⁻¹)))
  apply (hexp.mul (analyticAt_coe_pathHolonomy_units (e := (Pi.single · 1)) hG
    (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)))).congr
  exact Eventually.of_forall fun q ↦ rfl

end Torus

end LatticeGauge
