/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariation

/-!
# CMP 102b Proposition 4, sentence S2: the derivative of `V` is analytic

T. Bałaban, CMP 102 (1985) 277, Proposition 4 (D.md:157): "The functional derivative of `V(A′)`
is an analytic function on this space" — the space of configurations with values in the
complexified algebra satisfying (77). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed.

* `analyticOnNhd_fderiv_weightedWilsonActionC_comp_sub_sub`: for every map `D` analytic on a set
  `s`, continuous linear `T`, `H`, every continuous linear `τ` and weights `c`, the functional
  `V(B) = 𝒜(T(B - H D(B))) - ½ ∑_p c_p τ (curl (T B)(p)²)` (`𝒜 = weightedWilsonActionC e τ c 1`,
  the form of `exists_hasFDerivAt_weightedWilsonActionC_comp_sub_sub`) and its derivative are
  analytic on `s` (`analyticAt_weightedWilsonActionC`: `𝒜` is entire; `AnalyticOnNhd.fderiv`);
* `analyticOnNhd_fderiv_towerFlatAction_sub` (**S2 at the carrier's objects**): with `D` the
  linearising map of (0.4) (analytic on the ball of radius `a₃` of `towerFlatLinearizingMap_spec`),
  `δV/δA′` is analytic on the layered ball of radius `a₃` — which contains the ball (77) of
  radius `a₃ / 2` (`norm_le_two_mul_of_norm_sub_le`). GENERALISATION: every continuous linear `τ`
  and every plaquette weight `c` (the print's are `n⁻¹ tr` and `1_{p ⊂ Ω₀}`).
-/

@[expose] public section

open Finset Metric

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] (e : ι → X)

section Variation

variable [Fintype X] [Fintype ι] [LinearOrder ι]

/-- **The functional `V` of CMP 102b (157) at `U₀ = 1` and its derivative are analytic wherever `D`
is** (Proposition 4, D.md:157, the analyticity sentence; at the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed): for `D` analytic on `s`, continuous linear
`T` and `H`, continuous linear `τ` and weights `c`, the map
`B ↦ 𝒜(T(B - H D(B))) - ½ ∑_p c_p τ (curl (T B)(p)²)` and its derivative are analytic on `s`. -/
theorem analyticOnNhd_fderiv_weightedWilsonActionC_comp_sub_sub {Γ : Type*} [Group Γ]
    [MulAction Γ A] [IsScalarTower Γ A A] {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E)
    {D : E → Y} {s : Set E} (hD : AnalyticOnNhd ℂ D s) :
    AnalyticOnNhd ℂ (fun B ↦ weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)
        (T (B - H (D B))) - ∑ p, c p * (τ (curlC e (T B) p * curlC e (T B) p) / 2)) s ∧
      AnalyticOnNhd ℂ (fderiv ℂ (fun B ↦ weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)
        (T (B - H (D B))) - ∑ p, c p * (τ (curlC e (T B) p * curlC e (T B) p) / 2))) s := by
  have hV : AnalyticOnNhd ℂ (fun B ↦ weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)
      (T (B - H (D B))) - ∑ p, c p * (τ (curlC e (T B) p * curlC e (T B) p) / 2)) s := by
    intro B hB
    have hg : AnalyticAt ℂ (fun B ↦ T (B - H (D B))) B :=
      (T.analyticAt _).comp (analyticAt_id.sub ((H.analyticAt _).comp (hD B hB)))
    have hW : AnalyticAt ℂ (fun B ↦ weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ)
        (T (B - H (D B)))) B :=
      AnalyticAt.comp (g := weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ))
        (f := fun B ↦ T (B - H (D B)))
        (analyticAt_weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) (T (B - H (D B)))) hg
    have hq : AnalyticAt ℂ
        (fun B ↦ ∑ p, c p * (τ (curlC e (T B) p * curlC e (T B) p) / 2)) B := by
      refine Finset.analyticAt_fun_sum _ fun p _ ↦ analyticAt_const.mul ?_
      have hL : AnalyticAt ℂ (fun B ↦ curlC e (T B) p) B :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticePlaquette X ι ↦ A) p).comp
          ((curlCLM (A := A) e).comp T)).analyticAt B
      exact ((τ.analyticAt _).comp (hL.mul hL)).div_const
    exact hW.sub hq
  exact ⟨hV, hV.fderiv⟩

end Variation

section Tower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **CMP 102b Proposition 4, S2: `δV/δA′` is analytic on the ball** (D.md:157; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): with the radius
`a₃` of `towerFlatLinearizingMap_spec` (depending on `d`, `L` and `A` only), for every volume,
depth, domain sequence separated by `ϱ ≥ ϱ₀`, axial order, continuous linear `τ` and plaquette
weight `c`, the derivative of
`V(B) = 𝒜(B - H D(B)) - ½ ∑_p c_p τ (curl B(p)²)` (`D` the linearising map of (0.4), `H` the flat
`H`, `𝒜 = weightedWilsonActionC (Pi.single · 1) τ c 1`) is analytic on the layered ball of radius
`a₃`, which contains the ball (77) of radius `a₃ / 2` (`norm_le_two_mul_of_norm_sub_le`).
GENERALISATION: every `τ` and every `c` (the print's are `n⁻¹ tr` and `1_{p ⊂ Ω₀}`, the weight of
`exists_hasFDerivAt_towerFlatAction_sub_trace`). No compiled instance with a non-vacuous separation
(the instance on the two-layer sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` is
owed). -/
theorem analyticOnNhd_fderiv_towerFlatAction_sub [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ a₃ > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ (τ : A →L[ℂ] ℂ) (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ),
          AnalyticOnNhd ℂ (fderiv ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ c
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o B))) -
            ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)))
            (ball 0 a₃) := by
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱ₃, -, hspec⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  refine ⟨a₃, ha₃, ϱ₃, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' τ c ↦ ?_⟩
  have hD := (hspec ϱ hϱ N K Mc Ω hΩ hN o ho ho').1
  have hV : AnalyticOnNhd ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
      weightedWilsonActionC (Pi.single · 1) τ c
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
          (towerFlatLinearizingMap A L K N Ω o B))) -
      ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
        curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) (ball 0 a₃) := by
    intro B hB
    have hT := (ScaledSup.equiv (layerCurlScaling A L K N Ω)).analyticAt
      (B - towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o B))
    have hg : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
        ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
          (towerFlatLinearizingMap A L K N Ω o B))) B :=
      AnalyticAt.comp (f := fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          B - towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o B)) hT
        (analyticAt_id.sub (((towerFlatVariationalH A L K N Ω o).analyticAt _).comp (hD B hB)))
    have hW : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
        weightedWilsonActionC (Pi.single · 1) τ c
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o B)))) B :=
      AnalyticAt.comp (g := weightedWilsonActionC (Pi.single · 1) τ c
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A))
        (f := fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o B)))
        (analyticAt_weightedWilsonActionC _ τ c _ _) hg
    have hq : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
        ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
          curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) B := by
      refine Finset.analyticAt_fun_sum _ fun p _ ↦ analyticAt_const.mul ?_
      have hL : AnalyticAt ℂ (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
          curlC (Pi.single · 1) (ScaledSup.toFun B) p) B :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ :
            LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦ A) p).comp
          ((curlCLM (A := A) (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).comp
            (ScaledSup.equiv (layerCurlScaling A L K N Ω)).toContinuousLinearMap)).analyticAt B
      exact ((τ.analyticAt _).comp (hL.mul hL)).div_const
    exact hW.sub hq
  exact hV.fderiv

end Tower

end LatticeGauge
