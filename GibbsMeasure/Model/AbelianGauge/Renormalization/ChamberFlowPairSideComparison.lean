/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedMasses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepComparison

/-!
# The flow on two sides: the extractions and the box energies

QED3.tex 31a47c5 thm:rgcov-step-comparison (l.13179–13194): on two admissible sides, real incoming
activities that agree on flat polymers have equal extracted mass and vacuum contributions. The
proof of thm:rgfl-common-pair (l.13773–13793) applies it on the sides `R_top` and `R^*` of the side
family (l.13380–13392): "thm:rgcov-step-comparison identifies the extracted mass, vacuum and box
contribution" (l.13786–13787). On the side `h L^T` the level-`j` torus of the flow has `L K'_j`
cubes per side, `K'_j = L^{T+(K-j)-m-1}` (`chamberFlowSide`); the side enters the step maps and
the extractions of the flow only through `K'_j`. This file proves the scalar entries of the
comparison at the levels of the flow, for any two sides `T₁`, `T₂`:

* `chamberMassExtraction_eq_of_massCoeff_eq`, `chamberVacuumExtraction_eq_of_vacuumCoeff_eq`: on
  two tori of `L K₁` and `L K₂` cubes per side, both larger than `2(L + 1)`, the extractions
  `m(𝓔)` and `ε_v(𝓔)` are equal when the local mass (vacuum) coefficients of the zero-connection
  families agree at the reductions of every small covering polymer through the base cube ([CV1,
  eq:rgcov-counterterms], in the form of `Extraction.massCounterterm_eq_of_agree`);
* `chamberFlowPairMassExtraction_eq_of_massCoeff_eq`,
  `chamberFlowPairVacuumExtraction_eq_of_vacuumCoeff_eq`: the same for the extractions of the
  pair levels of the flow on the sides `T₁` and `T₂`;
* `sliceBoxEnergy_chamberFlowSide_eq`: the box energy `δε_j⁰` of a level is the same on every
  side ([CV1, eq:rgcov-box-vacuum]: it depends on `L` and `p_{0,j}` only).

The second conclusion of thm:rgcov-step-comparison, the agreement of the outgoing activities on
flat polymers, is not proved in this file.

## References

* QED3.tex (31a47c5): thm:rgcov-step-comparison (l.13179–13194), the side family
  (l.13380–13392), the recursion (l.13520–13540), thm:rgfl-common-pair (l.13749–13804).
* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Theorem B, eq:rgcov-counterterms,
  eq:rgcov-box-vacuum.
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph

namespace AbelianGauge

open Extraction Polymer ExteriorAlgebra

/-- **The mass extractions of two tori agree** ([CV1, eq:rgcov-counterterms]; QED3.tex 31a47c5
thm:rgcov-step-comparison l.13186–13188: "Their extracted mass and vacuum contributions are
equal"): on the tori of `L K₁` and `L K₂` cubes per side, both larger than `2(L + 1)`, at the same
level `k`, cube side `M` and site measure `ν'`, `m(𝓔₁) = m(𝓔₂)` when the local mass coefficients
of the first-localization images of the zero-connection families, with the extraction signs of
each torus, agree at the reductions of every wall-connected covering polymer through the base
cube `0 ∈ ℤ³` of free-net size at most `L` (the agreement on flat polymers, read through the
coefficients). -/
theorem chamberMassExtraction_eq_of_massCoeff_eq {L k M K₁ K₂ : ℕ} [NeZero L] [NeZero M]
    [NeZero K₁] [NeZero K₂]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K₁))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K₂))))] (ν' : ℝ)
    {D₁ D₂ : Type*} [Zero D₁] [Zero D₂] {dom₁ : Set D₁} {dom₂ : Set D₂}
    (𝓔₁ : Finset (Fin 3 → ZMod (L * K₁)) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (𝓔₂ : Finset (Fin 3 → ZMod (L * K₂)) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h₁ : 2 * (L + 1) < L * K₁) (h₂ : 2 * (L + 1) < L * K₂)
    (hagree :
      ∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
          ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
          treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
        massCoeff (fun x : ChamberSite (L ^ k * (L * (M * K₂))) ↦
            cubeIndex (L ^ k * M) (L * K₂) x.1)
          (ordinaryGen (L ^ k * (L * (M * K₂)))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K₂))) 0)
          (ordinaryGen (L ^ k * (L * (M * K₂)))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K₂))) 1)
          ν' (polymerLiftSign (L ^ k * M) (L * K₂))
          (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (M * K₂))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K₂))) (L ^ k * M)
                (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K₂))))))
            (extendFamily _ 𝓔₂ X 0))
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * K₂))) =
        massCoeff (fun x : ChamberSite (L ^ k * (L * (M * K₁))) ↦
            cubeIndex (L ^ k * M) (L * K₁) x.1)
          (ordinaryGen (L ^ k * (L * (M * K₁)))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K₁))) 0)
          (ordinaryGen (L ^ k * (L * (M * K₁)))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K₁))) 1)
          ν' (polymerLiftSign (L ^ k * M) (L * K₁))
          (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (M * K₁))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K₁))) (L ^ k * M)
                (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K₁))))))
            (extendFamily _ 𝓔₁ X 0))
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * K₁)))) :
    chamberMassExtraction L k M K₁ ν' 𝓔₁ = chamberMassExtraction L k M K₂ ν' 𝓔₂ := by
  have h := massCounterterm_eq_of_agree (L := ((L : ℕ) : ENNReal)) (by exact_mod_cast h₁)
    (by exact_mod_cast h₂) 0 hagree
  simp only [Pi.zero_apply, Int.cast_zero] at h
  exact congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)

/-- **The vacuum extractions of two tori agree** ([CV1, eq:rgcov-counterterms]; QED3.tex
31a47c5 thm:rgcov-step-comparison l.13186–13188): on the tori of `L K₁` and `L K₂` cubes per side,
both larger than `2(L + 1)`, at the same level `k`, cube side `M` and site measure `ν'`,
`ε_v(𝓔₁) = ε_v(𝓔₂)` when the local vacuum coefficients of the zero-connection families agree at
the reductions of every wall-connected covering polymer through the base cube `0 ∈ ℤ³` of
free-net size at most `L`. -/
theorem chamberVacuumExtraction_eq_of_vacuumCoeff_eq {L k M K₁ K₂ : ℕ} [NeZero L] [NeZero M]
    [NeZero K₁] [NeZero K₂]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (ν' : ℝ)
    {D₁ D₂ : Type*} [Zero D₁] [Zero D₂] {dom₁ : Set D₁} {dom₂ : Set D₂}
    (𝓔₁ : Finset (Fin 3 → ZMod (L * K₁)) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (𝓔₂ : Finset (Fin 3 → ZMod (L * K₂)) → dom₂ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h₁ : 2 * (L + 1) < L * K₁) (h₂ : 2 * (L + 1) < L * K₂)
    (hagree :
      ∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
          ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
          treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
        vacuumCoeff (fun x : ChamberSite (L ^ k * (L * (M * K₂))) ↦
            cubeIndex (L ^ k * M) (L * K₂) x.1) ν'
          (fun X ↦ extendFamily _ 𝓔₂ X 0)
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * K₂))) =
        vacuumCoeff (fun x : ChamberSite (L ^ k * (L * (M * K₁))) ↦
            cubeIndex (L ^ k * M) (L * K₁) x.1) ν'
          (fun X ↦ extendFamily _ 𝓔₁ X 0)
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * K₁)))) :
    chamberVacuumExtraction L k M K₁ ν' 𝓔₁ = chamberVacuumExtraction L k M K₂ ν' 𝓔₂ := by
  have h := vacuumCounterterm_eq_of_agree (L := ((L : ℕ) : ENNReal)) (by exact_mod_cast h₁)
    (by exact_mod_cast h₂) 0 hagree
  simp only [Pi.zero_apply, Int.cast_zero] at h
  exact h

/-- **The mass extractions of the flow on two sides agree** (QED3.tex 31a47c5
thm:rgcov-step-comparison l.13186–13188 at the levels of the flow; proof of thm:rgfl-common-pair
l.13786–13787): at a level `j + 1` of the pair levels on the sides `T₁` and `T₂`, with
`L K'_{j+1} > 2(L + 1)` on both, `m(𝓔₁) = m(𝓔₂)` when the local mass coefficients of the two
activities agree at the reductions of every small covering polymer through the base cube
(`chamberMassExtraction_eq_of_massCoeff_eq` at the level data). -/
theorem chamberFlowPairMassExtraction_eq_of_massCoeff_eq
    (L : ℕ) [NeZero L] (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))] (j : ℕ)
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ (j + 1))
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ (j + 1))
    (h₁ : 2 * (L + 1) < L * chamberFlowSide L m T₁ K (j + 1))
    (h₂ : 2 * (L + 1) < L * chamberFlowSide L m T₂ K (j + 1))
    (hagree :
      ∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
          ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
          treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
        massCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₂ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)) x.1)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) 0)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))) 1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)))
          (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (j + 1)))))))
            (extendFamily _
              E₂.1.1 X 0))
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₂ K (j + 1)))) =
        massCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₁ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)) x.1)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))) 0)
          (ordinaryGen (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
            (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))) 1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)))
          (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1))))
                (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (j + 1)))))))
            (extendFamily _
              E₁.1.1 X 0))
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₁ K (j + 1))))) :
    chamberFlowPairMassExtraction L m T₁ K vK ε α κ (j + 1) E₁ =
      chamberFlowPairMassExtraction L m T₂ K vK ε α κ (j + 1) E₂ :=
  chamberMassExtraction_eq_of_massCoeff_eq (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E₁.1.1 E₂.1.1 h₁
    h₂ hagree

/-- **The vacuum extractions of the flow on two sides agree** (QED3.tex 31a47c5
thm:rgcov-step-comparison l.13186–13188 at the levels of the flow): at a level `j + 1` of the
pair levels on the sides `T₁` and `T₂`, with `L K'_{j+1} > 2(L + 1)` on both, `ε_v(𝓔₁) = ε_v(𝓔₂)`
when the local vacuum coefficients of the two activities agree at the reductions of every small
covering polymer through the base cube. -/
theorem chamberFlowPairVacuumExtraction_eq_of_vacuumCoeff_eq
    (L : ℕ) [NeZero L] (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))] (j : ℕ)
    (E₁ : chamberFlowPairSpace L m T₁ K vK ε α κ (j + 1))
    (E₂ : chamberFlowPairSpace L m T₂ K vK ε α κ (j + 1))
    (h₁ : 2 * (L + 1) < L * chamberFlowSide L m T₁ K (j + 1))
    (h₂ : 2 * (L + 1) < L * chamberFlowSide L m T₂ K (j + 1))
    (hagree :
      ∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
          ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
          treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
        vacuumCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₂ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (j + 1)) x.1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (fun X ↦ extendFamily _
            E₂.1.1 X 0)
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₂ K (j + 1)))) =
        vacuumCoeff (fun x : ChamberSite (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T₁ K (j + 1)))) ↦
            cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (j + 1)) x.1)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (fun X ↦ extendFamily _
            E₁.1.1 X 0)
          (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₁ K (j + 1))))) :
    chamberFlowPairVacuumExtraction L m T₁ K vK ε α κ (j + 1) E₁ =
      chamberFlowPairVacuumExtraction L m T₂ K vK ε α κ (j + 1) E₂ :=
  chamberVacuumExtraction_eq_of_vacuumCoeff_eq (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E₁.1.1 E₂.1.1
    h₁ h₂ hagree

/-- **The box energy of a level does not depend on the side** ([CV1, eq:rgcov-box-vacuum];
QED3.tex 31a47c5, proof of thm:rgfl-common-pair l.13786–13787, "the box contribution"): for odd
`L`, the box energy `δε⁰ = sliceBoxEnergy (Fin 3) L κ_b (M K'_j) p` of level `j` on the side `T₁`
equals that on the side `T₂`, at every radius `p` (`sliceBoxEnergy_eq`: it is
`(2 - 2 L^{-3}) (-log P(|g| ≤ p))`). -/
theorem sliceBoxEnergy_chamberFlowSide_eq (L : ℕ) [NeZero L] (hL : Odd L) (m T₁ T₂ K j : ℕ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p : ℝ) :
    sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T₁ K j) p =
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T₂ K j) p := by
  rw [sliceBoxEnergy_eq hL bE, sliceBoxEnergy_eq hL bE]

end AbelianGauge
