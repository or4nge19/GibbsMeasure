/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairSideComparison

/-!
# The scalar sequences of the flow on two sides

QED3.tex 31a47c5, proof of thm:rgfl-common-pair (l.13773–13793): "Both trajectories start with
that scalar pair and zero activities. Inductively suppose their scalar sequences agree, as do their
activity and scalar families on flat polymers … thm:rgcov-step-comparison identifies the extracted
mass, vacuum and box contribution … The scalar recursions then give the same `m_{j+1}`,
`ε^v_{j+1}`, closing the induction." This file is the scalar part of that induction for the
produced trajectories `chamberFlowPairProduced`, `chamberFlowPairVacuum` on two sides `T₁`, `T₂`
from one initial pair:

* `chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_coeff_eq` (a REDUCTION): the
  masses and vacua agree at every level `j ≤ k` when the produced activities agree on flat
  polymers, read through their local mass and vacuum coefficients, at every level `1 ≤ i < k`;
* `chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_le_one`: with no premise, they
  agree at the levels `0` and `1`.

The agreement of the produced activities (the outgoing clause of thm:rgcov-step-comparison along
the trajectories) is not proved in this file.

## References

* QED3.tex (31a47c5): the recursion (l.13520–13540), thm:rgcov-step-comparison (l.13179–13194),
  thm:rgfl-common-pair and its proof (l.13749–13804).
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph

namespace AbelianGauge

open Extraction Polymer ExteriorAlgebra

/-- NATIVE FLOWS, said first (RV215, ruling 218): the premise `hagree` is an agreement between the
NATIVE flows of the two tori; by the review RV215 it is expected to have no instance once it is
asked at a level above one (`k ≥ 2`; it is vacuous at `k ≤ 1`), not proved empty. The print's
premise is the agreement of the top flow with the flow run at the PROJECTED photon family
(QED3.tex 31a47c5 l.13497–13500): as it stands this statement is not a step of the print's proof.
REDUCTION, NOT the source statement. PREMISES, named first: `hagree`, at every level
`1 ≤ i < k` the produced activities of the two trajectories have equal local mass and vacuum
coefficients at the reductions of every small covering polymer through the base cube (their
agreement on flat polymers read through the coefficients; along the trajectories it is the
outgoing clause of thm:rgcov-step-comparison, QED3.tex 31a47c5 l.13186–13190, not proved on the
carrier); `h₁`, `h₂`, the closed conditions `L K'_{i+1} > 2(L + 1)` on both sides at those
levels (below the stop `K'_i` is odd and at least `13`, `unitSide_eq_chamberFlowSide`).
**The scalar sequences of the flow on two sides agree** (QED3.tex 31a47c5, proof of
thm:rgfl-common-pair l.13779–13789): for odd `L`, two sides `T₁`, `T₂`, one initial pair
`(m_in, ε^v_in)` and a level `k`, the produced masses `m_j` and vacua `ε^v_j` of the two
trajectories are equal at every level `j ≤ k`. -/
theorem chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_coeff_eq (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (min εin : ℝ) (k : ℕ)
    (hagree : ∀ i, i + 1 < k →
      (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
            ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
            treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
          massCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m T₂ K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (i + 1)) x.1)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (i + 1)))) 0)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (i + 1)))) 1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (polymerLiftSign (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (i + 1)))
            (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
              ActivityLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (i + 1)))))))
              (extendFamily _
                (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min (i + 1)).2.1.1 X 0))
            (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₂ K (i + 1)))) =
          massCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m T₁ K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (i + 1)) x.1)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (i + 1)))) 0)
            (ordinaryGen (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (i + 1))))
              (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (i + 1)))) 1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (polymerLiftSign (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (i + 1)))
            (fun X ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
              ActivityLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (i + 1))))
                  (L ^ (i + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (i + 1)))))))
              (extendFamily _
                (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min (i + 1)).2.1.1 X 0))
            (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₁ K (i + 1))))) ∧
      (∀ Z : {Z : Finset (Fin 3 → ℤ) // (0 : Fin 3 → ℤ) ∈ Z ∧
            ((cubeWallGraph (Fin 3) ℤ).induce (Z : Set (Fin 3 → ℤ))).Connected ∧
            treeLength Set.univ (unitCube '' (Z : Set (Fin 3 → ℤ))) ≤ ((L : ℕ) : ENNReal)},
          vacuumCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m T₂ K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T₂ K (i + 1)) x.1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (fun X ↦ extendFamily _
              (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min (i + 1)).2.1.1 X 0)
            (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₂ K (i + 1)))) =
          vacuumCoeff (fun x : ChamberSite (L ^ (i + 1) * (L * (L ^ m *
              chamberFlowSide L m T₁ K (i + 1)))) ↦
              cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T₁ K (i + 1)) x.1)
            (((L ^ (i + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (fun X ↦ extendFamily _
              (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min (i + 1)).2.1.1 X 0)
            (Z.1.image fun n μ ↦ (n μ : ZMod (L * chamberFlowSide L m T₁ K (i + 1))))))
    (h₁ : ∀ i, i + 1 < k → 2 * (L + 1) < L * chamberFlowSide L m T₁ K (i + 1))
    (h₂ : ∀ i, i + 1 < k → 2 * (L + 1) < L * chamberFlowSide L m T₂ K (i + 1)) :
    ∀ j ≤ k, (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min j).1 =
        (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min j).1 ∧
      chamberFlowPairVacuum ρ L m T₁ K vK ε α κ bE mbar p0 min εin j =
        chamberFlowPairVacuum ρ L m T₂ K vK ε α κ bE mbar p0 min εin j := by
  intro j hj
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨hm, hv⟩ := ih (Nat.le_of_succ_le hj)
    have hext : (chamberFlowPairMassExtraction L m T₁ K vK ε α κ j
          (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min j).2).re =
        (chamberFlowPairMassExtraction L m T₂ K vK ε α κ j
          (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min j).2).re ∧
        (chamberFlowPairVacuumExtraction L m T₁ K vK ε α κ j
          (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min j).2).re =
        (chamberFlowPairVacuumExtraction L m T₂ K vK ε α κ j
          (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min j).2).re := by
      cases j with
      | zero => exact ⟨rfl, rfl⟩
      | succ i =>
        have hi : i + 1 < k := by omega
        obtain ⟨hma, hva⟩ := hagree i hi
        exact ⟨congrArg Complex.re (chamberFlowPairMassExtraction_eq_of_massCoeff_eq L m T₁ T₂ K
            vK ε α κ i (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min (i + 1)).2
            (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min (i + 1)).2 (h₁ i hi)
            (h₂ i hi) hma),
          congrArg Complex.re (chamberFlowPairVacuumExtraction_eq_of_vacuumCoeff_eq L m T₁ T₂ K
            vK ε α κ i (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min (i + 1)).2
            (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min (i + 1)).2 (h₁ i hi)
            (h₂ i hi) hva)⟩
    refine ⟨?_, ?_⟩
    · rw [chamberFlowPairProduced_fst_succ, chamberFlowPairProduced_fst_succ, hm, hext.1]
    · rw [chamberFlowPairVacuum_succ, chamberFlowPairVacuum_succ, hv, hext.2,
        sliceBoxEnergy_chamberFlowSide_eq L hL m T₁ T₂ K j bE]

/-- **The scalar sequences of the flow on two sides agree at the first two levels** (QED3.tex
31a47c5, proof of thm:rgfl-common-pair l.13779: "Both trajectories start with that scalar pair and
zero activities"; the recursion l.13527–13531 with `E_0 = 0`): for odd `L`, two sides `T₁`, `T₂`
and one initial pair `(m_in, ε^v_in)`, the produced masses and vacua agree at the levels `0` and
`1` (`m_1 = L m_in`, `ε^v_1 = L³(ε^v_in + δε_0⁰)` on both sides, the box energy being side-free). -/
theorem chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_le_one (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (m T₁ T₂ K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (min εin : ℝ) :
    ∀ j ≤ 1, (chamberFlowPairProduced ρ L m T₁ K vK ε α κ bE mbar p0 min j).1 =
        (chamberFlowPairProduced ρ L m T₂ K vK ε α κ bE mbar p0 min j).1 ∧
      chamberFlowPairVacuum ρ L m T₁ K vK ε α κ bE mbar p0 min εin j =
        chamberFlowPairVacuum ρ L m T₂ K vK ε α κ bE mbar p0 min εin j :=
  chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_coeff_eq ρ L hL m T₁ T₂ K vK ε α
    κ bE mbar p0 min εin 1 (fun _ hi ↦ absurd hi (by omega)) (fun _ hi ↦ absurd hi (by omega))
    (fun _ hi ↦ absurd hi (by omega))

end AbelianGauge
