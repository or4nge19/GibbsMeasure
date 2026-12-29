/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeOneProjected

/-!
# The induction of the common pair over the levels, on the step comparison

QED3.tex 31a47c5, proof of thm:rgfl-common-pair (l.13779–13789): "Both trajectories start with
that scalar pair and zero activities. Inductively suppose their scalar sequences agree, as do
their activity ... families on flat polymers ... thm:rgcov-step-comparison identifies the
extracted mass, vacuum ... and the outgoing activity ... on flat polymers. The scalar recursions
then give the same `m_{j+1}`, `ε^v_{j+1}`, closing the induction." Here the induction is run for
the produced pairs `chamberFlowPairProducedOf` of two sides, each at a sequence of photon
fluctuation families, and then at the print's pair: the top torus's own flow on the side `T + 1`
and the flow at the projected sequence `chamberFlowProjectedFamily` on the side `T`.

REDUCTION, said first. The step comparison at the levels `k ≥ 1` along the produced pairs is the
PREMISE `hstep` of the two induction statements: IF the masses at a level `i + 1` are equal and
the activities agree on flat polymers THEN the outgoing activities of the two steps at the common
mass agree on flat polymers. It is `chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat`
(`Renormalization/ChamberFlowPairAgreeSucc`) once its determinant entry, its logarithm entry, the
two memberships and the ball conditions hold along the flows; none of these is proved on the
carrier at `k ≥ 1`. Proved here: the scalar recursions from the agreement, the induction itself
and its base (the agreement at level one,
`exists_chargeCeiling_chamberFlowPairAgree_one_projected`).

* `chamberFlowPairProducedOf_fst_succ`, `chamberFlowPairProducedOf_snd_succ_succ`,
  `chamberFlowPairVacuumOf_succ`: the recursions of the produced pairs at a sequence of families
  (`rfl`).
* `chamberFlowPairProducedOf_fst_eq_and_chamberFlowPairVacuumOf_eq_of_agree`: the scalar
  sequences of two sides at two sequences of families agree up to a level when the produced
  activities agree on flat polymers below it (the form at families of
  `chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_agree`, whose premise compares
  two native flows).
* `chamberFlowPairAgree_producedOf_of_step`: the induction, from the agreement at level one and
  the step comparison along the produced pairs.
* `exists_chargeCeiling_chamberFlowPairAgree_projected_of_step`: the same at the print's pair,
  with the base discharged, in the frame of the agreement at level one.
* `exists_chargeCeiling_chamberFlowPairProduced_fst_eq_projected_of_le_two`: with no premise
  beyond that frame, the masses and vacua of the print's pair are equal through level two.

NARROWER THAN THE PRINT: the photon family only; the fermion families are those of each torus;
the external scalar families and the bounds of eq:rgfl-common-bounds are not here. Nothing here is
a step of the print's proof until `hstep` is a theorem at the flow's data. Nothing here is a claim
about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

section Recursions

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
  (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)

/-- **The mass recursion at a sequence of photon fluctuation families**
`m_{j+1} = L(m_j + m(E_j))` (QED3.tex 31a47c5 eq:rgfl-coupling-recursion l.13527–13528) at the
produced pairs `chamberFlowPairProducedOf` (`rfl`; the form at families of
`chamberFlowPairProduced_fst_succ`). -/
theorem chamberFlowPairProducedOf_fst_succ (min : ℝ) (j : ℕ) :
    (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).1 =
      (L : ℝ) * ((chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).1 +
        (chamberFlowPairMassExtraction L m T K vK ε α κ j
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).2).re) :=
  rfl

/-- **The activity recursion at a sequence of photon fluctuation families, at the levels
`k ≥ 1`** (QED3.tex 31a47c5 eq:rgfl-slot-recursion l.13536–13540): the produced activity at the
level `j + 2` is the pair step `chamberFlowPairStepSuccOf` at the family of the level `j + 1`, at
the produced pair of that level (`rfl`). -/
theorem chamberFlowPairProducedOf_snd_succ_succ (min : ℝ) (j : ℕ) :
    (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1 + 1)).2 =
      chamberFlowPairStepSuccOf ρ L m T K vK ε α κ mbar p0 j (Z (j + 1))
        (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).1
        (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).2 :=
  rfl

/-- **The vacuum recursion at a sequence of photon fluctuation families**
`ε^v_{j+1} = L³(ε^v_j + ε_v(E_j) + δε_j^0)` (QED3.tex 31a47c5 l.13529–13531) at the produced vacua
`chamberFlowPairVacuumOf` (`rfl`; the form at families of `chamberFlowPairVacuum_succ`). -/
theorem chamberFlowPairVacuumOf_succ (min εin : ℝ) (j : ℕ) :
    chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z min εin (j + 1) =
      (L : ℝ) ^ 3 * (chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z min εin j +
        (chamberFlowPairVacuumExtraction L m T K vK ε α κ j
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).2).re +
        sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
          (depthLogCharge L vK (K - j) ^ p0)) :=
  rfl

end Recursions

/-- REDUCTION, premise first: `hagree`, at every level `1 ≤ i < k` the produced activities of the
two flows agree on flat polymers (`chamberFlowPairAgree`; along the flows this is the outgoing
clause of thm:rgcov-step-comparison, QED3.tex 31a47c5 l.13186–13190, a theorem at level one and
not proved on the carrier above it).
**The scalar sequences of two flows at sequences of photon fluctuation families agree** (QED3.tex
31a47c5, proof of thm:rgfl-common-pair l.13779–13789: "The scalar recursions then give the same
`m_{j+1}`, `ε^v_{j+1}`"): for odd `L`, two sides `T`, `S`, sequences of families `Z` on `T` and
`W` on `S`, one initial pair `(m_in, ε^v_in)` and a level `k` with
`L + 1 + 14 (2L + 1) < L K'_{i+1}` on both sides at the levels `1 ≤ i + 1 < k`, the produced
masses and vacua of `chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf` are equal at every
level `j ≤ k`. The extractions read the activities only
(`chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq`,
`chamberFlowPairMassExtraction_eq_of_massCoeff_eq`,
`chamberFlowPairVacuumExtraction_eq_of_vacuumCoeff_eq`); the box energies are side-free
(`sliceBoxEnergy_chamberFlowSide_eq`; the basis `bE` enters through the number of box coordinates
only). At the torus's own sequences this is
`chamberFlowPairProduced_fst_eq_and_chamberFlowPairVacuum_eq_of_agree`, whose premise compares two
native flows; at the top torus's own sequence and the projected sequence of the reference torus
the premise is the print's. -/
theorem chamberFlowPairProducedOf_fst_eq_and_chamberFlowPairVacuumOf_eq_of_agree (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (m T S K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (W : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m S K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m S K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m S K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m S K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m S K j))))
          (Fin 3) → ℂ)
    (min εin : ℝ) (k : ℕ)
    (hagree : ∀ i, i + 1 < k → chamberFlowPairAgree L m T S K vK ε α κ (i + 1)
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).2
      (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (i + 1)).2)
    (h₁ : ∀ i, i + 1 < k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T K (i + 1))
    (h₂ : ∀ i, i + 1 < k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m S K (i + 1)) :
    ∀ j ≤ k, (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).1 =
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min j).1 ∧
      chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z min εin j =
        chamberFlowPairVacuumOf ρ L m S K vK ε α κ mbar p0 W min εin j := by
  intro j hj
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨hm, hv⟩ := ih (Nat.le_of_succ_le hj)
    have hext : (chamberFlowPairMassExtraction L m T K vK ε α κ j
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).2).re =
        (chamberFlowPairMassExtraction L m S K vK ε α κ j
          (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min j).2).re ∧
        (chamberFlowPairVacuumExtraction L m T K vK ε α κ j
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min j).2).re =
        (chamberFlowPairVacuumExtraction L m S K vK ε α κ j
          (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min j).2).re := by
      cases j with
      | zero => exact ⟨rfl, rfl⟩
      | succ i =>
        have hi : i + 1 < k := by omega
        obtain ⟨hma, hva⟩ := chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq L m T S K vK ε
          α κ i _ _ (h₁ i hi) (h₂ i hi) (hagree i hi)
        exact ⟨congrArg Complex.re (chamberFlowPairMassExtraction_eq_of_massCoeff_eq L m T S K
            vK ε α κ i _ _ (lt_of_le_of_lt (by omega) (h₁ i hi))
            (lt_of_le_of_lt (by omega) (h₂ i hi)) hma),
          congrArg Complex.re (chamberFlowPairVacuumExtraction_eq_of_vacuumCoeff_eq L m T S K
            vK ε α κ i _ _ (lt_of_le_of_lt (by omega) (h₁ i hi))
            (lt_of_le_of_lt (by omega) (h₂ i hi)) hva)⟩
    refine ⟨?_, ?_⟩
    · rw [chamberFlowPairProducedOf_fst_succ, chamberFlowPairProducedOf_fst_succ, hm, hext.1]
    · rw [chamberFlowPairVacuumOf_succ, chamberFlowPairVacuumOf_succ, hv, hext.2,
        sliceBoxEnergy_chamberFlowSide_eq L hL m T S K j bE]

/-- REDUCTION, premises first: `hbase`, the agreement of the two produced activities at level
one; `hstep`, the step comparison along the produced pairs at the levels `1 ≤ i + 1 < k` UNDER
THE PRINT'S INDUCTION HYPOTHESIS: if the produced masses are equal at every level `l ≤ i + 1` and
the produced activities agree on flat polymers at every level `1 ≤ l + 1 ≤ i + 1`, the outgoing
activities of the two pair steps at the common mass agree on flat polymers
(thm:rgcov-step-comparison at `k ≥ 1`, QED3.tex 31a47c5 l.13179–13193, in the induction of
l.13779–13781, "Inductively suppose their scalar sequences agree, as do their activity ...
families on flat polymers").
**The induction of the common pair over the levels, with the step asked under the agreement at
every earlier level** (QED3.tex 31a47c5, proof of thm:rgfl-common-pair l.13779–13789): the
statement of `chamberFlowPairAgree_producedOf_of_step` with the weaker premise `hstep` (its step
premise asks the comparison from the agreement at the one level `i + 1`; that statement is the
case of this one whose step ignores the earlier levels). The proof is that proof: its strong
induction has the equal masses and the agreements at every earlier level in hand when it calls
the step. -/
theorem chamberFlowPairAgree_producedOf_of_step_strong (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (m T S K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (W : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m S K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m S K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m S K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m S K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m S K j))))
          (Fin 3) → ℂ)
    (min εin : ℝ) (k : ℕ)
    (hbase : chamberFlowPairAgree L m T S K vK ε α κ 1
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min 1).2
      (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min 1).2)
    (hstep : ∀ i, i + 2 ≤ k →
      (∀ l ≤ i + 1, (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min l).1 =
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min l).1) →
      (∀ l ≤ i, chamberFlowPairAgree L m T S K vK ε α κ (l + 1)
        (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (l + 1)).2
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (l + 1)).2) →
      chamberFlowPairAgree L m T S K vK ε α κ (i + 1 + 1)
        (chamberFlowPairStepSuccOf ρ L m T K vK ε α κ mbar p0 i (Z (i + 1))
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).1
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).2)
        (chamberFlowPairStepSuccOf ρ L m S K vK ε α κ mbar p0 i (W (i + 1))
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).1
          (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (i + 1)).2))
    (h₁ : ∀ i, i + 1 ≤ k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T K (i + 1))
    (h₂ : ∀ i, i + 1 ≤ k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m S K (i + 1)) :
    ∀ j, j + 1 ≤ k →
      chamberFlowPairAgree L m T S K vK ε α κ (j + 1)
        (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).2
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (j + 1)).2 ∧
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).1 =
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (j + 1)).1 ∧
      chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z min εin (j + 1) =
        chamberFlowPairVacuumOf ρ L m S K vK ε α κ mbar p0 W min εin (j + 1) := by
  have hA : ∀ j, j + 1 ≤ k → chamberFlowPairAgree L m T S K vK ε α κ (j + 1)
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).2
      (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (j + 1)).2 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      cases j with
      | zero => exact hbase
      | succ i =>
        have hma := chamberFlowPairProducedOf_fst_eq_and_chamberFlowPairVacuumOf_eq_of_agree ρ L hL
          m T S K vK ε α κ bE mbar p0 Z W min εin (i + 1)
          (fun i' hi' ↦ ih i' (by omega) (by omega)) (fun i' hi' ↦ h₁ i' (by omega))
          (fun i' hi' ↦ h₂ i' (by omega))
        have hm := (hma (i + 1) le_rfl).1
        have hs := hstep i (by omega) (fun l hl ↦ (hma l hl).1)
          (fun l hl ↦ ih l (by omega) (by omega))
        rw [chamberFlowPairProducedOf_snd_succ_succ, chamberFlowPairProducedOf_snd_succ_succ,
          ← hm]
        exact hs
  intro j hj
  have hsc := chamberFlowPairProducedOf_fst_eq_and_chamberFlowPairVacuumOf_eq_of_agree ρ L hL m T
    S K vK ε α κ bE mbar p0 Z W min εin (j + 1) (fun i hi ↦ hA i (by omega))
    (fun i hi ↦ h₁ i (by omega)) (fun i hi ↦ h₂ i (by omega)) (j + 1) le_rfl
  exact ⟨hA j hj, hsc.1, hsc.2⟩

/-- REDUCTION, premises first: `hbase`, the agreement of the two produced activities at level one
(a theorem at the top torus's own sequence and the projected sequence,
`exists_chargeCeiling_chamberFlowPairAgree_one_projected`); `hstep`, the step comparison along the
produced pairs at the levels `1 ≤ i + 1 < k`: if the produced masses at the level `i + 1` are
equal and the produced activities agree on flat polymers, the outgoing activities of the two pair
steps `chamberFlowPairStepSuccOf` at the common mass agree on flat polymers
(thm:rgcov-step-comparison at `k ≥ 1`, QED3.tex 31a47c5 l.13179–13193; reduced to its determinant
and logarithm entries and the two memberships in
`chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat`; not proved on the carrier).
**The induction of the common pair over the levels** (QED3.tex 31a47c5, proof of
thm:rgfl-common-pair l.13779–13789): for odd `L`, two sides `T`, `S` with sequences of photon
fluctuation families `Z`, `W`, one initial pair and a level `k` with
`L + 1 + 14 (2L + 1) < L K'_{i+1}` on both sides at the levels `i + 1 ≤ k`, at every level
`1 ≤ j + 1 ≤ k` the produced activities agree on flat polymers and the produced masses and vacua
are equal. The case of `chamberFlowPairAgree_producedOf_of_step_strong` whose step reads the
masses at the level `i + 1` and the agreement at the level `i + 1` only. -/
theorem chamberFlowPairAgree_producedOf_of_step (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (m T S K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (W : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m S K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m S K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m S K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m S K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m S K j))))
          (Fin 3) → ℂ)
    (min εin : ℝ) (k : ℕ)
    (hbase : chamberFlowPairAgree L m T S K vK ε α κ 1
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min 1).2
      (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min 1).2)
    (hstep : ∀ i, i + 2 ≤ k →
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).1 =
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (i + 1)).1 →
      chamberFlowPairAgree L m T S K vK ε α κ (i + 1)
        (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).2
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (i + 1)).2 →
      chamberFlowPairAgree L m T S K vK ε α κ (i + 1 + 1)
        (chamberFlowPairStepSuccOf ρ L m T K vK ε α κ mbar p0 i (Z (i + 1))
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).1
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).2)
        (chamberFlowPairStepSuccOf ρ L m S K vK ε α κ mbar p0 i (W (i + 1))
          (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (i + 1)).1
          (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (i + 1)).2))
    (h₁ : ∀ i, i + 1 ≤ k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T K (i + 1))
    (h₂ : ∀ i, i + 1 ≤ k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m S K (i + 1)) :
    ∀ j, j + 1 ≤ k →
      chamberFlowPairAgree L m T S K vK ε α κ (j + 1)
        (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).2
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (j + 1)).2 ∧
      (chamberFlowPairProducedOf ρ L m T K vK ε α κ mbar p0 Z min (j + 1)).1 =
        (chamberFlowPairProducedOf ρ L m S K vK ε α κ mbar p0 W min (j + 1)).1 ∧
      chamberFlowPairVacuumOf ρ L m T K vK ε α κ mbar p0 Z min εin (j + 1) =
        chamberFlowPairVacuumOf ρ L m S K vK ε α κ mbar p0 W min εin (j + 1) :=
  chamberFlowPairAgree_producedOf_of_step_strong ρ L hL m T S K vK ε α κ bE mbar p0 Z W min εin k
    hbase (fun i hi hm ha ↦ hstep i hi (hm (i + 1) le_rfl) (ha i le_rfl)) h₁ h₂

open Classical in
/-- REDUCTION, premise first: `hstep`, the step comparison at the levels `1 ≤ i + 1 < k` along the
two flows: if the produced masses at the level `i + 1` are equal and the produced activities agree
on flat polymers, the outgoing activities of the top torus's own pair step and of the pair step at
the projected family, at the common mass, agree on flat polymers (thm:rgcov-step-comparison at
`k ≥ 1`, QED3.tex 31a47c5 l.13179–13193; not proved on the carrier: its determinant entry, its
logarithm entry and the membership at the projected family are owed,
`chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat`).
**The induction of the common pair at the top torus's own flow and the flow at the projected
sequence** (QED3.tex 31a47c5, proof of thm:rgfl-common-pair l.13779–13789, the reference
trajectory run with the projection of the top system, l.13494–13500): in the frame of
`exists_chargeCeiling_chamberFlowPairAgree_one_projected` (odd `L ≥ 4^8`, `0 ≤ α < 1`, a
reflection eigenbasis, a rate of the window, `0 < ε ≤ 1/200`, eventually in `m`, for every `p₀` a
charge ceiling, then the data of the flow with the volume condition, the mass `μ` and
non-degenerate level-zero data), for every level `k` with `L + 1 + 14 (2L + 1) < L K'_{i+1}(T)`
at the levels `i + 1 ≤ k` and every initial vacuum, at every level `1 ≤ j + 1 ≤ k` the produced
activities `chamberFlowPairProduced` (side `T + 1`) and `chamberFlowPairProducedOf` at the
projected sequence (side `T`) agree on flat polymers, and the produced masses and vacua are equal.
The base of the induction is the theorem at level one; the side condition on the side `T + 1`
follows from the divisibility of the sides. NARROWER THAN THE PRINT: the photon family only; the
step comparison above level zero is the premise. -/
theorem exists_chargeCeiling_chamberFlowPairAgree_projected_of_step
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), 0 < mbar →
      Real.exp (-depthLogCharge L vK K) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) →
      ∀ μ : ℝ, |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)) →
      ∀ k : ℕ,
      (∀ i, i + 2 ≤ k →
        (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ (i + 1)).1 =
          (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ (i + 1)).1 →
        chamberFlowPairAgree L m (T + 1) T K vK ε α κd (i + 1)
          (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ (i + 1)).2
          (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ (i + 1)).2 →
        chamberFlowPairAgree L m (T + 1) T K vK ε α κd (i + 1 + 1)
          (chamberFlowPairStepSucc ρ L m (T + 1) K vK ε α κd bE mbar p0 i
            (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ (i + 1)).1
            (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ (i + 1)).2)
          (chamberFlowPairStepSuccOf ρ L m T K vK ε α κd mbar p0 i
            (chamberFlowProjectedFamily L hL m T K bE (i + 1))
            (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ (i + 1)).1
            (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ (i + 1)).2)) →
      (∀ i, i + 1 ≤ k → L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T K (i + 1)) →
      ∀ εin : ℝ, ∀ j, j + 1 ≤ k →
        chamberFlowPairAgree L m (T + 1) T K vK ε α κd (j + 1)
          (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ (j + 1)).2
          (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ (j + 1)).2 ∧
        (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ (j + 1)).1 =
          (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ (j + 1)).1 ∧
        chamberFlowPairVacuum ρ L m (T + 1) K vK ε α κd bE mbar p0 μ εin (j + 1) =
          chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ εin (j + 1) := by
  intro κd hκd1 hκd2 ε hε hεbar
  have H0 := exists_chargeCeiling_chamberFlowPairAgree_one_projected hρ hρ1 L hL hL8 hα0 hα1 bE
    hbE κd hκd1 hκd2 ε hε hεbar
  filter_upwards [H0] with m hm p0
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun T K vK mbar hmbar hcharge hvol μ hμ h k hstep hside εin j hj ↦ ?_⟩
  have hside' : ∀ i, i + 1 ≤ k →
      L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m (T + 1) K (i + 1) := fun i hi ↦
    lt_of_lt_of_le (hside i hi) (Nat.mul_le_mul_left L (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (NeZero.ne _))
      (chamberFlowSide_dvd_chamberFlowSide L m K (i + 1) (Nat.le_succ T))))
  have key := chamberFlowPairAgree_producedOf_of_step ρ L hL m (T + 1) T K vK ε α κd bE mbar p0
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m (T + 1) K i)
      (L ^ m) (chamberFlowSide L m (T + 1) K i) i bE)
    (chamberFlowProjectedFamily L hL m T K bE) μ εin k ?_ ?_ hside' hside j hj
  · simpa only [chamberFlowPairProducedOf_weakenedBasisFluctuation,
      chamberFlowPairVacuumOf_weakenedBasisFluctuation] using key
  · simpa only [chamberFlowPairProducedOf_weakenedBasisFluctuation] using
      H T K vK mbar hmbar hcharge hvol μ hμ h
  · intro i hi
    simpa only [chamberFlowPairProducedOf_weakenedBasisFluctuation,
      chamberFlowPairStepSuccOf_weakenedBasisFluctuation] using hstep i hi

open Classical in
/-- **The scalar sequences of the top torus's own flow and of the flow at the projected sequence
agree through level two** (QED3.tex 31a47c5, thm:rgfl-common-pair l.13751–13752, "its mass and
vacuum sequence agree with those on the top torus", at the first levels; the recursion
l.13527–13531): in the frame of `exists_chargeCeiling_chamberFlowPairAgree_one_projected`, if
`L + 1 + 14 (2L + 1) < L K'_1(T)`, then for every initial vacuum the produced masses and vacua of
`chamberFlowPairProduced` (side `T + 1`) and of `chamberFlowPairProducedOf`,
`chamberFlowPairVacuumOf` at the projected sequence (side `T`) are equal at every level `j ≤ 2`.
No premise beyond the frame: the agreement at level one is the theorem, and
`chamberFlowPairProducedOf_fst_eq_and_chamberFlowPairVacuumOf_eq_of_agree` at `k = 2` reads no
other level; `m_2 = L (m_1 + m(E_1))` reads the extraction of the level-one activities, which are
not zero. NARROWER THAN THE PRINT: the photon family only; the levels `≤ 2` only. -/
theorem exists_chargeCeiling_chamberFlowPairProduced_fst_eq_projected_of_le_two
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), 0 < mbar →
      Real.exp (-depthLogCharge L vK K) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) →
      ∀ μ : ℝ, |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)) →
      L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T K (0 + 1) →
      ∀ εin : ℝ, ∀ j ≤ 2,
        (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ j).1 =
          (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ j).1 ∧
        chamberFlowPairVacuum ρ L m (T + 1) K vK ε α κd bE mbar p0 μ εin j =
          chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ εin j := by
  intro κd hκd1 hκd2 ε hε hεbar
  have H0 := exists_chargeCeiling_chamberFlowPairAgree_one_projected hρ hρ1 L hL hL8 hα0 hα1 bE
    hbE κd hκd1 hκd2 ε hε hεbar
  filter_upwards [H0] with m hm p0
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun T K vK mbar hmbar hcharge hvol μ hμ h hside εin j hj ↦ ?_⟩
  have hside' : L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m (T + 1) K (0 + 1) :=
    lt_of_lt_of_le hside (Nat.mul_le_mul_left L (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (NeZero.ne _))
      (chamberFlowSide_dvd_chamberFlowSide L m K (0 + 1) (Nat.le_succ T))))
  have key := chamberFlowPairProducedOf_fst_eq_and_chamberFlowPairVacuumOf_eq_of_agree ρ L hL m
    (T + 1) T K vK ε α κd bE mbar p0
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m (T + 1) K i)
      (L ^ m) (chamberFlowSide L m (T + 1) K i) i bE)
    (chamberFlowProjectedFamily L hL m T K bE) μ εin 2 ?_ ?_ ?_ j hj
  · simpa only [chamberFlowPairProducedOf_weakenedBasisFluctuation,
      chamberFlowPairVacuumOf_weakenedBasisFluctuation] using key
  · intro i hi
    obtain rfl : i = 0 := by omega
    simpa only [chamberFlowPairProducedOf_weakenedBasisFluctuation] using
      H T K vK mbar hmbar hcharge hvol μ hμ h
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hside'
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hside

end AbelianGauge
