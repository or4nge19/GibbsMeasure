/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonWeakLimits
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Specification.RandomField.LocalSeparation

/-!
# Reflection positivity of the periodic Wilson DLR states at a mirror, by fold domination

YM4/LP Theorem `lp:thm-all-mirrors` (`YM4/LP/YM4_LP.tex` L1114–1124, proof L1127–1175, upstream
`58f1e2e`; YM4_1400 `thm:amrp-all-periodic` L125126–125141), `β > 0` part, **as a reduction** to
the two LP clauses its proof consumes:

* Theorem `lp:thm-link-symmetry` (L657–662), its consequence "in particular it is invariant under
  all translations in `2aℤ⁴`": every periodic Wilson DLR state is invariant under the translations
  of a fixed group `Q` of periods (`Q = 2ℤ⁴` in LP);
* Lemma `lp:lem-fold-domination` (L982–990) at the mirror `θ`: for every bounded real Borel local
  test `A` and every `Q`-invariant Wilson DLR state `ν` there is a `Q`-invariant Wilson DLR state
  `ρ`, invariant under `θ` and reflection positive on the continuous local functions of the bonds
  of the closed positive half, with `ν(A) ≤ ρ(A)`.

`LatticeGauge.measurePreserving_isReflectionPositive_of_linkSymmetry_of_foldDomination`: under
these two clauses every periodic Wilson DLR state is invariant under `θ` and reflection positive
on the bounded Borel observables of the finite parts of the closed positive half
(`RandomField.IsReflectionPositive`). The proof is LP's: the `Q`-invariant class is weakly compact
and convex (`LatticeGauge.isCompact_periodicWilsonGibbs`, `isMixtureClosed_periodicWilsonGibbs`),
its `θ`-invariant reflection positive part is closed and convex, and a law outside it is separated
from it by a continuous local test, against fold domination
(`RandomField.measurePreserving_isReflectionPositive_of_forall_exists_le`).

The lattice mirrors act continuously (`LatticeGauge.continuous_toFun_latticeIsometry`), so the
reduction applies to every mirror `latticeIsometry g` of `ℤ^{d+1}`. Link symmetry (`hlink` at
`Q = 2ℤ^{d+1}`) is PROVED in
`LatticeGauge.measurePreserving_mirrorReflection_and_linkShift_of_mem_GP` (LinkSymmetry). NOT
proved here: fold domination (owed, Divergences GIBBS-PERIODIC-LP: it needs the chessboard and the
finite reflection positivity on the split tori, the Gibbs lower tangent there and the perturbed
local Gibbs limits) and the `β = 0` clause of `lp:thm-all-mirrors` (product Haar,
`LatticeGauge.wilsonGibbs_zero_mirror`, MirrorGroup).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Filter Topology TopologicalSpace Potential Matrix
open scoped ENNReal NNReal ComplexOrder ComplexConjugate BoundedContinuousFunction

namespace LatticeGauge

variable {G : Type*} {d : ℕ} [Group G] [MeasurableSpace G] {n' : Type*} [Fintype n']
  [DecidableEq n']

/-- **The lattice isometries act continuously on the gauge fields**: they move the links and
invert the transports on the reversed ones. -/
theorem continuous_toFun_latticeIsometry {ι R : Type*} [LinearOrder ι] [DecidableEq ι] [Ring R]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableInv G] (g : AffineSignedPerm ι) :
    Continuous (latticeIsometry (R := R) (G := G) g).toFun := by
  have hspin : ∀ l, Continuous ((latticeIsometry (R := R) (G := G) g).spin l : G → G) := by
    intro l
    simp only [latticeIsometry, MonoidHom.coe_mk, OneHom.coe_mk, cubicalTransformation]
    split_ifs
    · exact continuous_id
    · exact continuous_inv
  exact continuous_pi fun l ↦ (hspin l).comp (continuous_apply _)

variable [TopologicalSpace G] [PolishSpace G] [BorelSpace G] [CompactSpace G]
  [MeasurableMul₂ G] [MeasurableInv G]

omit [PolishSpace G] [CompactSpace G] in
/-- **The `Q`-invariant Wilson DLR class is closed under mixtures.** -/
theorem isMixtureClosed_periodicWilsonGibbs (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] (β : ℝ) (Q : AddSubgroup (Fin (d + 1) → ℤ)) :
    RandomField.IsMixtureClosed (GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) := by
  rintro μ hμ μ' hμ' a b hab ρ' hρ'
  have hc := convex_periodicWilsonGibbs ρ ν β Q
    (x := (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    ⟨⟨inferInstance, hμ.1⟩, hμ.2⟩ ⟨⟨inferInstance, hμ'.1⟩, hμ'.2⟩ (a := (a : ℝ≥0∞))
    (b := (b : ℝ≥0∞)) zero_le zero_le (by rw [← ENNReal.coe_add, hab, ENNReal.coe_one])
  have hρ'' : (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      (a : ℝ≥0∞) • (μ : Measure _) + (b : ℝ≥0∞) • (μ' : Measure _) := by
    rw [hρ']
    rfl
  rw [← hρ''] at hc
  exact ⟨hc.1.2, hc.2⟩

/-- **Reduction of YM4/LP Theorem `lp:thm-all-mirrors` (`β > 0`, one mirror) to Theorem
`lp:thm-link-symmetry` and Lemma `lp:lem-fold-domination`** (L1127–1146). Let every periodic
Wilson DLR state be invariant under the translations of `Q` (`hlink`: link symmetry, "in
particular invariant under `2aℤ⁴`", `Q = 2ℤ⁴`), and let fold domination hold at the continuous
mirror `θ` with closed positive half `P` (`hfold`). Then every periodic Wilson DLR state is
invariant under `θ` and reflection positive on the bounded Borel observables of the finite parts of
`P`. -/
theorem measurePreserving_isReflectionPositive_of_linkSymmetry_of_foldDomination
    (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ)
    (Q : AddSubgroup (Fin (d + 1) → ℤ))
    (hlink : ∀ μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β),
      IsLatticePeriodic (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) →
      ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
        (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ)
    {θ : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) →
      LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G} (hθ : Continuous θ)
    (P : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (hfold : ∀ A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ,
      (∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A) →
      (∃ C, ∀ F, |A F| ≤ C) →
      ∀ μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
          (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
        {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
          ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
      ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
          (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
        {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
          ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
        MeasurePreserving θ (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
        (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))), (Λ : Set _) ⊆ P →
          ∀ g : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (g (Λ.restrict (θ F))) * g (Λ.restrict F)
            ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
        ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
          ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) :
    MeasurePreserving θ (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ ∧
      RandomField.IsReflectionPositive
        (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) θ P :=
  RandomField.measurePreserving_isReflectionPositive_of_forall_exists_le
    (isCompact_periodicWilsonGibbs ρ ν β Q) (isMixtureClosed_periodicWilsonGibbs ρ ν β Q) hθ
    hfold ⟨hμ, hlink μ hμ hper⟩

end LatticeGauge
