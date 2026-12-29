/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Potential.Periodic
public import GibbsMeasure.Potential.Space
public import GibbsMeasure.Potential.QuasilocalSpecification
public import GibbsMeasure.Potential.UniformConvergence
public import GibbsMeasure.Specification.ErgodicGibbs
public import GibbsMeasure.Topology.WeakLocalConvergence
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import GibbsMeasure.Mathlib.Topology.Metrizable.Basic

/-!
# Weak limits of Gibbs distributions of absolutely summable potentials

For a potential `Φ ∈ ℬ` over a pseudo-metrizable, second-countable single-spin space `E`, the
finite-volume Gibbs distributions and the Gibbs measures of `γ^Φ` are dominated on each finite
volume `Λ` by `e^{2|β|‖H_Λ‖} ν^S` (Georgii (2.14) with the consistency of `γ`), so by
`MeasureTheory.GibbsMeasure.mapClusterPt_withLocalConvergence_of_mapClusterPt` their limits in the
weak topology of laws are limits in the topology of local convergence, and Georgii's closure
theorems apply. No continuity of the interaction is needed: the interaction terms are only
bounded and Borel.

* `Potential.isClosed_GP_gibbsSpecification`: `𝒢(Φ)` is weakly closed; on a compact `E` it is
  weakly compact (`Potential.isCompact_GP_gibbsSpecification`), and so is its intersection with
  the laws preserved by any family of continuous maps
  (`Potential.isCompact_GP_gibbsSpecification_inter_measurePreserving`). `𝒢(γ)` is convex
  (`MeasureTheory.GibbsMeasure.convex_G`, `convex_G_inter_measurePreserving`).
* `Potential.mem_GP_of_mapClusterPt_periodicModification_weak`: Georgii Example (4.20)(2) for a
  free action of a group of periods, in the weak topology: every weak cluster point of the
  periodic-boundary net is a Gibbs measure of `Φ`, and along a weakly convergent subnet the net
  converges in the topology of local convergence
  (`Potential.tendsto_withLocalConvergence_periodicModification`), so the expectations of every
  bounded Borel local test converge.
* `Potential.mem_GP_of_mapClusterPt_add_smul`: Gibbs measures of `Φ + tΨ`, `Ψ ∈ ℬ`, converge as
  `t → 0` (weak cluster points, along any filter) to Gibbs measures of `Φ`, again with local
  convergence along weakly convergent subnets (`Potential.tendsto_withLocalConvergence_add_smul`).

These are the clauses of the local Gibbs limits of YM4/LP (Lemma `lem:lp-compactness`,
`YM4/LP/YM4_LP.tex` L249–266, upstream `58f1e2e`) at the generality of an absolutely summable
interaction with Borel terms: LP's fixed real periodic interaction of bounded Borel local terms
with a uniformly finite range and finitely many term types per period cell is such a `Ψ`, and
LP's periodically lifted torus laws are the periodic-boundary Gibbs distributions of the
periodic modification (Georgii (4.20)(2); for the Wilson cubic tori
`LatticeGauge.gibbsSpecification_periodicModification_wilsonPotential_apply`).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace MeasureTheory MeasureTheory.GibbsMeasure
open scoped ENNReal

noncomputable section

namespace Potential

/-! ### Domination of the finite-volume Gibbs distributions and of the Gibbs measures -/

section Domination

variable {S E : Type*} [Countable S] [MeasurableSpace E] {Φ : Potential S E} [IsPotential Φ]
  [IsAbsolutelySummable Φ] (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

/-- **The finite-volume Gibbs distributions of a larger volume are dominated**: for `Λ ⊆ Δ`, on
`Λ`-local events `ν₀ γ_Δ ≤ e^{2|β|‖H_Λ‖} ν^S`, by the consistency `ν₀ γ_Δ = ν₀ γ_Δ γ_Λ` and the
domination of `γ_Λ` (`gibbsSpecificationOfAbsolutelySummable_apply_le`). -/
theorem bindPM_gibbsSpecification_apply_le {Λ Δ : Finset S} (h : Λ ⊆ Δ)
    (ν₀ : ProbabilityMeasure (S → E)) {A : Set (S → E)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A) :
    (((gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β).bindPM Δ ν₀ :
        ProbabilityMeasure (S → E)) : Measure (S → E)) A ≤
      ENNReal.ofReal (Real.exp (2 * |β| * Φ.hamiltonianBound Λ)) *
        Measure.infinitePi (fun _ : S ↦ ν) A := by
  set γ := gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β
  have hAm : MeasurableSet A := cylinderEvents_le_pi (X := fun _ : S ↦ E) _ hA
  have := γ.isProbabilityMeasure_bind Δ (ν₀ : Measure (S → E))
  rw [Specification.coe_bindPM, ← γ.bind_bind_of_subset h,
    Measure.bind_apply hAm (γ.measurable_kernel_toMeasure Λ).aemeasurable]
  calc ∫⁻ ω, γ Λ ω A ∂((ν₀ : Measure (S → E)).bind (γ Δ))
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (2 * |β| * Φ.hamiltonianBound Λ)) *
          Measure.infinitePi (fun _ : S ↦ ν) A ∂((ν₀ : Measure (S → E)).bind (γ Δ)) :=
        lintegral_mono fun ω ↦ gibbsSpecificationOfAbsolutelySummable_apply_le ν β Λ ω hA
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **The Gibbs measures are dominated**: on `Λ`-local events every `μ ∈ 𝒢(Φ)` is at most
`e^{2|β|‖H_Λ‖} ν^S`. -/
theorem apply_le_of_mem_GP_gibbsSpecification {μ : ProbabilityMeasure (S → E)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β)) (Λ : Finset S)
    {A : Set (S → E)} (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A) :
    (μ : Measure (S → E)) A ≤
      ENNReal.ofReal (Real.exp (2 * |β| * Φ.hamiltonianBound Λ)) *
        Measure.infinitePi (fun _ : S ↦ ν) A :=
  apply_le_of_mem_GP hμ Λ (cylinderEvents_le_pi (X := fun _ : S ↦ E) _ hA)
    fun ω ↦ gibbsSpecificationOfAbsolutelySummable_apply_le ν β Λ ω hA

end Domination

/-! ### `𝒢(Φ)` is weakly closed and, over a compact single-spin space, weakly compact -/

section Closed

variable {S E : Type*} [Countable S] [MeasurableSpace E] [TopologicalSpace E]
  [PseudoMetrizableSpace E] [SecondCountableTopology E] [BorelSpace E] {Φ : Potential S E}
  [IsPotential Φ] [IsAbsolutelySummable Φ] (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

/-- **The Gibbs measures of `Φ ∈ ℬ` form a weakly closed set**: a weak limit of Gibbs measures is,
by their uniform local domination, a limit in the topology of local convergence, where `𝒢(Φ)` is
closed (Georgii (4.23)(a), `isClosed_setOf_mem_GP`). No continuity of `Φ` is assumed. -/
theorem isClosed_GP_gibbsSpecification :
    IsClosed (GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β)) := by
  refine isClosed_iff_clusterPt.2 fun μ hμ ↦ ?_
  set K := GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β)
  have : NeBot (𝓝 μ ⊓ 𝓟 K) := hμ
  have hK : ∀ᶠ μ' in 𝓝 μ ⊓ 𝓟 K, μ' ∈ K := Filter.mem_inf_of_right (Filter.mem_principal_self K)
  have hloc := tendsto_withLocalConvergence_of_tendsto_of_eventually_le
    (μs := id) (tendsto_id.mono_left inf_le_left)
    (fun Λ ↦ Real.toNNReal (Real.exp (2 * |β| * Φ.hamiltonianBound Λ)) •
      Measure.infinitePi (fun _ : S ↦ ν)) fun Λ ↦ hK.mono fun μ' hμ' A hA ↦ by
        rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
        exact apply_le_of_mem_GP_gibbsSpecification ν β hμ' Λ hA
  exact (isClosed_setOf_mem_GP
    (isQuasilocal_gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β)).mem_of_tendsto hloc hK

/-- **Over a compact single-spin space `𝒢(Φ)` is weakly compact**: closed
(`isClosed_GP_gibbsSpecification`) in the weakly compact space of laws on the compact
configuration space (Prokhorov). -/
theorem isCompact_GP_gibbsSpecification [CompactSpace E] [T2Space E] :
    IsCompact (GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β)) :=
  (isClosed_GP_gibbsSpecification ν β).isCompact

/-- **The Gibbs measures preserved by a family of continuous maps form a weakly compact set**
over a compact single-spin space (with the translations of a period group: the periodic Gibbs
class of that group). -/
theorem isCompact_GP_gibbsSpecification_inter_measurePreserving [CompactSpace E] [T2Space E]
    {κ : Type*}
    (f : κ → (S → E) → S → E) (hf : ∀ k, Continuous (f k)) :
    IsCompact (GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) ∩
      {μ : ProbabilityMeasure (S → E) | ∀ k, MeasurePreserving (f k) μ μ}) := by
  refine (isCompact_GP_gibbsSpecification ν β).inter_right ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun k ↦ ProbabilityMeasure.isClosed_setOf_measurePreserving (hf k)

end Closed

/-! ### Restriction to a subgroup of periods

A potential periodic only under a subgroup `Q` of the period group `P` (an interaction with a
period cell) is a potential invariant under the action of `Q`, with the torus reductions and the
anchors of `P` whose periods lie in `Q`. -/

section RestrictPeriods

variable {P S : Type*} [AddGroup P] [AddAction P S] (Q : AddSubgroup P)

/-- A torus reduction for periods `G ≤ Q` is a torus reduction for the action of `Q`. -/
theorem IsTorusReduction.addSubgroupOf {G : AddSubgroup P} {Δ : Finset S} {π : S → S}
    (hπ : IsTorusReduction G Δ π) (hGQ : G ≤ Q) : IsTorusReduction (G.addSubgroupOf Q) Δ π where
  mapsTo := hπ.mapsTo
  eq_self := hπ.eq_self
  exists_vadd_eq i := by
    obtain ⟨g, hg, h⟩ := hπ.exists_vadd_eq i
    exact ⟨⟨g, hGQ hg⟩, AddSubgroup.mem_addSubgroupOf.2 hg, h⟩
  apply_vadd i g hg := hπ.apply_vadd i g (AddSubgroup.mem_addSubgroupOf.1 hg)
  eq_zero_of_vadd_eq g hg i h :=
    Subtype.ext (hπ.eq_zero_of_vadd_eq g (AddSubgroup.mem_addSubgroupOf.1 hg) i h)

/-- A `P`-equivariant anchor is equivariant for the action of every subgroup `Q`. -/
theorem IsEquivariantAnchor.addSubgroup {anchor : Finset S → S}
    (ha : IsEquivariantAnchor P anchor) : IsEquivariantAnchor Q anchor where
  mem := ha.mem
  map_vadd _ hB g := ha.map_vadd hB (g : P)

end RestrictPeriods

/-! ### Georgii Example (4.20)(2) in the weak topology -/

section PeriodicBoundaryWeak

variable {P S E : Type*} [Countable S] [MeasurableSpace E] [AddGroup P] [AddAction P S]
  [DecidableEq S] {Φ : Potential S E} [IsPotential Φ] [IsAbsolutelySummable Φ]
  {ι : Type*} {l : Filter ι} {G : ι → AddSubgroup P} {Δ : ι → Finset S} {π : ι → S → S}
  {anchor : Finset S → S} (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

omit [Countable S] [IsPotential Φ] in
/-- The periodic modification of a `Φ ∈ ℬ` invariant under the shifts of the action has
Hamiltonian bounds at most those of `Φ` (Georgii (4.20)(2), `normAt_periodicModification_le`). -/
theorem hamiltonianBound_periodicModification_le {G₀ : AddSubgroup P} {Δ₀ : Finset S}
    {π₀ : S → S} (hπ : IsTorusReduction G₀ Δ₀ π₀) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (Λ : Finset S) :
    (periodicModification Φ Δ₀ π₀ anchor).hamiltonianBound Λ ≤ Φ.hamiltonianBound Λ :=
  ENNReal.toReal_mono (sum_normAt_ne_top (Φ := Φ) Λ)
    (Finset.sum_le_sum fun i _ ↦ normAt_periodicModification_le hπ ha hΦ i)

/-- **The periodic-boundary net is locally dominated**: on the `Λ`-local events, once `Λ ⊆ Δᵢ`,
`ν_i γ^{Φ̃^{Δᵢ}}_{Δᵢ} ≤ e^{2|β|‖H^Φ_Λ‖} ν^S`, uniformly in the boundary laws `ν_i`. -/
theorem eventually_bindPM_periodicModification_le
    (hπ : ∀ i, IsTorusReduction (G i) (Δ i) (π i)) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (hΔ : Tendsto Δ l atTop)
    (νs : ι → ProbabilityMeasure (S → E)) (Λ : Finset S) :
    haveI := fun i ↦
      isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
    haveI := fun i ↦
      isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
    ∀ᶠ i in l, ∀ ⦃A : Set (S → E)⦄,
      MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A →
      (((gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).bindPM (Δ i) (νs i) :
            ProbabilityMeasure (S → E)) : Measure (S → E)) A ≤
        (Real.toNNReal (Real.exp (2 * |β| * Φ.hamiltonianBound Λ)) •
          Measure.infinitePi (fun _ : S ↦ ν)) A := by
  have := fun i ↦ isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  have := fun i ↦
    isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  filter_upwards [hΔ.eventually (eventually_ge_atTop Λ)] with i hi A hA
  refine (bindPM_gibbsSpecification_apply_le ν β hi (νs i) hA).trans ?_
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  exact mul_le_mul_of_nonneg_left (hamiltonianBound_periodicModification_le (hπ i) ha hΦ Λ)
    (by positivity)

variable [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E] [BorelSpace E]

/-- **Along a weakly convergent subnet the periodic-boundary net converges locally**: if the
periodic-boundary Gibbs distributions `ν_i γ^{Φ̃^{Δᵢ}}_{Δᵢ}` converge weakly to `μ`, they converge
to `μ` in the topology of local convergence, so the expectations of every bounded Borel local test
converge (`tendsto_integral_of_tendsto_withLocalConvergence`). -/
theorem tendsto_withLocalConvergence_periodicModification
    (hπ : ∀ i, IsTorusReduction (G i) (Δ i) (π i)) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (hΔ : Tendsto Δ l atTop)
    (νs : ι → ProbabilityMeasure (S → E)) {μ : ProbabilityMeasure (S → E)}
    (hμ : haveI := fun i ↦
        isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
      haveI := fun i ↦
        isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
      Tendsto (fun i ↦ (gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).bindPM (Δ i) (νs i)) l (𝓝 μ)) :
    haveI := fun i ↦
      isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
    haveI := fun i ↦
      isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
    Tendsto (fun i ↦ (WithSetwiseTopology.ofMeasure ((gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).bindPM (Δ i) (νs i)) :
          WithLocalConvergence S E)) l (𝓝 (WithSetwiseTopology.ofMeasure μ)) :=
  tendsto_withLocalConvergence_of_tendsto_of_eventually_le hμ _
    (eventually_bindPM_periodicModification_le ν β hπ ha hΦ hΔ νs)

/-- **Georgii Example (4.20)(2) in the weak topology, for a free action of a group of periods.**
Let `P` act on the sites, `(Gᵢ, Δᵢ, πᵢ)` be torus reductions for subgroups `Gᵢ ≤ P` acting freely
with boxes `Δᵢ ↑ S`, `anchor` be `P`-equivariant and `Φ ∈ ℬ` be invariant under the shifts of the
action. Every cluster point, in the weak topology of laws, of the periodic-boundary net
`i ↦ ν_i γ^{Φ̃^{Δᵢ}}_{Δᵢ}` is a Gibbs measure of `Φ`. The local form is
`mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift`. -/
theorem mem_GP_of_mapClusterPt_periodicModification_weak [l.NeBot]
    (hπ : ∀ i, IsTorusReduction (G i) (Δ i) (π i)) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (hΔ : Tendsto Δ l atTop)
    (νs : ι → ProbabilityMeasure (S → E)) {μ : ProbabilityMeasure (S → E)}
    (hcp : haveI := fun i ↦
        isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
      haveI := fun i ↦
        isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
      MapClusterPt μ l fun i ↦ (gibbsSpecificationOfAbsolutelySummable
          (Φ := periodicModification Φ (Δ i) (π i) anchor) ν β).bindPM (Δ i) (νs i)) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) := by
  have := fun i ↦ isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  have := fun i ↦
    isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ i) ha hΦ
  exact mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift ν β hπ ha hΦ hΔ νs
    (mapClusterPt_withLocalConvergence_of_mapClusterPt hcp _
      (eventually_bindPM_periodicModification_le ν β hπ ha hΦ hΔ νs))

end PeriodicBoundaryWeak

/-! ### Vanishing perturbations: `Φ + tΨ` as `t → 0` -/

section Perturbation

variable {S E : Type*} [Countable S] [MeasurableSpace E] {Φ Ψ : Potential S E} [IsPotential Φ]
  [IsAbsolutelySummable Φ] [IsPotential Ψ] [IsAbsolutelySummable Ψ]
  {ι : Type*} {l : Filter ι} (ν : Measure E) [IsProbabilityMeasure ν] (β : ℝ)

omit [Countable S] [IsPotential Φ] [IsPotential Ψ] in
/-- `‖H^{Φ + tΨ}_Λ‖ ≤ ‖H^Φ_Λ‖ + |t| ‖H^Ψ_Λ‖` for the Hamiltonian bounds of Georgii (2.14). -/
theorem hamiltonianBound_add_smul_le (t : ℝ) (Λ : Finset S) :
    (Φ + t • Ψ).hamiltonianBound Λ ≤ Φ.hamiltonianBound Λ + |t| * Ψ.hamiltonianBound Λ := by
  have hle : ∑ i ∈ Λ, (Φ + t • Ψ).normAt i ≤
      ∑ i ∈ Λ, Φ.normAt i + ‖t‖ₑ * ∑ i ∈ Λ, Ψ.normAt i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ (normAt_add_le Φ (t • Ψ) i).trans ?_
    rw [normAt_smul]
  have h1 := sum_normAt_ne_top (Φ := Φ) Λ
  have h2 := sum_normAt_ne_top (Φ := Ψ) Λ
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, ENNReal.mul_ne_top enorm_ne_top h2⟩)
    hle).trans_eq ?_
  rw [ENNReal.toReal_add h1 (ENNReal.mul_ne_top enorm_ne_top h2), ENNReal.toReal_mul,
    toReal_enorm, Real.norm_eq_abs]
  rfl

/-- **The Gibbs measures of `Φ + tΨ`, `|t| ≤ 1`, are dominated uniformly in `t`**: on the
`Λ`-local events by `e^{2|β|(‖H^Φ_Λ‖ + ‖H^Ψ_Λ‖)} ν^S`. -/
theorem apply_le_of_mem_GP_add_smul {t : ℝ} (ht : |t| ≤ 1) {μ : ProbabilityMeasure (S → E)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ + t • Ψ) ν β))
    (Λ : Finset S) {A : Set (S → E)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A) :
    (μ : Measure (S → E)) A ≤
      (Real.toNNReal (Real.exp (2 * |β| * (Φ.hamiltonianBound Λ + Ψ.hamiltonianBound Λ))) •
        Measure.infinitePi (fun _ : S ↦ ν)) A := by
  refine (apply_le_of_mem_GP_gibbsSpecification ν β hμ Λ hA).trans ?_
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  refine mul_le_mul_of_nonneg_left ((hamiltonianBound_add_smul_le t Λ).trans ?_) (by positivity)
  have hΨ : 0 ≤ Ψ.hamiltonianBound Λ := ENNReal.toReal_nonneg
  nlinarith [abs_nonneg t]

/-- `γ^{Φ + tᵢΨ} → γ^Φ` uniformly on local observables as `tᵢ → 0` (Georgii (4.19)). -/
theorem tendsto_dist_action_add_smul {ts : ι → ℝ} (hts : Tendsto ts l (𝓝 0)) (Λ : Finset S)
    ⦃f : lp (fun _ : S → E ↦ ℝ) ∞⦄ (hf : f ∈ localFunctions S E) :
    Tendsto (fun i ↦ dist
      ((gibbsSpecificationOfAbsolutelySummable (Φ := Φ + ts i • Ψ) ν β).action Λ f)
      ((gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β).action Λ f)) l (𝓝 0) := by
  refine tendsto_dist_action_gibbsSpecification_of_mem_localFunctions ν β
    (Φs := fun i ↦ Φ + ts i • Ψ) (D := fun i Λ ↦ |ts i| * Ψ.hamiltonianBound Λ)
    (fun i Λ η ↦ ?_) (fun Λ ↦ ?_) Λ hf
  · rw [hamiltonian_add, hamiltonian_smul, add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_hamiltonian_le Λ η) (abs_nonneg _)
  · simpa using (hts.abs).mul_const (Ψ.hamiltonianBound Λ)

/-- The Gibbs measures of `Φ + tᵢΨ` along `tᵢ → 0` are eventually locally dominated. -/
theorem eventually_apply_le_of_mem_GP_add_smul {ts : ι → ℝ} (hts : Tendsto ts l (𝓝 0))
    {νs : ι → ProbabilityMeasure (S → E)}
    (hνs : ∀ i, νs i ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ + ts i • Ψ) ν β))
    (Λ : Finset S) :
    ∀ᶠ i in l, ∀ ⦃A : Set (S → E)⦄,
      MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A →
      (νs i : Measure (S → E)) A ≤
        (Real.toNNReal (Real.exp (2 * |β| * (Φ.hamiltonianBound Λ + Ψ.hamiltonianBound Λ))) •
          Measure.infinitePi (fun _ : S ↦ ν)) A := by
  have h1 : ∀ᶠ i in l, |ts i| ≤ 1 := by
    have := hts.abs
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  filter_upwards [h1] with i hi A hA
  exact apply_le_of_mem_GP_add_smul ν β hi (hνs i) Λ hA

variable [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E] [BorelSpace E]

/-- **Weak limits of `(Φ + tΨ)`-Gibbs measures as `t → 0` converge locally**: if `tᵢ → 0`,
`νᵢ ∈ 𝒢(Φ + tᵢΨ)` and `νᵢ → μ` weakly, then `νᵢ → μ` in the topology of local convergence, so the
expectations of every bounded Borel local test converge. -/
theorem tendsto_withLocalConvergence_add_smul {ts : ι → ℝ} (hts : Tendsto ts l (𝓝 0))
    {νs : ι → ProbabilityMeasure (S → E)}
    (hνs : ∀ i, νs i ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ + ts i • Ψ) ν β))
    {μ : ProbabilityMeasure (S → E)} (hμ : Tendsto νs l (𝓝 μ)) :
    Tendsto (fun i ↦ (WithSetwiseTopology.ofMeasure (νs i) : WithLocalConvergence S E)) l
      (𝓝 (WithSetwiseTopology.ofMeasure μ)) :=
  tendsto_withLocalConvergence_of_tendsto_of_eventually_le hμ _
    (eventually_apply_le_of_mem_GP_add_smul ν β hts hνs)

/-- **The `t → 0` limit of `(Φ + tΨ)`-Gibbs measures is a `Φ`-Gibbs measure**: if `tᵢ → 0`,
`νᵢ ∈ 𝒢(Φ + tᵢΨ)` and `μ` is a weak cluster point of `(νᵢ)`, then `μ ∈ 𝒢(Φ)`. Both potentials are
absolutely summable with Borel terms; no continuity is assumed. -/
theorem mem_GP_of_mapClusterPt_add_smul {ts : ι → ℝ} (hts : Tendsto ts l (𝓝 0))
    {νs : ι → ProbabilityMeasure (S → E)}
    (hνs : ∀ i, νs i ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ + ts i • Ψ) ν β))
    {μ : ProbabilityMeasure (S → E)} (hcp : MapClusterPt μ l νs) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β) := by
  have hl : l.NeBot := (hcp.neBot.mono inf_le_right).of_map
  have hloc := mapClusterPt_withLocalConvergence_of_mapClusterPt hcp _
    (eventually_apply_le_of_mem_GP_add_smul ν β hts hνs)
  refine mem_GP_of_mapClusterPt (l := l ×ˢ (atTop : Filter (Finset S)))
    (isQuasilocal_gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β)
    (γs := fun p ↦ gibbsSpecificationOfAbsolutelySummable (Φ := Φ + ts p.1 • Ψ) ν β)
    (Λs := Prod.snd) (νs := fun p ↦ νs p.1) tendsto_snd
    (fun Λ f hf ↦ (tendsto_dist_action_add_smul ν β hts Λ hf).comp tendsto_fst) ?_
  have hfun : (fun p : ι × Finset S ↦ (WithSetwiseTopology.ofMeasure
      ((gibbsSpecificationOfAbsolutelySummable (Φ := Φ + ts p.1 • Ψ) ν β).bindPM p.2 (νs p.1)) :
        WithLocalConvergence S E)) =
      (fun i ↦ (WithSetwiseTopology.ofMeasure (νs i) : WithLocalConvergence S E)) ∘ Prod.fst := by
    funext p
    simp only [Function.comp_apply, (mem_GP_iff_forall_bindPM_eq (νs p.1)).1 (hνs p.1) p.2]
  rw [hfun, MapClusterPt, ← Filter.map_map, Filter.map_fst_prod]
  exact hloc

end Perturbation

end Potential

/-! ### Convexity of the Gibbs class -/

namespace MeasureTheory.GibbsMeasure

variable {S E : Type*} [MeasurableSpace E] (γ : Specification S E)

/-- **`𝒢(γ)` is convex** (Georgii (7.1)): a convex combination of Gibbs probability measures is
a Gibbs probability measure, `γ_Λ` being linear in the measure it binds. -/
theorem convex_G : Convex ℝ≥0∞ (G γ) := by
  intro μ hμ ν hν a b _ _ hab
  have := hμ.1
  have := hν.1
  have hprob : IsProbabilityMeasure (a • μ + b • ν) := ⟨by simp [hab]⟩
  refine ⟨hprob, Specification.isGibbsMeasure_iff_forall_bind_eq_of_prob.2 fun Λ ↦ ?_⟩
  have hf := γ.measurable_kernel_toMeasure Λ
  rw [Measure.bind_add _ _ _ hf, Measure.bind_smul _ _ hf.aemeasurable,
    Measure.bind_smul _ _ hf.aemeasurable,
    Specification.isGibbsMeasure_iff_forall_bind_eq_of_prob.1 hμ.2 Λ,
    Specification.isGibbsMeasure_iff_forall_bind_eq_of_prob.1 hν.2 Λ]

/-- **The Gibbs measures preserved by a family of measurable maps form a convex set**: the
periodic Gibbs class of a group of periods is convex. -/
theorem convex_G_inter_measurePreserving {κ : Type*} (f : κ → (S → E) → S → E)
    (hf : ∀ k, Measurable (f k)) :
    Convex ℝ≥0∞ (G γ ∩ {μ : Measure (S → E) | ∀ k, MeasurePreserving (f k) μ μ}) := by
  refine (convex_G γ).inter ?_
  intro μ hμ ν hν a b _ _ _ k
  refine ⟨hf k, ?_⟩
  rw [Measure.map_add _ _ (hf k), Measure.map_smul _ (hf k).aemeasurable,
    Measure.map_smul _ (hf k).aemeasurable, (hμ k).map_eq, (hν k).map_eq]

end MeasureTheory.GibbsMeasure
