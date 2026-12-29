/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonTorusLimit
public import GibbsMeasure.Potential.WeakGibbsLimits
public import GibbsMeasure.Topology.LocalConvergenceIntegral
public import GibbsMeasure.Specification.LocalContinuity
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Unitary

/-!
# Local Gibbs limits of the Wilson tori in the weak topology

YM4/LP Lemma `lem:lp-compactness` (`YM4/LP/YM4_LP.tex` L249–266, upstream `58f1e2e`) at the
generality of the carrier: a gauge group `G` that is pseudo-metrizable and second countable (a
compact one for the existence of limits), any continuous unitary representation `ρ`, any
probability prior `ν`, any real coupling `β`, any dimension `d + 1`, and the cubic tori
`(ℤ/2N)^{d+1}` with sides `N m → ∞`.

* `LatticeGauge.mem_wilsonGZero_of_mapClusterPt`: a cluster point, **in the weak topology of
  laws**, of the lifted Wilson laws `wilsonTorusLift` is a cluster point in the topology of local
  convergence, i.e. a torus-first state (`wilsonGZero`): the lifted laws are dominated on each
  finite set of bonds uniformly in the side (`eventually_wilsonTorusLift_le`). So the weak
  reading of YM3_I's `𝒢^tor` and of LP's weak limits is contained in `wilsonGZero`.
* `LatticeGauge.tendsto_integral_wilsonTorusLift`: along a weakly convergent sequence of lifted
  laws (a convergent subsequence, `N ∘ φ`), the expectations of every bounded Borel local test
  converge.
* `LatticeGauge.wilsonTorusLift_localGibbsLimits`: **LP Lemma `lem:lp-compactness`, first
  paragraph, on cofinal cubic tori**: over a compact group the lifted laws have weakly convergent
  subsequences; every weak cluster point is a Wilson DLR state, invariant under every lattice
  translation.
* `LatticeGauge.measurePreserving_of_mapClusterPt_of_continuous`: every continuous map preserving
  the laws eventually preserves every weak cluster point ("retains the lattice isometries that
  preserve the torus laws eventually").
* `LatticeGauge.isCompact_periodicWilsonGibbs`, `LatticeGauge.convex_periodicWilsonGibbs`: for a
  fixed group `Q` of periods the `Q`-invariant Wilson DLR class is weakly compact and convex.
* `LatticeGauge.mem_GP_wilsonPotential_add_of_mapClusterPt` (second paragraph of the lemma): the
  Wilson potential plus a `Q`-periodic interaction `Ψ ∈ ℬ` with Borel terms (LP: bounded Borel
  local terms with a uniformly finite range and finitely many term types per period cell), on the
  cubic tori compatible with `Q`: every weak cluster point of the periodic-boundary laws is a
  Gibbs measure of the perturbed potential, and along a weakly convergent subsequence the laws
  converge locally (`LatticeGauge.tendsto_withLocalConvergence_wilsonPotential_add`).
* `LatticeGauge.mem_GP_wilsonPotential_of_mapClusterPt_add_smul`: weak cluster points of DLR states
  of `Φ_W + tΨ` as `t → 0` are Wilson DLR states.

READING (Divergences row GIBBS-PERIODIC-LP): LP's tori are arbitrary period lattices `Γ_i` with
shortest period `→ ∞`; here the tori are the cubic ones, through the torus reductions of the cube
(`isTorusReduction_linkTorus`). The general theorems
(`Potential.mem_GP_of_mapClusterPt_periodicModification_weak`) take any torus reductions with
boxes exhausting the bonds; the identification of the Wilson law of a non-cubic torus with a
periodic-boundary law is not made here. The signed-permutation invariance of the cubic limits is
not derived here (the torus laws' invariance under the cubic group lifted to the bonds of
`ℤ^{d+1}` is owed).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Filter Topology TopologicalSpace Potential Matrix
open scoped ENNReal NNReal

namespace LatticeGauge

variable {G : Type*} {d : ℕ} [Group G] [MeasurableSpace G] {n' : Type*} [Fintype n']
  [DecidableEq n']

/-! ### Invariance passes to weak cluster points -/

/-- **A continuous map preserving the laws eventually preserves every weak cluster point.** -/
theorem measurePreserving_of_mapClusterPt_of_continuous {Ω ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [PseudoMetrizableSpace Ω] [BorelSpace Ω] {l : Filter ι}
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} (hcp : MapClusterPt μ l μs)
    {T : Ω → Ω} (hT : Continuous T)
    (hev : ∀ᶠ i in l, MeasurePreserving T (μs i : Measure Ω) (μs i)) :
    MeasurePreserving T (μ : Measure Ω) μ :=
  (ProbabilityMeasure.isClosed_setOf_measurePreserving hT).mem_of_mapClusterPt hcp hev

section Weak

variable [TopologicalSpace G] [PseudoMetrizableSpace G] [SecondCountableTopology G] [BorelSpace G]
  [MeasurableMul₂ G] [MeasurableInv G]

/-- **Weak cluster points of the lifted Wilson laws are torus-first states**: a cluster point in
the weak topology of laws of `m ↦ wilsonTorusLift ρ ν β d (N m)`, `N m → ∞`, is a cluster point in
the topology of local convergence (`wilsonGZero`), the lifted laws being dominated on each finite
set of bonds uniformly in the side. -/
theorem mem_wilsonGZero_of_mapClusterPt (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G}
    [IsProbabilityMeasure ν] (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (β : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμs : ∀ m, (μs m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      wilsonTorusLift ρ ν β d (N m))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hcp : MapClusterPt μ atTop μs) : μ ∈ wilsonGZero ρ ν β d N :=
  ⟨μs, hμs, mapClusterPt_withLocalConvergence_of_mapClusterPt hcp _ fun Λ ↦
    (eventually_wilsonTorusLift_le ρ hρ β d hN Λ).mono fun m hm A hA ↦ by
      rw [hμs m]
      exact hm hA⟩

/-- **The torus-first states are exactly the weak cluster points of the lifted Wilson laws**
(compact Hausdorff `G`): `wilsonGZero` is defined by cluster points for local convergence; weak
cluster points are local ones (`mem_wilsonGZero_of_mapClusterPt`, the laws being locally
dominated), and local cluster points are weak ones, local convergence being finer than weak
convergence over a compact metrizable state space (Georgii Remark (4.3)(3),
`MeasureTheory.GibbsMeasure.continuous_toMeasure_withLocalConvergence`). -/
theorem mem_wilsonGZero_iff_mapClusterPt [CompactSpace G] [T2Space G] (ρ : G →* unitaryGroup n' ℂ)
    {ν : Measure G} [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop)
    (μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμs : ∀ m, (μs m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      wilsonTorusLift ρ ν β d (N m))
    (μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :
    μ ∈ wilsonGZero ρ ν β d N ↔ MapClusterPt μ atTop μs := by
  refine ⟨fun h ↦ ?_, mem_wilsonGZero_of_mapClusterPt ρ hρ β hN μs hμs⟩
  obtain ⟨μs', hμs', hcp⟩ := h
  have he : μs' = μs := funext fun m ↦ Subtype.ext ((hμs' m).trans (hμs m).symm)
  subst he
  let := TopologicalSpace.metrizableSpaceMetric G
  exact hcp.continuousAt_comp (GibbsMeasure.continuous_toMeasure_withLocalConvergence
    (S := LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) (E := G)).continuousAt

/-- **Along a weakly convergent sequence of lifted Wilson laws the expectations of every bounded
Borel local test converge** (LP L262–263; for a convergent subsequence take the sides `N ∘ φ`). -/
theorem tendsto_integral_wilsonTorusLift (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G}
    [IsProbabilityMeasure ν] (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (β : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμs : ∀ m, (μs m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      wilsonTorusLift ρ ν β d (N m))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : Tendsto μs atTop (𝓝 μ)) (Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    {f : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℂ}
    (hfm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      G) (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun m ↦ ∫ x, f x ∂(μs m : Measure _)) atTop (𝓝 (∫ x, f x ∂(μ : Measure _))) :=
  tendsto_integral_of_tendsto_withLocalConvergence
    (tendsto_withLocalConvergence_of_tendsto_of_eventually_le hμ _ fun Λ' ↦
      (eventually_wilsonTorusLift_le ρ hρ β d hN Λ').mono fun m hm A hA ↦ by
        rw [hμs m]
        exact hm hA) Λ hfm hC

/-- **YM4/LP Lemma `lem:lp-compactness`, first paragraph, on cofinal cubic tori**
(`YM4/LP/YM4_LP.tex` L249–256): over a compact gauge group the periodically lifted Wilson laws of
the tori `(ℤ/2N_m)^{d+1}`, `N m → ∞`, have weakly convergent subsequences, and every weak cluster
point is a Wilson DLR state invariant under every lattice translation. -/
theorem wilsonTorusLift_localGibbsLimits [CompactSpace G] [T2Space G]
    (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    (β : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμs : ∀ m, (μs m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      wilsonTorusLift (ρ : G →* unitaryGroup n' ℂ) ν β d (N m)) :
    (∃ (μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ)) ∧
      ∀ μ, MapClusterPt μ atTop μs →
        μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
          (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∧
        ∀ v : Fin (d + 1) → ℤ, MeasurePreserving (linkShift v)
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ := by
  have hρ : ∀ i j, Measurable fun x ↦ ((ρ : G →* unitaryGroup n' ℂ) x : Matrix n' n' ℂ) i j :=
    fun i j ↦ ((continuous_subtype_val.comp ρ.continuous).matrix_elem i j).measurable
  refine ⟨?_, fun μ hcp ↦ ?_⟩
  · obtain ⟨μ, φ, hφ, h⟩ := CompactSpace.tendsto_subseq μs
    exact ⟨μ, φ, hφ, h⟩
  have hμ := mem_wilsonGZero_of_mapClusterPt (ρ : G →* unitaryGroup n' ℂ) hρ β hN μs hμs hcp
  exact ⟨wilsonGZero_subset_GP ρ ν β d hN hμ,
    measurePreserving_linkShift_of_mem_wilsonGZero (ρ : G →* unitaryGroup n' ℂ) hρ hμ⟩

/-- **YM4/LP Lemma `lem:lp-compactness`, first paragraph, for `SU(n)`** (LP's `G = SU(2)` is
`n = 2`): for every probability prior `μ` invariant under inversion (the Haar probability in the
source) and every real `β`, the lifted Wilson laws of the cubic tori `(ℤ/2N_m)^{d+1}`, `N m → ∞`,
at coupling `β / n` (the Wilson action `β ∑_p a_p`) have weakly convergent subsequences, and every
weak cluster point is a periodic Wilson Gibbs state (`periodicWilsonGibbsStates`), invariant under
every lattice translation. -/
theorem wilsonTorusLift_localGibbsLimits_specialUnitary {n : ℕ}
    (μ : Measure (Matrix.specialUnitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    [μ.IsInvInvariant] (β : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) →
      Matrix.specialUnitaryGroup (Fin n) ℂ))
    (hμs : ∀ m, (μs m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) →
      Matrix.specialUnitaryGroup (Fin n) ℂ)) =
        wilsonTorusLift Matrix.specialUnitaryGroup.toUnitary μ (β / n) d (N m)) :
    (∃ (μ' : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) →
        Matrix.specialUnitaryGroup (Fin n) ℂ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ')) ∧
      ∀ μ', MapClusterPt μ' atTop μs → μ' ∈ periodicWilsonGibbsStates (d + 1) μ β ∧
        ∀ v : Fin (d + 1) → ℤ, MeasurePreserving (linkShift v)
          (μ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) →
            Matrix.specialUnitaryGroup (Fin n) ℂ)) μ' := by
  have h := wilsonTorusLift_localGibbsLimits (specialUnitaryRep n) μ (β / n) hN μs hμs
  refine ⟨h.1, fun μ' hcp ↦ ?_⟩
  obtain ⟨hGP, hinv⟩ := h.2 μ' hcp
  exact ⟨⟨hGP, ⊤, inferInstance, fun v _ ↦ (hinv v).map_eq⟩, hinv⟩

/-! ### The periodic Wilson DLR class of a group of periods -/

/-- **For a fixed group `Q` of periods the `Q`-invariant Wilson DLR class is weakly compact**
(LP L256–257), over a compact gauge group. -/
theorem isCompact_periodicWilsonGibbs [CompactSpace G] [T2Space G]
    (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ)
    (Q : AddSubgroup (Fin (d + 1) → ℤ)) :
    IsCompact (GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) :=
  isCompact_GP_gibbsSpecification_inter_measurePreserving ν β
    (fun v : Q ↦ linkShift (v : Fin (d + 1) → ℤ))
    fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

end Weak

/-- **For a fixed group `Q` of periods the `Q`-invariant Wilson DLR class is convex**
(LP L256–257): convex combinations of `Q`-invariant Wilson DLR states are `Q`-invariant Wilson DLR
states. -/
theorem convex_periodicWilsonGibbs [TopologicalSpace G] (ρ : G →ₜ* unitaryGroup n' ℂ)
    [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G)
    [IsProbabilityMeasure ν] (β : ℝ) (Q : AddSubgroup (Fin (d + 1) → ℤ)) :
    Convex ℝ≥0∞ (MeasureTheory.GibbsMeasure.G (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ)) μ μ}) :=
  convex_G_inter_measurePreserving _ (fun v : Q ↦ linkShift (v : Fin (d + 1) → ℤ))
    fun v ↦ measurable_linkShift (v : Fin (d + 1) → ℤ)

/-! ### A periodic perturbation of the Wilson potential, and its removal -/

section Perturbed

variable [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- **The compatible cubic tori exist for every group of periods of finite index**: if the index
of `Q` divides the side `2(n + 1)` of the cube, the periods `2(n + 1) ℤ^{d+1}` of the cubic torus
lie in `Q`. -/
theorem piPeriods_intBoxLen_le {Q : AddSubgroup (Fin (d + 1) → ℤ)} [Q.FiniteIndex] {n : ℕ}
    (hQ : (Q.index : ℤ) ∣ intBoxLen n) :
    piPeriods (fun _ : Fin (d + 1) ↦ intBoxLen n) ≤ Q := by
  intro g hg
  obtain ⟨r, rfl⟩ := mem_piPeriods_const_iff.1 hg
  obtain ⟨c, hc⟩ := hQ
  rw [hc, mul_smul, natCast_zsmul]
  exact AddSubgroup.nsmul_index_mem Q _

omit [OpensMeasurableSpace G] [MeasurableMul₂ G] in
/-- **The Wilson potential plus a `Q`-periodic interaction is invariant under the shifts of
`Q`**: the Wilson potential is invariant under every lattice translation
(`map_actionShift_plaquettePotential`). -/
theorem map_actionShift_wilsonPotential_add (ρ : G →ₜ* unitaryGroup n' ℂ)
    {Q : AddSubgroup (Fin (d + 1) → ℤ)}
    {Ψ : Potential (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G}
    (hΨ : ∀ v ∈ Q, Potential.map (actionShift G v) Ψ = Ψ) (g : Q) :
    Potential.map (actionShift G g)
        (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ) =
      wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ := by
  have h1 : Potential.map (actionShift G g)
      (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) =
        wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ :=
    map_actionShift_plaquettePotential _ _ (g : Fin (d + 1) → ℤ)
  have h2 : Potential.map (actionShift G g) Ψ = Ψ := hΨ g g.2
  funext A η
  exact congrArg₂ (· + ·) (congrFun (congrFun h1 A) η) (congrFun (congrFun h2 A) η)

/-- The torus reductions of the cubes whose periods lie in `Q`, for the action of `Q`. -/
theorem isTorusReduction_linkTorus_addSubgroupOf (Q : AddSubgroup (Fin (d + 1) → ℤ)) {n : ℕ}
    (hQ : piPeriods (fun _ : Fin (d + 1) ↦ intBoxLen n) ≤ Q) :
    IsTorusReduction ((piPeriods fun _ : Fin (d + 1) ↦ intBoxLen n).addSubgroupOf Q)
      (linkBox (ι := Fin (d + 1)) (d + 1) n) (linkTorus (d + 1) n) :=
  (isTorusReduction_linkTorus (d + 1) n).addSubgroupOf Q hQ

/-- The periodic modification of `Φ_W + Ψ` over a cube whose periods lie in `Q` is a potential. -/
theorem isPotential_periodicModification_wilsonPotential_add (ρ : G →ₜ* unitaryGroup n' ℂ)
    {Q : AddSubgroup (Fin (d + 1) → ℤ)}
    {Ψ : Potential (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G} [IsPotential Ψ]
    [IsAbsolutelySummable Ψ] (hΨ : ∀ v ∈ Q, Potential.map (actionShift G v) Ψ = Ψ) {n : ℕ}
    (hQ : piPeriods (fun _ : Fin (d + 1) ↦ intBoxLen n) ≤ Q) :
    IsPotential (periodicModification
      (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ)
      (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor) :=
  isPotential_periodicModification_of_map_actionShift
    (isTorusReduction_linkTorus_addSubgroupOf Q hQ)
    ((isEquivariantAnchor_linkLexAnchor (d := d + 1) (ι := Fin (d + 1))).addSubgroup Q)
    (map_actionShift_wilsonPotential_add ρ hΨ)

omit [OpensMeasurableSpace G] [MeasurableMul₂ G] in
/-- The periodic modification of `Φ_W + Ψ` over a cube whose periods lie in `Q` is absolutely
summable. -/
theorem isAbsolutelySummable_periodicModification_wilsonPotential_add
    (ρ : G →ₜ* unitaryGroup n' ℂ) {Q : AddSubgroup (Fin (d + 1) → ℤ)}
    {Ψ : Potential (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G} [IsPotential Ψ]
    [IsAbsolutelySummable Ψ] (hΨ : ∀ v ∈ Q, Potential.map (actionShift G v) Ψ = Ψ) {n : ℕ}
    (hQ : piPeriods (fun _ : Fin (d + 1) ↦ intBoxLen n) ≤ Q) :
    IsAbsolutelySummable (periodicModification
      (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ)
      (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor) :=
  isAbsolutelySummable_periodicModification_of_map_actionShift
    (isTorusReduction_linkTorus_addSubgroupOf Q hQ)
    ((isEquivariantAnchor_linkLexAnchor (d := d + 1) (ι := Fin (d + 1))).addSubgroup Q)
    (map_actionShift_wilsonPotential_add ρ hΨ)

variable [PseudoMetrizableSpace G] [SecondCountableTopology G] [BorelSpace G]

/-- **YM4/LP Lemma `lem:lp-compactness`, second paragraph, on compatible cubic tori**
(`YM4/LP/YM4_LP.tex` L258–263): add to the Wilson potential a `Q`-periodic interaction `Ψ ∈ ℬ`
with Borel terms (LP's real periodic interaction of bounded Borel local terms with a uniformly
finite range and finitely many term types per period cell is one) and use the cubic tori
`(ℤ/2N_m)^{d+1}` whose periods lie in `Q` (`piPeriods_intBoxLen_le`). Every weak cluster point of
the periodic-boundary laws of `Φ_W + Ψ` on the cubes `Λ(N_m)` (the lifted torus laws, for every
boundary law `νs m`) is a Gibbs measure of `Φ_W + Ψ`. -/
theorem mem_GP_wilsonPotential_add_of_mapClusterPt (ρ : G →ₜ* unitaryGroup n' ℂ)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (Q : AddSubgroup (Fin (d + 1) → ℤ))
    (hNQ : ∀ m, piPeriods (fun _ : Fin (d + 1) ↦ intBoxLen (N m - 1)) ≤ Q)
    (Ψ : Potential (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G) [IsPotential Ψ]
    [IsAbsolutelySummable Ψ] (hΨ : ∀ v ∈ Q, Potential.map (actionShift G v) Ψ = Ψ)
    (νs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hcp : haveI := fun m ↦ isPotential_periodicModification_wilsonPotential_add ρ hΨ (hNQ m)
      haveI := fun m ↦
        isAbsolutelySummable_periodicModification_wilsonPotential_add ρ hΨ (hNQ m)
      MapClusterPt μ atTop fun m ↦ (gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification
          (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ)
          (linkBox (d + 1) (N m - 1)) (linkTorus (d + 1) (N m - 1)) linkLexAnchor) ν β).bindPM
        (linkBox (d + 1) (N m - 1)) (νs m)) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ) ν β) :=
  mem_GP_of_mapClusterPt_periodicModification_weak ν β
    (fun m ↦ isTorusReduction_linkTorus_addSubgroupOf Q (hNQ m))
    ((isEquivariantAnchor_linkLexAnchor (d := d + 1) (ι := Fin (d + 1))).addSubgroup Q)
    (map_actionShift_wilsonPotential_add ρ hΨ)
    (tendsto_linkBox_atTop.comp ((tendsto_sub_atTop_nat 1).comp hN)) νs hcp

/-- **Along a weakly convergent subsequence the perturbed periodic-boundary laws converge
locally** (LP L262–263, "expectations converge for every bounded Borel local test"). -/
theorem tendsto_withLocalConvergence_wilsonPotential_add (ρ : G →ₜ* unitaryGroup n' ℂ)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (Q : AddSubgroup (Fin (d + 1) → ℤ))
    (hNQ : ∀ m, piPeriods (fun _ : Fin (d + 1) ↦ intBoxLen (N m - 1)) ≤ Q)
    (Ψ : Potential (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G) [IsPotential Ψ]
    [IsAbsolutelySummable Ψ] (hΨ : ∀ v ∈ Q, Potential.map (actionShift G v) Ψ = Ψ)
    (νs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : haveI := fun m ↦ isPotential_periodicModification_wilsonPotential_add ρ hΨ (hNQ m)
      haveI := fun m ↦
        isAbsolutelySummable_periodicModification_wilsonPotential_add ρ hΨ (hNQ m)
      Tendsto (fun m ↦ (gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification
          (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ)
          (linkBox (d + 1) (N m - 1)) (linkTorus (d + 1) (N m - 1)) linkLexAnchor) ν β).bindPM
        (linkBox (d + 1) (N m - 1)) (νs m)) atTop (𝓝 μ)) :
    haveI := fun m ↦ isPotential_periodicModification_wilsonPotential_add ρ hΨ (hNQ m)
    haveI := fun m ↦ isAbsolutelySummable_periodicModification_wilsonPotential_add ρ hΨ (hNQ m)
    Tendsto (fun m ↦ (WithSetwiseTopology.ofMeasure ((gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification
          (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + Ψ)
          (linkBox (d + 1) (N m - 1)) (linkTorus (d + 1) (N m - 1)) linkLexAnchor) ν β).bindPM
        (linkBox (d + 1) (N m - 1)) (νs m)) :
          WithLocalConvergence (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G)) atTop
      (𝓝 (WithSetwiseTopology.ofMeasure μ)) :=
  tendsto_withLocalConvergence_periodicModification ν β
    (fun m ↦ isTorusReduction_linkTorus_addSubgroupOf Q (hNQ m))
    ((isEquivariantAnchor_linkLexAnchor (d := d + 1) (ι := Fin (d + 1))).addSubgroup Q)
    (map_actionShift_wilsonPotential_add ρ hΨ)
    (tendsto_linkBox_atTop.comp ((tendsto_sub_atTop_nat 1).comp hN)) νs hμ

/-- **YM4/LP Lemma `lem:lp-compactness`, last sentence** (`YM4/LP/YM4_LP.tex` L263–266): if the
interaction `Ψ ∈ ℬ` is multiplied by `tᵢ → 0`, every weak cluster point of DLR states of
`Φ_W + tᵢΨ` is a Wilson DLR state; along a weakly convergent subnet they converge locally
(`Potential.tendsto_withLocalConvergence_add_smul`). -/
theorem mem_GP_wilsonPotential_of_mapClusterPt_add_smul (ρ : G →ₜ* unitaryGroup n' ℂ)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ)
    (Ψ : Potential (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G) [IsPotential Ψ]
    [IsAbsolutelySummable Ψ] {ι : Type*} {l : Filter ι} {ts : ι → ℝ}
    (hts : Tendsto ts l (𝓝 0))
    {νs : ι → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hνs : ∀ i, νs i ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ + ts i • Ψ) ν β))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hcp : MapClusterPt μ l νs) :
    μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) :=
  mem_GP_of_mapClusterPt_add_smul ν β hts hνs hcp

end Perturbed

end LatticeGauge
