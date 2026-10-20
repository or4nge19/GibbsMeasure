/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Metric
public import GibbsMeasure.Mathlib.LinearAlgebra.UnitaryGroup
public import GibbsMeasure.Potential.OfLocal
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Matrix

/-!
# The Wilson potential and Dobrushin's condition at strong coupling

A lattice gauge field on a lattice `X` with unit steps `e : ι → X` (`ℤᵈ` with
`e = Pi.single · 1`, a torus `(ℤ/N)ᵈ`, …) is a spin system in the sense of Georgii: the sites are
the links `LatticeLink X ι`, the spin space is the gauge group `G`. A *plaquette energy*
`f : G → ℝ` gives the plaquette potential (`plaquettePotential e f`): the term of the plaquette
`p` is `f (U_p)`, the energy of its holonomy, read on the four boundary links of `p`
(`LatticePlaquette.links`); it is Georgii's potential `Potential.ofLocal`. Wilson's action is the
energy `n − re tr ρ(g)` of a continuous unitary representation `ρ : G →ₜ* U(n)`
(`wilsonEnergy`, `wilsonPotential`). The results are stated for a general energy `f`, bounded
and measurable (instances for `f : G →ᵇ ℝ`), and specialize to Wilson's.

The infinite-volume objects need no finiteness of `X`: each link lies on at most `2 (|ι| − 1)`
plaquettes (`LatticeLink.plaquette`, `tsum_indicator_mem_links_le`), so a bounded measurable
energy gives a potential (`isPotential_plaquettePotential`) which is absolutely summable
(`isAbsolutelySummable_plaquettePotential`, Georgii (2.11)), and the Gibbsian specification
`gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β` over any single-link
probability prior `μ` exists with no further hypothesis. On `ℤᵈ` it is the infinite-volume
lattice gauge specification; its Hamiltonian in a finite set `Λ` of links is the action of the
plaquettes touching `Λ` (`hamiltonian_plaquettePotential`).

## Strong coupling

A plaquette meets at most `3` links besides a given one, so Georgii's interaction strength (8.8)
at a link is at most `3 · 2 (|ι| − 1) · D` for an energy oscillating by at most `D`
(`interactionStrength_plaquettePotential_le`), and two links on no common plaquette do not
interact (`interdep_plaquettePotential_eq_zero`): the interdependence matrix lives on the edges of
the plaquette graph (`plaquetteGraph`), which on `ℤⁱ` moves the base site of a link by at most one
in every coordinate (`sup_natAbs_site_sub_le_edist`). Georgii's Proposition (8.8) then gives
**Dobrushin's condition** whenever `3 (|ι| − 1) D |β| < 1`
(`isDobrushin_plaquettePotential`), with row sums of the interdependence matrix at most
`3 (|ι| − 1) D |β|` (`tsum_interdep_plaquettePotential_le`). For Wilson's energy `D = 2n`
(`abs_wilsonEnergy_sub_le`): Dobrushin's condition holds for `6 n (d − 1) |β| < 1` in `d`
dimensions (`isDobrushin_wilsonPotential`), for any probability prior and any real `β`.

The uniqueness, invariance and clustering of the infinite-volume Gibbs measure that follow are in
`GibbsMeasure.Model.LatticeGauge.WilsonUniqueness`.
-/

@[expose] public section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix
open scoped BoundedContinuousFunction ENNReal

noncomputable section

namespace LatticeGauge

variable {X ι G : Type*}

/-! ### Counting the plaquettes through a link -/

section Count

variable [AddGroup X] [LinearOrder ι] [Fintype ι] [DecidableEq X] (e : ι → X)

/-- **Each link lies on at most `2 (|ι| − 1)` plaquettes**, in the form in which the count enters
sums over plaquettes: an `ℝ≥0∞`-sum over the plaquettes through `l` of terms at most `M` is at most
`2 (|ι| − 1) M`. -/
theorem tsum_indicator_mem_links_le (l : LatticeLink X ι) {F : LatticePlaquette X ι → ℝ≥0∞}
    {M : ℝ≥0∞} (hF : ∀ p, l ∈ p.links e → F p ≤ M) :
    ∑' p, {p | l ∈ p.links e}.indicator F p ≤ ((2 * (Fintype.card ι - 1) : ℕ) : ℝ≥0∞) * M := by
  set g := fun q : {ν // ν ≠ l.dir} × Bool ↦ l.plaquette e q.1 q.2
  calc ∑' p, {p | l ∈ p.links e}.indicator F p
      ≤ ∑' p, (Set.range g).indicator (fun _ ↦ M) p := by
        refine ENNReal.tsum_le_tsum fun p ↦ ?_
        by_cases hp : l ∈ p.links e
        · rw [Set.indicator_of_mem (show p ∈ {p | l ∈ p.links e} from hp),
            Set.indicator_of_mem (LatticeLink.setOf_mem_links_subset_range e l hp)]
          exact hF p hp
        · rw [Set.indicator_of_notMem (show p ∉ {p | l ∈ p.links e} from hp)]
          exact bot_le
    _ = ∑' _ : Set.range g, M := (tsum_subtype _ _).symm
    _ ≤ ∑' _ : {ν // ν ≠ l.dir} × Bool, M :=
        ENNReal.tsum_le_tsum_comp_of_surjective Set.rangeFactorization_surjective _
    _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_bool]
        congr 1
        push_cast
        simp [mul_comm]

end Count

/-! ### The plaquette potential -/

section Potential

variable [AddGroup X] [LinearOrder ι] [DecidableEq X] [Group G] [MeasurableSpace G]

variable (e : ι → X)

/-- **The plaquette potential** of a plaquette energy `f : G → ℝ`: the term of the plaquette `p`
is `f (U_p)`, the energy of its holonomy, read on the boundary links of `p`; the term of a set of
links is the sum over the plaquettes with that boundary (Georgii's `Potential.ofLocal`). Wilson's
action is `f = n − re tr ρ` (`wilsonPotential`). -/
def plaquettePotential (f : G → ℝ) : Potential (LatticeLink X ι) G :=
  ofLocal (LatticePlaquette.links e) fun p U ↦ f (plaquetteHolonomy e U p)

/-- Only finitely many plaquettes have a given boundary. -/
theorem finite_preimage_links [Finite ι] (A : Finset (LatticeLink X ι)) :
    (LatticePlaquette.links e ⁻¹' {A}).Finite := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
  · convert Set.finite_empty
    ext p
    simpa using (p.links_nonempty e).ne_empty
  · refine (LatticeLink.finite_setOf_mem_links e l).subset fun p hp ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
    change l ∈ p.links e
    rwa [hp]

/-- The holonomy of a plaquette is measurable for the σ-algebra of its boundary links. -/
theorem measurable_plaquetteHolonomy_links [MeasurableMul₂ G] [MeasurableInv G]
    (p : LatticePlaquette X ι) :
    Measurable[cylinderEvents (X := fun _ : LatticeLink X ι ↦ G) (p.links e : Set _)]
      fun U ↦ plaquetteHolonomy e U p := by
  have h (l : LatticeLink X ι) (hl : l ∈ p.links e) :
      Measurable[cylinderEvents (X := fun _ : LatticeLink X ι ↦ G) (p.links e : Set _)]
        fun U : LatticeLink X ι → G ↦ U l :=
    measurable_cylinderEvent_apply (Finset.mem_coe.2 hl)
  exact (((h _ (by simp [LatticePlaquette.links])).mul (h _ (by simp [LatticePlaquette.links]))).mul
    (h _ (by simp [LatticePlaquette.links])).inv).mul (h _ (by simp [LatticePlaquette.links])).inv

/-- **Georgii (2.2)(i)**: a measurable plaquette energy gives a potential. -/
theorem isPotential_plaquettePotential [Finite ι] [MeasurableMul₂ G] [MeasurableInv G]
    {f : G → ℝ} (hf : Measurable f) : IsPotential (plaquettePotential e f) :=
  isPotential_ofLocal (finite_preimage_links e) fun p ↦
    hf.comp (measurable_plaquetteHolonomy_links e p)

/-- **Georgii (2.11)**: a bounded plaquette energy gives an absolutely summable potential. -/
theorem isAbsolutelySummable_plaquettePotential [Finite ι] {f : G → ℝ} {C : ℝ}
    (hC : ∀ g, |f g| ≤ C) : IsAbsolutelySummable (plaquettePotential e f) :=
  isAbsolutelySummable_ofLocal (LatticeLink.finite_setOf_mem_links e) fun _ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| iSup_le fun _ ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hC _)

instance [Finite ι] [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (f : G →ᵇ ℝ) : IsPotential (plaquettePotential e f) :=
  isPotential_plaquettePotential e f.continuous.measurable

instance [Finite ι] [TopologicalSpace G] (f : G →ᵇ ℝ) :
    IsAbsolutelySummable (plaquettePotential e f) :=
  isAbsolutelySummable_plaquettePotential e fun g ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm g

/-- **The plaquette graph** of the links: two distinct links are adjacent when some plaquette has
both on its boundary. Dobrushin's interdependence of the plaquette specification lives on its
edges (`interdep_plaquettePotential_eq_zero_of_not_adj`). -/
def plaquetteGraph : SimpleGraph (LatticeLink X ι) :=
  .fromRel fun l l' ↦ ∃ p : LatticePlaquette X ι, l ∈ p.links e ∧ l' ∈ p.links e

theorem plaquetteGraph_adj {l l' : LatticeLink X ι} :
    (plaquetteGraph e).Adj l l' ↔
      l ≠ l' ∧ ∃ p : LatticePlaquette X ι, l ∈ p.links e ∧ l' ∈ p.links e := by
  rw [plaquetteGraph, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.elim id fun ⟨p, h₁, h₂⟩ ↦ ⟨p, h₂, h₁⟩, Or.inl⟩

omit [AddGroup X] [DecidableEq X] in
/-- On `ℤⁱ` two links on a common plaquette have base sites at most one apart in every
coordinate. -/
theorem natAbs_site_sub_le_one_of_adj [Fintype ι] {l l' : LatticeLink (ι → ℤ) ι}
    (h : (plaquetteGraph fun i ↦ Pi.single i (1 : ℤ)).Adj l l') (κ : ι) :
    (l.site κ - l'.site κ).natAbs ≤ 1 := by
  obtain ⟨-, p, hl, hl'⟩ := (plaquetteGraph_adj _).1 h
  have hb : ∀ m ∈ p.links fun i ↦ Pi.single i (1 : ℤ),
      p.site κ ≤ m.site κ ∧ m.site κ ≤ p.site κ + 1 := by
    intro m hm
    rcases LatticePlaquette.mem_links.1 hm with rfl | rfl | rfl | rfl <;>
      simp only [Pi.add_apply, Pi.single_apply] <;> (try split_ifs) <;> omega
  have h₁ := hb l hl
  have h₂ := hb l' hl'
  omega

omit [AddGroup X] [DecidableEq X] in
/-- **The plaquette graph of `ℤⁱ` dominates the coordinate distance of the base sites**:
`max_κ |x_κ − y_κ| ≤ d(l, l')` for links based at `x` and `y`, each step of the graph moving the
base site by at most one in every coordinate. -/
theorem sup_natAbs_site_sub_le_edist [Fintype ι] (l l' : LatticeLink (ι → ℤ) ι) :
    ((Finset.univ.sup fun κ ↦ (l.site κ - l'.site κ).natAbs : ℕ) : ℕ∞) ≤
      (plaquetteGraph fun i ↦ Pi.single i (1 : ℤ)).edist l l' := by
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  · obtain ⟨κ, -, hκ⟩ := Finset.exists_mem_eq_sup _ hne fun κ ↦ (l.site κ - l'.site κ).natAbs
    rw [hκ]
    exact SimpleGraph.natAbs_sub_le_edist (F := fun m : LatticeLink (ι → ℤ) ι ↦ m.site κ)
      (fun _ _ huv ↦ natAbs_site_sub_le_one_of_adj huv κ) l l'

/-- **Georgii (2.3) for the plaquette potential**: the Hamiltonian in a finite set `Λ` of links is
the action of the plaquettes whose boundary meets `Λ`. -/
theorem hamiltonian_plaquettePotential [Finite ι] (f : G → ℝ) (Λ : Finset (LatticeLink X ι))
    (U : LatticeLink X ι → G) :
    (plaquettePotential e f).hamiltonian Λ U
      = ∑ᶠ p ∈ {p : LatticePlaquette X ι | ¬ Disjoint (p.links e) Λ},
          f (plaquetteHolonomy e U p) :=
  hamiltonian_ofLocal (LatticeLink.finite_setOf_mem_links e) Λ U

end Potential

/-! ### Georgii (8.8) for the plaquette potential -/

section Dobrushin

variable [AddGroup X] [LinearOrder ι] [DecidableEq X] [Group G] [MeasurableSpace G]

variable (e : ι → X)

/-- **Links on no common plaquette do not interact**: Georgii's pair strength
`∑_{A ⊇ {l, l'}} δ(Φ_A)` of the plaquette potential vanishes. -/
theorem pairStrength_plaquettePotential_eq_zero [Finite ι] (f : G → ℝ)
    {l l' : LatticeLink X ι} (h : ∀ p : LatticePlaquette X ι, l ∈ p.links e → l' ∉ p.links e) :
    Dobrushin.pairStrength (plaquettePotential e f) l l' = 0 :=
  Dobrushin.pairStrength_ofLocal_eq_zero (LatticeLink.finite_setOf_mem_links e) h

/-- **Georgii's interaction strength (8.8) of the plaquette potential**: for an energy oscillating
by at most `D`, `∑_{A ∋ l} (|A| − 1) δ(Φ_A) ≤ 3 · 2 (|ι| − 1) · D` — at most `2 (|ι| − 1)`
plaquettes through `l`, each with at most `3` further links. -/
theorem interactionStrength_plaquettePotential_le [Fintype ι] {f : G → ℝ} {D : ℝ}
    (hD : ∀ g h, |f g - f h| ≤ D) (l : LatticeLink X ι) :
    Dobrushin.interactionStrength (plaquettePotential e f) l
      ≤ ENNReal.ofReal (6 * (Fintype.card ι - 1 : ℕ) * D) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 1 1)
  refine (Dobrushin.interactionStrength_ofLocal_le (LatticeLink.finite_setOf_mem_links e)
    l).trans ?_
  refine (tsum_indicator_mem_links_le e l (M := 3 * ENNReal.ofReal D) fun p _ ↦ ?_).trans_eq ?_
  · gcongr
    · have h4 := p.card_links_le e
      exact_mod_cast (by omega : (p.links e).card - 1 ≤ 3)
    · exact Dobrushin.osc_le fun _ _ ↦ ENNReal.ofReal_le_ofReal (hD _ _)
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    push_cast
    ring

variable [Countable X] (μ : Measure G) [IsProbabilityMeasure μ]

/-- **Dobrushin's interdependence vanishes off the plaquettes**: if no plaquette contains both
`l` and `l'`, the single-link conditional law at `l` does not depend on the field at `l'`. -/
theorem interdep_plaquettePotential_eq_zero [Finite ι] {f : G → ℝ}
    [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)]
    (β : ℝ) {l l' : LatticeLink X ι}
    (h : ∀ p : LatticePlaquette X ι, l ∈ p.links e → l' ∉ p.links e) :
    Dobrushin.interdep
      (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β) l l' = 0 := by
  refine le_antisymm ((Dobrushin.interdep_gibbsSpecification_le μ β l l').trans ?_) bot_le
  rw [pairStrength_plaquettePotential_eq_zero e f h, mul_zero, ENNReal.zero_div]

/-- Distinct links not adjacent in the plaquette graph do not interact. -/
theorem interdep_plaquettePotential_eq_zero_of_not_adj [Finite ι] {f : G → ℝ}
    [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)]
    (β : ℝ) {l l' : LatticeLink X ι} (hne : l ≠ l') (h : ¬ (plaquetteGraph e).Adj l l') :
    Dobrushin.interdep
      (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β) l l' = 0 :=
  interdep_plaquettePotential_eq_zero e μ β fun p hl hl' ↦
    h ((plaquetteGraph_adj e).2 ⟨hne, p, hl, hl'⟩)

/-- **The row sums of Dobrushin's matrix** (Georgii (8.8)): for an energy oscillating by at most
`D`, `∑_{l'} C(l, l') ≤ 3 (|ι| − 1) D |β|`. -/
theorem tsum_interdep_plaquettePotential_le [Fintype ι] {f : G → ℝ}
    [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)]
    {D : ℝ} (hD : ∀ g h, |f g - f h| ≤ D) (β : ℝ) (l : LatticeLink X ι) :
    ∑' l', Dobrushin.interdep
      (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β) l l'
      ≤ ENNReal.ofReal (3 * (Fintype.card ι - 1 : ℕ) * D * |β|) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 1 1)
  refine (Dobrushin.tsum_interdep_gibbsSpecification_le μ β l).trans ?_
  calc ENNReal.ofReal |β| * Dobrushin.interactionStrength (plaquettePotential e f) l / 2
      ≤ ENNReal.ofReal |β| * ENNReal.ofReal (6 * (Fintype.card ι - 1 : ℕ) * D) / 2 := by
        gcongr
        exact interactionStrength_plaquettePotential_le e hD l
    _ = ENNReal.ofReal (3 * (Fintype.card ι - 1 : ℕ) * D * |β|) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg β), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_div_of_pos two_pos]
        congr 1
        ring

/-- **Dobrushin's condition for the plaquette potential at strong coupling** (Georgii (8.8)): if
the plaquette energy oscillates by at most `D` and `3 (|ι| − 1) D |β| < 1`, the Gibbsian
specification satisfies Dobrushin's condition (8.6), for every probability prior `μ`. -/
theorem isDobrushin_plaquettePotential [Fintype ι] {f : G → ℝ}
    [IsPotential (plaquettePotential e f)] [IsAbsolutelySummable (plaquettePotential e f)]
    {D : ℝ} (hD : ∀ g h, |f g - f h| ≤ D) {β : ℝ}
    (hβ : 3 * (Fintype.card ι - 1 : ℕ) * D * |β| < 1) :
    Dobrushin.IsDobrushin
      (gibbsSpecificationOfAbsolutelySummable (Φ := plaquettePotential e f) μ β) :=
  ⟨isQuasilocal_gibbsSpecificationOfAbsolutelySummable μ β, _, ENNReal.ofReal_lt_one.2 hβ,
    tsum_interdep_plaquettePotential_le e μ hD β⟩

end Dobrushin

/-! ### Wilson's plaquette energy -/

section Wilson

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group G] [TopologicalSpace G]

/-- **Wilson's plaquette energy** `n − re tr ρ(g)` of a continuous unitary representation
`ρ : G →ₜ* U(n)`, a bounded continuous function: `|re tr ρ(g)| ≤ n` for unitary `ρ(g)`. It
vanishes at `g = 1` and is a class function invariant under inversion. -/
def wilsonEnergy (ρ : G →ₜ* unitaryGroup n 𝕜) : G →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun g ↦ (Fintype.card n : ℝ) - RCLike.re (trace (ρ g : Matrix n n 𝕜)))
    (continuous_const.sub (RCLike.continuous_re.comp
      (continuous_subtype_val.comp ρ.continuous).matrix_trace)) (2 * Fintype.card n) fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]

theorem wilsonEnergy_apply (ρ : G →ₜ* unitaryGroup n 𝕜) (g : G) :
    wilsonEnergy ρ g = (Fintype.card n : ℝ) - RCLike.re (trace (ρ g : Matrix n n 𝕜)) :=
  rfl

/-- Wilson's energy oscillates by at most `2n`. -/
theorem abs_wilsonEnergy_sub_le (ρ : G →ₜ* unitaryGroup n 𝕜) (g h : G) :
    |wilsonEnergy ρ g - wilsonEnergy ρ h| ≤ 2 * Fintype.card n := by
  have hg := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
  have hh := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ h))
  rw [wilsonEnergy_apply, wilsonEnergy_apply, abs_le]
  constructor <;> linarith [hg.1, hg.2, hh.1, hh.2]

/-- Wilson's energy is invariant under inversion: `tr ρ(g⁻¹) = conj (tr ρ(g))`. -/
theorem wilsonEnergy_inv (ρ : G →ₜ* unitaryGroup n 𝕜) (g : G) :
    wilsonEnergy ρ g⁻¹ = wilsonEnergy ρ g := by
  rw [wilsonEnergy_apply, wilsonEnergy_apply, map_inv, UnitaryGroup.trace_inv, RCLike.star_def,
    RCLike.conj_re]

/-- Wilson's energy is a class function. -/
theorem wilsonEnergy_mul_mul_inv (ρ : G →ₜ* unitaryGroup n 𝕜) (c g : G) :
    wilsonEnergy ρ (c * g * c⁻¹) = wilsonEnergy ρ g := by
  rw [wilsonEnergy_apply, wilsonEnergy_apply, map_mul, map_mul, map_inv,
    UnitaryGroup.trace_mul_mul_inv]

variable [AddGroup X] [LinearOrder ι] [DecidableEq X] [MeasurableSpace G]

/-- **The Wilson potential** of a continuous unitary representation `ρ : G →ₜ* U(n)`: the
plaquette potential of Wilson's energy, `Φ_p(U) = n − re tr ρ(U_p)`. -/
abbrev wilsonPotential (e : ι → X) (ρ : G →ₜ* unitaryGroup n 𝕜) : Potential (LatticeLink X ι) G :=
  plaquettePotential e (wilsonEnergy ρ)

variable [Countable X] [Fintype ι] [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (e : ι → X) (μ : Measure G) [IsProbabilityMeasure μ]

/-- **The row sums of Dobrushin's matrix for Wilson's action**: `∑_{l'} C(l, l') ≤ 6n(d − 1)|β|`
in `d = |ι|` dimensions. -/
theorem tsum_interdep_wilsonPotential_le (ρ : G →ₜ* unitaryGroup n 𝕜) (β : ℝ)
    (l : LatticeLink X ι) :
    ∑' l', Dobrushin.interdep
      (gibbsSpecificationOfAbsolutelySummable (Φ := wilsonPotential e ρ) μ β) l l'
      ≤ ENNReal.ofReal (6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β|) :=
  (tsum_interdep_plaquettePotential_le e μ (abs_wilsonEnergy_sub_le ρ) β l).trans_eq
    (congrArg ENNReal.ofReal (by ring))

/-- **Dobrushin's condition for Wilson's lattice gauge theory at strong coupling**: in
`d = |ι|` dimensions, `6 n (d − 1) |β| < 1` implies Dobrushin's condition (Georgii (8.6)) for the
Wilson specification on the links of `X`, for any continuous unitary representation of dimension
`n`, any probability prior `μ` and any real `β`. -/
theorem isDobrushin_wilsonPotential (ρ : G →ₜ* unitaryGroup n 𝕜) {β : ℝ}
    (hβ : 6 * Fintype.card n * (Fintype.card ι - 1 : ℕ) * |β| < 1) :
    Dobrushin.IsDobrushin
      (gibbsSpecificationOfAbsolutelySummable (Φ := wilsonPotential e ρ) μ β) :=
  isDobrushin_plaquettePotential e μ (abs_wilsonEnergy_sub_le ρ) (by linarith)

end Wilson

end LatticeGauge
