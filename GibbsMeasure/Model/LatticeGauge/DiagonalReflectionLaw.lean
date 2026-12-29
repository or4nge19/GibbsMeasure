/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DiagonalReflectionPositivity
public import GibbsMeasure.Model.LatticeGauge.WilsonMeasure
public import GibbsMeasure.Specification.RandomField.ReflectionPositivity
public import GibbsMeasure.Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The Wilson law of a split torus at a diagonal mirror

YM4/LP Proposition `prop:lp-finite-rp` (`YM4/LP/YM4_LP.tex` L363–373, upstream `58f1e2e`) at a
diagonal cut, for the normalised Wilson law of the torus `ℤᵈ ⧸ Γ` (`wilsonMeasure` of the action
`β (n − Re tr ρ)` on all plaquettes, over the product of a probability prior `ν` on the links),
`Γ` split along `e_τ − e_σ` with period `m` (`LatticeGauge.AdaptedTorus`), `Θ U = U ∘ diagLinkRefl`
the reflection across `x_τ − x_σ = k`:

* `LatticeGauge.measurePreserving_comp_diagLinkRefl_wilsonMeasure`: **reflection invariance** of
  the law of every plaquette action invariant under inversion: `Θ` permutes the link variables
  without inverting any and the plaquettes among themselves, the holonomy of a reflected plaquette
  being that of the mirror plaquette or its inverse.
* `LatticeGauge.isReflectionPositive_wilsonMeasure_diagLinkRefl`: **reflection positivity** of the
  normalised Wilson law (`β ≥ 0`, `m > 1`, unitary `ρ`) on the bounded complex Borel observables
  of the closed positive half (`RandomField.IsReflectionPositive`), from the Osterwalder–Seiler
  bound `integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_nonneg`;
  `…_neg`: on the closed negative half (LP "either closed half").
* `LatticeGauge.measurePreserving_comp_diagLinkRefl_tilted`,
  `LatticeGauge.isReflectionPositive_tilted_wilsonMeasure_diagLinkRefl`(`_neg`): **the law with
  the additional density `e^{E + θE}`** (Mathlib's exponential tilting `Measure.tilted`), `E` a
  bounded real function measurable for the links of the closed positive half, is again reflection
  invariant and reflection positive on either closed half (LP L371–373, by
  `RandomField.IsReflectionPositive.tilted` and `MeasurePreserving.tilted`).

Generality: any group `G`, any unitary representation `ρ` over `ℂ`, any probability prior `ν`, any
`d` and any split torus. LP's `G = SU(2)` with Haar measure and `d = 4`, and its coupling
`β a_p = (β/2)(2 − Re tr U_p)`, are the case `n = 2` at coupling `β/2`. LP's diagonal hypotheses
`z ≥ 3` and tangential periods of length `> 2` (L355–358) are not needed for these two
properties (they serve the chessboard geometry, L357–361): the carrier's split torus needs only
`m > 1`, and `m = 1` is a counterexample
(`exists_re_integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_neg`). The normals here are
`e_τ − e_σ`; the normals `e_τ + e_σ` (LP's other six diagonal orientations) are their images under
a coordinate sign change, which is not carried out here (Divergences GIBBS-PERIODIC-LP).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set
open scoped ComplexOrder ComplexConjugate

namespace RandomField

variable {S E : Type*} [MeasurableSpace E]

/-- **Reflection positivity on the pulled-back half**: if the law `μ` is invariant under the
reflection `F ↦ F ∘ e` of the coordinates, reflection positivity on the half `P` gives it on
`e ⁻¹' P` (the other closed half when `e` exchanges the two). -/
theorem IsReflectionPositive.preimage {μ : Measure (S → E)} (e : S ≃ S)
    (hμ : MeasurePreserving (fun F : S → E ↦ F ∘ e) μ μ) {P : Set S}
    (h : IsReflectionPositive μ (fun F ↦ F ∘ e) P) :
    IsReflectionPositive μ (fun F ↦ F ∘ e) (e ⁻¹' P) :=
  h.conj (τ := ⟨e.symm, fun _ ↦ MeasurableEquiv.refl E⟩) hμ
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _) (fun _ ↦ rfl)
    fun i hi ↦ by simpa using hi

end RandomField

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {k : ℤ} {m : ℕ}
  {G n : Type*} [Group G] [Fintype n] [DecidableEq n]

/-! ### Reflection invariance -/

section Invariance

variable {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}

/-- The diagonal reflection of the links is an involution. -/
theorem diagLinkRefl_diagLinkRefl (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    diagLinkRefl τ σ k hswap (diagLinkRefl τ σ k hswap l) = l := by
  rw [diagLinkRefl_apply, diagLinkRefl_apply, diagRefl_diagRefl, Equiv.swap_apply_self]

/-- **An inversion-invariant plaquette function sees the mirror plaquette**: its value at the
reflected plaquette is its value on `U ∘ diagLinkRefl` at the plaquette (the holonomy is the
mirror holonomy or its inverse). -/
theorem apply_plaquetteHolonomy_diagPlaquetteRefl (φ : G → ℝ) (hφ : ∀ g, φ g⁻¹ = φ g)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)
    (p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    φ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U
      (diagPlaquetteRefl τ σ k hswap p)) =
      φ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (U ∘ diagLinkRefl τ σ k hswap) p) := by
  obtain ⟨x, μ, ν, h⟩ := p
  rw [diagPlaquetteRefl_apply]
  simp only [plaquetteHolonomy]
  rw [squareHolonomy_comp_diagLinkRefl]
  rcases lt_or_gt_of_ne ((Equiv.swap τ σ).injective.ne h.ne) with h' | h'
  · rw [min_eq_left h'.le, max_eq_right h'.le]
  · rw [min_eq_right h'.le, max_eq_left h'.le, squareHolonomy_swap, hφ]

/-- **The plaquette action is invariant under the diagonal reflection**, for every plaquette
function invariant under inversion. -/
theorem sum_apply_plaquetteHolonomy_comp_diagLinkRefl [Fintype ((Fin d → ℤ) ⧸ Γ)] (φ : G → ℝ)
    (hφ : ∀ g, φ g⁻¹ = φ g) (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
        φ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1))
          (U ∘ diagLinkRefl τ σ k hswap) p) =
      ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
        φ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U p) := by
  rw [← Equiv.sum_comp (diagPlaquetteRefl τ σ k hswap)
    (fun p ↦ φ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U p))]
  exact Finset.sum_congr rfl fun p _ ↦ (apply_plaquetteHolonomy_diagPlaquetteRefl φ hφ U p).symm

variable [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G]

omit [Group G] in
/-- The diagonal reflection permutes the link variables: it preserves every product law. -/
theorem measurePreserving_comp_diagLinkRefl_pi (ν : Measure G) [SigmaFinite ν] :
    MeasurePreserving (fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
      U ∘ diagLinkRefl τ σ k hswap) (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
  measurePreserving_arrowCongr' (fun _ ↦ ν) (fun _ ↦ ν) (diagLinkRefl τ σ k hswap).symm
    (MeasurableEquiv.refl G) fun _ ↦ MeasurePreserving.id ν

/-- **Reflection invariance of the Wilson law of a torus at a diagonal mirror** (LP
`prop:lp-finite-rp`, L367): for every plaquette action `φ` invariant under inversion (Wilson's
`β (n − Re tr ρ)` is one), the Gibbs law of `φ` on `ℤᵈ ⧸ Γ` is invariant under `U ↦ U ∘ Θ`. -/
theorem measurePreserving_comp_diagLinkRefl_wilsonMeasure [MeasurableMul₂ G] [MeasurableInv G]
    (ν : Measure G) [SigmaFinite ν] {φ : G → ℝ} (hφm : Measurable φ) (hφ : ∀ g, φ g⁻¹ = φ g) :
    MeasurePreserving (fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
        U ∘ diagLinkRefl τ σ k hswap)
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ)
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ) :=
  (measurePreserving_comp_diagLinkRefl_pi ν).withDensity_of_comp_eq
    (ENNReal.measurable_ofReal.comp ((measurable_wilsonWeight _ hφm _).div_const _))
    fun U ↦ by rw [wilsonWeight, wilsonWeight, sum_apply_plaquetteHolonomy_comp_diagLinkRefl φ hφ]

end Invariance

/-! ### Reflection positivity of the normalised law -/

section Positivity

variable [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

omit [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- Wilson's plaquette action `β (n − Re tr ρ)` is invariant under inversion. -/
theorem wilsonAction_inv (ρ : G →* unitaryGroup n ℂ) (β : ℝ) (g : G) :
    β * (Fintype.card n - RCLike.re (trace (ρ g⁻¹ : Matrix n n ℂ))) =
      β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) := by
  rw [map_inv, UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]

/-- **Reflection positivity of the normalised Wilson law at a diagonal mirror** (LP
`prop:lp-finite-rp`, L367–369): on a torus split along `e_τ − e_σ` with period `m > 1`, for
`β ≥ 0`, every unitary `ρ` and every probability prior `ν`, the Wilson law is reflection positive
for `Θ U = U ∘ diagLinkRefl` on the bounded complex Borel observables of the closed positive half
`diagPosLinks`. -/
theorem isReflectionPositive_wilsonMeasure_diagLinkRefl {ν : Measure G} [IsProbabilityMeasure ν]
    (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (fun U ↦ U ∘ diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ)
      (diagPosLinks τ σ k hdvd) := by
  set Θ := diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ with hΘ
  set e : Fin d → (Fin d → ℤ) ⧸ Γ := QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) with he
  set ψ : G → ℝ := fun g ↦ -(β * RCLike.re (trace (ρ g : Matrix n n ℂ))) with hψ
  have hφ : (fun g : G ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) =
      fun g ↦ ψ g + β * Fintype.card n := funext fun g ↦ by rw [hψ]; ring
  rw [hφ, wilsonMeasure_add_const]
  have hψm : Measurable ψ := (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
    fun i _ ↦ hρ i i)).const_mul β |>.neg
  have hψc : ∀ g, |ψ g| ≤ |β| * Fintype.card n := fun g ↦ by
    rw [hψ, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (UnitaryGroup.abs_re_trace_le_card (ρ g)) (abs_nonneg β)
  intro Λ hΛ F hF ⟨C, hC⟩
  have hFm : Measurable F := hF.mono cylinderEvents_le_pi le_rfl
  have hFd : DependsOn F (diagPosLinks τ σ k hdvd) := hF.dependsOn_of_cylinderEvents.mono hΛ
  have key := integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_nonneg (𝕜 := ℂ) (ν := ν) hτσ hm
    hmem hdvd k ρ hρ hβ hFm hFd hC
  have hZ : 0 < wilsonPartition ν e ψ Finset.univ := wilsonPartition_pos hψm hψc
  rw [integral_wilsonMeasure (ν := ν) (e := e) (P := Finset.univ) hψm hψc]
  have heq : ∀ U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G,
      (wilsonWeight e ψ Finset.univ U / wilsonPartition ν e ψ Finset.univ) •
        (conj (F (U ∘ Θ)) * F U) =
      (((wilsonPartition ν e ψ Finset.univ)⁻¹ : ℝ) : ℂ) *
        (conj (F (U ∘ Θ)) * F U *
          (Real.exp (β * ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
            RCLike.re (trace (ρ (plaquetteHolonomy e U p) : Matrix n n ℂ))) : ℂ)) := fun U ↦ by
    rw [wilsonWeight, hψ, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum, Complex.real_smul]
    push_cast
    ring
  rw [integral_congr_ae (ae_of_all _ heq), integral_const_mul]
  exact mul_nonneg (by exact_mod_cast (inv_pos.2 hZ).le) key

/-- **Reflection positivity on the closed negative half** (LP "for every bounded complex Borel
function on either closed half"): the observables of the links whose reflections lie in the
closed positive half. -/
theorem isReflectionPositive_wilsonMeasure_diagLinkRefl_neg {ν : Measure G}
    [IsProbabilityMeasure ν] (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (fun U ↦ U ∘ diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ)
      (diagLinkRefl τ σ k (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) ⁻¹'
        diagPosLinks τ σ k hdvd) := by
  have hinv := measurePreserving_comp_diagLinkRefl_wilsonMeasure (Γ := Γ) (τ := τ) (σ := σ)
    (k := k) (hswap := fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) ν
    ((measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))).const_mul β) (wilsonAction_inv ρ β)
  exact (isReflectionPositive_wilsonMeasure_diagLinkRefl hτσ hm hmem hdvd k ρ hρ hβ).preimage _
    hinv

/-! ### The law with the additional density `e^{E + θE}` -/

/-- **Reflection invariance of the law with the additional density `e^{E + θE}`** (LP L371–373):
the tilt is invariant under the involution `Θ`. -/
theorem measurePreserving_comp_diagLinkRefl_tilted {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
    (ν : Measure G) [SigmaFinite ν] {φ : G → ℝ} (hφm : Measurable φ) (hφ : ∀ g, φ g⁻¹ = φ g)
    {E : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ} (hE : Measurable E) :
    MeasurePreserving (fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
        U ∘ diagLinkRefl τ σ k hswap)
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ).tilted
        fun U ↦ E U + E (U ∘ diagLinkRefl τ σ k hswap))
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ).tilted
        fun U ↦ E U + E (U ∘ diagLinkRefl τ σ k hswap)) := by
  have hc : Measurable fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
      U ∘ diagLinkRefl τ σ k hswap := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  refine (measurePreserving_comp_diagLinkRefl_wilsonMeasure ν hφm hφ).tilted
    (hE.add (hE.comp hc)) fun U ↦ ?_
  have hinv : (U ∘ diagLinkRefl τ σ k hswap) ∘ diagLinkRefl τ σ k hswap = U :=
    funext fun l ↦ congrArg U (diagLinkRefl_diagLinkRefl l)
  simp only [hinv]
  ring

/-- **Reflection positivity of the law with the additional density `e^{E + θE}`** (LP L371–373):
for `E` real, bounded and measurable for the links of the closed positive half, the Wilson law of
the split torus tilted by `E + E ∘ Θ` is reflection positive on the closed positive half. -/
theorem isReflectionPositive_tilted_wilsonMeasure_diagLinkRefl {ν : Measure G}
    [IsProbabilityMeasure ν] (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    {E : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hE : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G)
      (diagPosLinks τ σ k hdvd)] E) {C : ℝ} (hC : ∀ U, |E U| ≤ C) :
    RandomField.IsReflectionPositive
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ E U + E (U ∘ diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ))
      (fun U ↦ U ∘ diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ)
      (diagPosLinks τ σ k hdvd) := by
  classical
  have hψm : Measurable fun g : G ↦
      β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) :=
    (measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))).const_mul β
  have hψc : ∀ g : G, |β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))| ≤
      |β| * (2 * Fintype.card n) := fun g ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure hψm hψc
  have hΛ₀ : ((diagPosLinks τ σ k hdvd).toFinset : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))) ⊆
      diagPosLinks τ σ k hdvd := by rw [Set.coe_toFinset]
  refine (isReflectionPositive_wilsonMeasure_diagLinkRefl hτσ hm hmem hdvd k ρ hρ hβ).tilted hΛ₀
    (H := E) (by rwa [Set.coe_toFinset]) hC (ae_of_all _ fun _ ↦ rfl)

/-- **The tilted law is reflection positive on the closed negative half** as well. -/
theorem isReflectionPositive_tilted_wilsonMeasure_diagLinkRefl_neg {ν : Measure G}
    [IsProbabilityMeasure ν] (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    {E : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hE : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G)
      (diagPosLinks τ σ k hdvd)] E) {C : ℝ} (hC : ∀ U, |E U| ≤ C) :
    RandomField.IsReflectionPositive
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ E U + E (U ∘ diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ))
      (fun U ↦ U ∘ diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ)
      (diagLinkRefl τ σ k (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) ⁻¹'
        diagPosLinks τ σ k hdvd) := by
  have hinv := measurePreserving_comp_diagLinkRefl_tilted (Γ := Γ) (τ := τ) (σ := σ) (k := k)
    (hswap := fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) ν
    ((measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))).const_mul β) (wilsonAction_inv ρ β)
    (hE.mono (cylinderEvents_le_pi (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G))
      le_rfl)
  exact (isReflectionPositive_tilted_wilsonMeasure_diagLinkRefl hτσ hm hmem hdvd k ρ hρ hβ hE
    hC).preimage _ hinv

end Positivity

end LatticeGauge
