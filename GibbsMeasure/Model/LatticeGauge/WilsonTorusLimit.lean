/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonInvariantExistence
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiBlocks
public import GibbsMeasure.Mathlib.Probability.Independence.DependsOn
public import GibbsMeasure.Model.LatticeGauge.SmearedAction
public import GibbsMeasure.Specification.Average
public import GibbsMeasure.Specification.PeriodicGibbsLimits
public import GibbsMeasure.Specification.InvariantFields
public import GibbsMeasure.Topology.ClusterPoints

/-!
# Torus-first Wilson states: Georgii's `𝒢₀` on the bonds

The carrier's `MeasureTheory.GibbsMeasure.GZero` is Georgii's `𝒢₀(Φ)` (Example (5.20)(3)): the
cluster points, in the topology of local convergence, of the periodic Gibbs distributions of a
`C`-potential on the cubes of the SITE lattice `ℤᵈ`. The Wilson field lives on the bonds of `ℤᵈ`,
and its torus law is the carrier's `wilsonTorusMeasure`. This file is the extension to the bonds:

* `linkPeriodicPullback N U`: the periodic continuation `U(x, μ) = U([x], μ)` to the bonds of `ℤᵈ`
  of a link field of the torus `(ℤ/2N)ᵈ` (the bond analogue of the carrier's `periodicPullback`).
* `wilsonTorusLift ρ ν β d N`: the image under it of the Wilson law
  `Z⁻¹ e^{β ∑_p Re tr ρ(U_p)}` of the torus `(ℤ/2N)^{d+1}` (`wilsonTorusMeasure`); `0` at `N = 0`,
  where there is no torus.
* `wilsonGZero ρ ν β d N`: the cluster points along `m → ∞`, in the topology of local convergence
  (`WithLocalConvergence`, the topology of `GZero`), of the lifted Wilson laws of the tori of sides
  `2 N m`. YM3_I's torus-first states `𝒢^tor_{K,β}` (Proposition IV-14-16, `YM3/YM3_I.tex`
  L73268–73273, upstream `5d883a6`: `⋂_{m₀ ≥ 1} cl{μ̃_{K,2L^m,β} : m ≥ m₀}`) are the case of the
  sides `2L^{m+K}` (physical side `2L^m` at spacing `L^{-K}`), `ρ` the defining representation of
  `SU(n)`, `ν` the Haar probability and the coupling `β / n`: by
  `wilsonTorusMeasure_eq_wilsonMeasure` the torus law is that of `(β / n)(n - Re tr ρ(U_p))`,
  i.e. of `β a_p`. READING: the source closes in the weak topology of laws; this set uses the
  topology of local convergence of `GZero`. The comparison of the two is not proved here
  (Divergences SPEC-YM3-B-C).

Proved:

* `measurable_specialUnitaryGroup_toUnitary_apply`: the measurability hypothesis of the torus law
  for `SU(n)`;
* `isProbabilityMeasure_wilsonTorusLift`;
* `measurePreserving_linkShift_wilsonTorusLift`: the lifted law is invariant under every lattice
  translation (the torus law is, `integral_comp_cubicalTransformation_wilsonTorusMeasure`);
* `measurePreserving_linkShift_of_mem_wilsonGZero` and `isLatticePeriodic_of_mem_wilsonGZero`:
  every torus-first state is invariant under all lattice translations, the translation part of
  "every member is invariant under `a_K ℤ³ ⋊ W₃` and has period number one" (IV-14-16);
* `wilsonTorusMeasure_le_pi`: on an event read on a set `I` of torus links the Wilson law is at
  most `e^{2|β| n' · 2(d+1)|I|}` times the product law
  (`ProbabilityTheory.mul_setLIntegral_le_of_dependsOn`);
* `wilsonTorusLift_preimage_restrict_le` and `locallyEquicontinuous_wilsonTorusLift`: the lifted
  laws of growing tori are dominated on every finite set `Λ` of bonds, uniformly in the side, by
  `e^{2|β| n' · 2(d+1)|Λ|}` times product Haar, hence locally equicontinuous (Georgii (4.6));
* `wilsonGZero_nonempty`: the torus-first states exist (Georgii (4.9), the nonemptiness in
  IV-14-16), for sides `N m ≠ 0`, `N m → ∞`, over a standard Borel group.
* `wilsonGZero_subset_GP`: the torus-first states are Gibbs states of the Wilson specification on
  the bonds of `ℤ^{d+1}`, for sides `N m → ∞`, every continuous unitary representation of a
  topological gauge group, every probability prior and every real `β` (Georgii Example (4.20)(2)
  on the bonds); `wilsonGZero_subset_wilsonGibbsStates` is the `SU(n)` case, the Gibbs half of
  IV-14-16 in the topology of local convergence.

**The Gibbs half.** The translations of `ℤ^{d+1}` act freely on its bonds, and the bonds of the cube
`Λ(N) = [-N, N)^{d+1}` are a fundamental domain for the periods `2N ℤ^{d+1}`
(`isTorusReduction_linkTorus`, the reduction `linkTorus` of the base sites); the least bond in
the lexicographic order of (base site, direction) is an equivariant anchor
(`isEquivariantAnchor_linkLexAnchor`), and the anchor of a plaquette is its first bond
(`linkLexAnchor_links`). For the periodic modification of the plaquette potential over the bonds of
`Λ(N)` the Hamiltonian in the cube is the action of the torus `(ℤ/2N)^{d+1}`
(`hamiltonian_periodicModification_plaquettePotential`), so the periodic-boundary Gibbs
distribution, on the events seen in the cube, is the lifted torus law
(`gibbsSpecification_periodicModification_wilsonPotential_apply`), whatever the boundary
condition. The lifted laws and the periodic-boundary net then have the same cluster points, which
are Gibbs measures (`Potential.mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Filter Topology Matrix
open scoped ENNReal NNReal

namespace LatticeGauge

variable {G : Type*} {d : ℕ}

/-- **The periodic continuation of a link field of the torus** `(ℤ/2N)ᵈ` to the bonds of `ℤᵈ`:
`U(x, μ) = U([x], μ)`, `[x]` the class of `x` modulo `2N`. -/
def linkPeriodicPullback (N : ℕ) (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    LatticeLink (Fin d → ℤ) (Fin d) → G :=
  fun l ↦ U ⟨fun k ↦ (l.site k : ZMod (2 * N)), l.dir⟩

theorem measurable_linkPeriodicPullback [MeasurableSpace G] (N : ℕ) :
    Measurable (linkPeriodicPullback (G := G) (d := d) N) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- **The periodic continuation intertwines the translations**: the translation of `ℤᵈ` by `v`
is the shift of the torus by `-[v]`. -/
theorem linkShift_linkPeriodicPullback [MeasurableSpace G] (N : ℕ) (v : Fin d → ℤ)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    linkShift v (linkPeriodicPullback N U) = linkPeriodicPullback N
      ((actionShift G (-fun k ↦ (v k : ZMod (2 * N)))).toFun U) := by
  funext l
  simp only [linkShift, linkPeriodicPullback, actionShift_toFun_apply, neg_neg]
  congr 1
  refine congrArg (LatticeLink.mk · l.dir) (funext fun k ↦ ?_)
  change (((l.site k + v k : ℤ)) : ZMod (2 * N)) = (v k : ZMod (2 * N)) + (l.site k : ZMod (2 * N))
  push_cast
  ring

/-- The matrix entries of the defining representation of `SU(n)` are measurable. -/
theorem measurable_specialUnitaryGroup_toUnitary_apply {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) : Measurable fun x : Matrix.specialUnitaryGroup n ℂ ↦
      (Matrix.specialUnitaryGroup.toUnitary x : Matrix n n ℂ) i j := by
  simp only [Matrix.specialUnitaryGroup.coe_toUnitary]
  exact (continuous_subtype_val.matrix_elem i j).measurable

variable [Group G] [MeasurableSpace G] {n' : Type*} [Fintype n'] [DecidableEq n']

/-- **The lifted Wilson law of the torus** `(ℤ/2N)^{d+1}`: the image of the carrier's
`wilsonTorusMeasure ρ ν β d N` (the law `Z⁻¹ e^{β ∑_p Re tr ρ(U_p)}` against the product of `ν`)
under the periodic continuation to the bonds of `ℤ^{d+1}`; `0` at `N = 0`, where there is no
torus. -/
def wilsonTorusLift (ρ : G →* unitaryGroup n' ℂ) (ν : Measure G) (β : ℝ) (d N : ℕ) :
    Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :=
  if h : N = 0 then 0 else
    haveI : NeZero N := ⟨h⟩
    (wilsonTorusMeasure ρ ν β d N).map (linkPeriodicPullback N)

theorem wilsonTorusLift_eq_map (ρ : G →* unitaryGroup n' ℂ) (ν : Measure G) (β : ℝ) (d N : ℕ)
    [NeZero N] :
    wilsonTorusLift ρ ν β d N = (wilsonTorusMeasure ρ ν β d N).map (linkPeriodicPullback N) :=
  dite_eq_right (NeZero.ne N)

theorem isProbabilityMeasure_wilsonTorusLift [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G}
    [IsProbabilityMeasure ν] (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
    (β : ℝ) (d N : ℕ) [NeZero N] : IsProbabilityMeasure (wilsonTorusLift ρ ν β d N) := by
  rw [wilsonTorusLift_eq_map]
  have := isProbabilityMeasure_wilsonTorusMeasure ρ (ν := ν) hρ β d N
  infer_instance

/-- **The torus law is invariant under the shifts of the torus**, for an inversion-invariant
prior (`integral_comp_cubicalTransformation_wilsonTorusMeasure` at the translation
`x ↦ x + a`). -/
theorem measurePreserving_actionShift_wilsonTorusMeasure [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d N : ℕ) [NeZero N]
    (a : Fin (d + 1) → ZMod (2 * N)) :
    MeasurePreserving (actionShift G a).toFun (wilsonTorusMeasure ρ ν β d N)
      (wilsonTorusMeasure ρ ν β d N) := by
  have := isProbabilityMeasure_wilsonTorusMeasure ρ (ν := ν) hρ β d N
  refine ⟨(actionShift G a).measurable_toFun, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply (actionShift G a).measurable_toFun hB]
  have key := integral_comp_cubicalTransformation_wilsonTorusMeasure (β := β) (ν := ν) ρ hρ
    (φ := Equiv.addRight a) (σ := 1) (s := 1) (fun x i ↦ by simp [add_right_comm])
    (g := B.indicator (1 : (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) → ℝ))
    ((measurable_const.indicator hB).aestronglyMeasurable)
  rw [← actionShift_eq_cubicalTransformation] at key
  have hpre : (fun U ↦ B.indicator
      (1 : (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) → ℝ)
        ((actionShift G a).toFun U)) = ((actionShift G a).toFun ⁻¹' B).indicator 1 := by
    funext U
    by_cases h : (actionShift G a).toFun U ∈ B <;> simp [Set.indicator, h]
  rw [hpre, integral_indicator_one ((actionShift G a).measurable_toFun hB),
    integral_indicator_one hB] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

/-- **The lifted torus law is invariant under every lattice translation.** -/
theorem measurePreserving_linkShift_wilsonTorusLift [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d N : ℕ)
    (v : Fin (d + 1) → ℤ) :
    MeasurePreserving (linkShift v) (wilsonTorusLift ρ ν β d N) (wilsonTorusLift ρ ν β d N) := by
  refine ⟨measurable_linkShift v, ?_⟩
  by_cases hN : N = 0
  · simp only [wilsonTorusLift, hN, dite_eq_left, Measure.map_zero]
  have : NeZero N := ⟨hN⟩
  rw [wilsonTorusLift_eq_map, Measure.map_map (measurable_linkShift v)
    (measurable_linkPeriodicPullback N)]
  have hcomp : linkShift v ∘ linkPeriodicPullback N = linkPeriodicPullback N ∘
      (actionShift G (-fun k ↦ (v k : ZMod (2 * N)))).toFun :=
    funext (linkShift_linkPeriodicPullback N v)
  rw [hcomp, ← Measure.map_map (measurable_linkPeriodicPullback N)
    (actionShift G _).measurable_toFun,
    (measurePreserving_actionShift_wilsonTorusMeasure ρ hρ β d N _).map_eq]

/-- **The Wilson law of a torus on an event read on a set `I` of links** is at most
`e^{2|β| n' · 2(d+1)|I|}` times the product law: the plaquettes through the links of `I` (at most
`2(d+1)` per link, `LatticeLink.exists_eq_plaquette`) change the weight by a factor in
`[e^{-c}, e^c]`, `c = |β| n'` times their number, and the rest of the weight reads only the links
off `I` (`ProbabilityTheory.mul_setLIntegral_le_of_dependsOn`). -/
theorem wilsonTorusMeasure_le_pi [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G} [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d N : ℕ) [NeZero N]
    (I : Finset (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))))
    {V : Set (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G)} (hV : MeasurableSet V)
    (hVI : DependsOn (· ∈ V) (I : Set (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))))) :
    wilsonTorusMeasure ρ ν β d N V ≤
      ENNReal.ofReal (Real.exp (2 * (|β| * ((I.card * (2 * (d + 1)) : ℕ) * Fintype.card n')))) *
        Measure.pi (fun _ ↦ ν) V := by
  classical
  set P : Finset (LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1))) :=
    I.biUnion fun l ↦ Finset.univ.image fun q : {μ // μ ≠ l.dir} × Bool ↦
      l.plaquette (Pi.single · 1) q.1 q.2 with hPdef
  have hP : ∀ p ∉ P, ∀ l ∈ I, l ∉ p.links (Pi.single · 1) := by
    intro p hp l hl hlp
    obtain ⟨μ, b, rfl⟩ := LatticeLink.exists_eq_plaquette hlp
    exact hp (Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨(μ, b), Finset.mem_univ _, rfl⟩⟩)
  have hPcard : P.card ≤ I.card * (2 * (d + 1)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ ?_).trans
      (smul_eq_mul _ _).le)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    have := Fintype.card_subtype_le (fun μ : Fin (d + 1) ↦ μ ≠ l.dir)
    rw [Fintype.card_fin] at this
    omega
  have hhol : ∀ p ∉ P, ∀ U U' : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G,
      (∀ l ∉ I, U l = U' l) →
        plaquetteHolonomy (Pi.single · 1) U p = plaquetteHolonomy (Pi.single · 1) U' p := by
    intro p hp U U' hUU'
    have hl : ∀ l ∈ p.links (Pi.single · 1), U l = U' l := fun l hl ↦
      hUU' l fun hlI ↦ hP p hp l hlI hl
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links]),
      hl _ (by simp [LatticePlaquette.mem_links]), hl _ (by simp [LatticePlaquette.mem_links])]
  have hmtr : ∀ p, Measurable fun U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G ↦
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n' n' ℂ)) := fun p ↦
    RCLike.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      (hρ i i).comp (measurable_plaquetteHolonomy _ p))
  set c : ℝ := |β| * (P.card * Fintype.card n') with hc
  have hsplit : ∀ U : LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G,
      |β * ∑ p, RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n' n' ℂ)) -
        β * ∑ p ∈ Pᶜ, RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) :
          Matrix n' n' ℂ))| ≤ c := by
    intro U
    rw [← Finset.sum_add_sum_compl P, mul_add, add_sub_cancel_right, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg β)
    calc ∑ p ∈ P, |RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) :
          Matrix n' n' ℂ))| ≤ ∑ _p ∈ P, (Fintype.card n' : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ UnitaryGroup.abs_re_trace_le_card _
      _ = P.card * Fintype.card n' := by rw [Finset.sum_const, nsmul_eq_mul]
  have hZ := wilsonTorusPartition_pos (d := d) (N := N) (ν := ν) ρ hρ β
  set Z := wilsonTorusPartition ρ ν β d N with hZdef
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c) / Z) with ha
  have key := ProbabilityTheory.mul_setLIntegral_le_of_dependsOn ν I hV hVI
    (f := fun U ↦ ENNReal.ofReal (wilsonTorusWeight ρ β U / Z))
    (h := fun U ↦ ENNReal.ofReal (Real.exp (β * ∑ p ∈ Pᶜ,
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n' n' ℂ)))))
    (a := a) (b := a * ENNReal.ofReal (Real.exp (2 * c)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun p _ ↦ hmtr p))))
    (fun U U' hUU' ↦ by
      refine congrArg (fun s ↦ ENNReal.ofReal (Real.exp (β * s))) (Finset.sum_congr rfl
        fun p hp ↦ ?_)
      rw [hhol p (Finset.mem_compl.1 hp) U U' fun l hl ↦
        hUU' l (Finset.mem_coe.2 (Finset.mem_compl.2 hl))])
    (fun U ↦ by
      rw [ha, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, ← Real.exp_add, wilsonTorusWeight]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hsplit U)).1]))
        hZ.le)
    (fun U ↦ by
      rw [ha, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (Real.exp_pos _).le hZ.le)
          (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add,
        wilsonTorusWeight]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hsplit U)).2]))
        hZ.le)
  have h1 : ∫⁻ U, ENNReal.ofReal (wilsonTorusWeight (d := d) (N := N) ρ β U / Z)
      ∂Measure.pi (fun _ ↦ ν) = 1 := by
    have h := (isProbabilityMeasure_wilsonTorusMeasure ρ (ν := ν) hρ β d N).measure_univ
    rwa [wilsonTorusMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h1, mul_one, mul_assoc] at key
  rw [wilsonTorusMeasure, withDensity_apply _ hV]
  refine ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (div_pos (Real.exp_pos _) hZ)).ne'
    ENNReal.ofReal_ne_top).1 key).trans ?_
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
  have hPc : (P.card : ℝ) ≤ ((I.card * (2 * (d + 1)) : ℕ) : ℝ) := by exact_mod_cast hPcard
  rw [hc]
  gcongr

/-- **The lifted Wilson law of a large torus on an event read on a finite set `Λ` of bonds of
`ℤ^{d+1}`** is at most `e^{2|β| n' · 2(d+1)|Λ|}` times the product law on `Λ`, uniformly in the
side: when the coordinates of the sites of `Λ` lie in `(-N, N)`, the bonds of `Λ` stay distinct
on the torus `(ℤ/2N)^{d+1}`, so the product law of the torus has the product law of `Λ` as
marginal (`map_comp_pi_of_injective`), and `wilsonTorusMeasure_le_pi` applies to their images. -/
theorem wilsonTorusLift_preimage_restrict_le [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G} [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d N : ℕ)
    (Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (hΛ : ∀ l ∈ Λ, ∀ k, |l.site k| < N) {B : Set (Λ → G)} (hB : MeasurableSet B) :
    wilsonTorusLift ρ ν β d N (Λ.restrict ⁻¹' B) ≤
      ENNReal.ofReal (Real.exp (2 * (|β| * ((Λ.card * (2 * (d + 1)) : ℕ) * Fintype.card n')))) *
        Measure.pi (fun _ : Λ ↦ ν) B := by
  classical
  by_cases hN : N = 0
  · simp [wilsonTorusLift, hN]
  have : NeZero N := ⟨hN⟩
  set g : Λ → LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) := fun l ↦
    ⟨fun k ↦ ((l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))).site k : ZMod (2 * N)),
      (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))).dir⟩ with hg
  have hginj : Function.Injective g := by
    rintro ⟨l, hl⟩ ⟨l', hl'⟩ h
    simp only [hg, LatticeLink.mk.injEq] at h
    refine Subtype.ext (LatticeLink.ext (funext fun k ↦ ?_) h.2)
    have hk := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h.1 k)
    have h1 := abs_lt.1 (hΛ l hl k)
    have h2 := abs_lt.1 (hΛ l' hl' k)
    have h0 := Int.eq_zero_of_abs_lt_dvd hk (by
      rw [abs_lt]
      push_cast
      constructor <;> linarith)
    linarith
  rw [wilsonTorusLift_eq_map, Measure.map_apply (measurable_linkPeriodicPullback N)
    (Λ.measurable_restrict hB)]
  have hpre : linkPeriodicPullback N ⁻¹' (Λ.restrict ⁻¹' B) = (fun U ↦ U ∘ g) ⁻¹' B := rfl
  rw [hpre]
  refine (wilsonTorusMeasure_le_pi ρ hρ β d N (Finset.univ.image g)
    (measurable_comp_right g hB) fun U U' hUU' ↦ ?_).trans ?_
  · have hUg : U ∘ g = U' ∘ g := funext fun l ↦ hUU' (g l) (by simp)
    simp only [Set.mem_preimage, hUg]
  · rw [← Measure.map_apply (measurable_comp_right g) hB, map_comp_pi_of_injective ν hginj]
    have hcard : (Finset.univ.image g).card ≤ Λ.card :=
      Finset.card_image_le.trans (by simp)
    gcongr

/-- **The lifted Wilson laws of growing tori are eventually locally dominated**: on the events
read on a finite set `Λ` of bonds they are at most `e^{2|β| n' · 2(d+1)|Λ|}` times the product law
`ν^{ℤ^{d+1}}` once the side exceeds the coordinates of `Λ`
(`wilsonTorusLift_preimage_restrict_le`). -/
theorem eventually_wilsonTorusLift_le [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G} [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d : ℕ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) :
    ∀ᶠ m in atTop, ∀ ⦃A : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)⦄,
      MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G)
        (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A →
      wilsonTorusLift ρ ν β d (N m) A ≤
        ((Real.toNNReal (Real.exp (2 * (|β| * ((Λ.card * (2 * (d + 1)) : ℕ) *
          Fintype.card n'))))) • Measure.infinitePi fun _ ↦ ν) A := by
  classical
  set R : ℕ := Λ.sup fun l ↦ Finset.univ.sup fun k ↦ (l.site k).natAbs with hR
  filter_upwards [hN.eventually_gt_atTop R] with m hm A hA
  rw [cylinderEvents_eq_comap_finsetRestrict] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hΛ : ∀ l ∈ Λ, ∀ k, |l.site k| < N m := fun l hl k ↦ by
    have h1 : (l.site k).natAbs ≤ R :=
      (Finset.le_sup (f := fun k ↦ (l.site k).natAbs) (Finset.mem_univ k)).trans
        (Finset.le_sup (f := fun l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
          Finset.univ.sup fun k ↦ (l.site k).natAbs) hl)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans_lt hm
  rw [Measure.smul_apply, ← Measure.map_apply (μ := Measure.infinitePi fun _ ↦ ν)
    (Λ.measurable_restrict) hB,
    Measure.infinitePi_map_restrict, ENNReal.smul_def, smul_eq_mul]
  exact wilsonTorusLift_preimage_restrict_le ρ hρ β d (N m) Λ hΛ hB

/-- **The lifted Wilson laws of growing tori are locally equicontinuous** (Georgii (4.6)): on each
finite set `Λ` of bonds they are eventually dominated by `e^{2|β| n' · 2(d+1)|Λ|}` times the
product law `ν^{ℤ^{d+1}}` (`eventually_wilsonTorusLift_le`,
`locallyEquicontinuous_of_eventually_le`). -/
theorem locallyEquicontinuous_wilsonTorusLift [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G} [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d : ℕ) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop)
    (μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμs : ∀ m, (μs m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      wilsonTorusLift ρ ν β d (N m)) :
    LocallyEquicontinuous atTop μs :=
  locallyEquicontinuous_of_eventually_le
    (fun Λ ↦ (Real.toNNReal (Real.exp (2 * (|β| * ((Λ.card * (2 * (d + 1)) : ℕ) *
      Fintype.card n'))))) • Measure.infinitePi fun _ ↦ ν) fun Λ ↦
    (eventually_wilsonTorusLift_le ρ hρ β d hN Λ).mono fun m hm A hA ↦ by
      rw [hμs m]
      exact hm hA

/-- **The Wilson torus-first states**: the cluster points along `m → ∞`, in the topology of local
convergence (that of the carrier's `GZero`), of the lifted Wilson laws `wilsonTorusLift ρ ν β d
(N m)` of the tori `(ℤ/2N_m)^{d+1}` (YM3_I's `𝒢^tor_{K,β}` at `N_m = L^{m+K}`, Proposition
IV-14-16, `YM3/YM3_I.tex` L73268–73273). A zero side `N m = 0` admits no probability law, so the
set is then empty. -/
def wilsonGZero (ρ : G →* unitaryGroup n' ℂ) (ν : Measure G) (β : ℝ) (d : ℕ) (N : ℕ → ℕ) :
    Set (ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
  {μ | ∃ μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G),
    (∀ m, (μs m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      wilsonTorusLift ρ ν β d (N m)) ∧
    MapClusterPt (WithSetwiseTopology.ofMeasure μ :
        WithLocalConvergence (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G) atTop
      fun m ↦ WithSetwiseTopology.ofMeasure (μs m)}

/-- **Every torus-first state is invariant under every lattice translation** (the translation
part of YM3_I Proposition IV-14-16): the lifted torus laws are, and invariance passes to the
cluster points (`measurePreserving_of_mapClusterPt`). -/
theorem measurePreserving_linkShift_of_mem_wilsonGZero [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) {β : ℝ} {N : ℕ → ℕ}
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : μ ∈ wilsonGZero ρ ν β d N) (v : Fin (d + 1) → ℤ) :
    MeasurePreserving (linkShift v) (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
      μ := by
  obtain ⟨μs, hμs, hcp⟩ := hμ
  refine measurePreserving_of_mapClusterPt (measurable_linkShift v) (fun A hA ↦ ?_) hcp
    (Eventually.of_forall fun m ↦ ?_)
  · rw [← actionShift_neg_toFun_eq_linkShift]
    exact (actionShift G (-v)).preimage_mem_localEvents hA
  · rw [hμs m]
    exact measurePreserving_linkShift_wilsonTorusLift ρ hρ β d (N m) v

/-- **Every torus-first state is periodic**, with the full translation group `ℤ^{d+1}` as its
group of periods (period number one). -/
theorem isLatticePeriodic_of_mem_wilsonGZero [MeasurableMul₂ G] [MeasurableInv G]
    (ρ : G →* unitaryGroup n' ℂ)
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) {β : ℝ} {N : ℕ → ℕ}
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : μ ∈ wilsonGZero ρ ν β d N) :
    IsLatticePeriodic (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
  ⟨⊤, inferInstance, fun v _ ↦
    (measurePreserving_linkShift_of_mem_wilsonGZero ρ hρ hμ v).map_eq⟩


/-- **The torus-first states exist** (Georgii (4.9) for the lifted Wilson laws; the nonemptiness
in YM3_I Proposition IV-14-16, `YM3/YM3_I.tex` L73268–73273, upstream `5d883a6`): over a standard
Borel group, for sides `N m ≠ 0` with `N m → ∞`, the lifted Wilson laws have a cluster point in
the topology of local convergence (`locallyEquicontinuous_wilsonTorusLift`,
`exists_mapClusterPt_of_locallyEquicontinuous`). -/
theorem wilsonGZero_nonempty [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
    (ρ : G →* unitaryGroup n' ℂ) {ν : Measure G} [IsProbabilityMeasure ν]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) (β : ℝ) (d : ℕ) {N : ℕ → ℕ}
    (hN0 : ∀ m, N m ≠ 0) (hN : Tendsto N atTop atTop) :
    (wilsonGZero ρ ν β d N).Nonempty := by
  set μs : ℕ → ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :=
    fun m ↦ haveI : NeZero (N m) := ⟨hN0 m⟩
      ⟨wilsonTorusLift ρ ν β d (N m), isProbabilityMeasure_wilsonTorusLift ρ hρ β d (N m)⟩
    with hμs
  obtain ⟨μ, hμ⟩ := exists_mapClusterPt_of_locallyEquicontinuous
    (μs := fun m ↦ (WithSetwiseTopology.ofMeasure (μs m) :
      WithLocalConvergence (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) G))
    (locallyEquicontinuous_wilsonTorusLift ρ hρ β d hN μs fun _ ↦ rfl)
  exact ⟨μ.toMeasure, μs, fun _ ↦ rfl, hμ⟩
/-! ### The bonds of `ℤᵈ` as a free action of `ℤᵈ`: the cubes as tori, the lexicographic anchor -/

section BondTorus

open Potential

/-- **The bonds of the cube** `Λ(N) = [-(n+1), n+1)^d` (`Potential.latticeBox`): the bonds based
at a site of the cube, in every direction. -/
def linkBox {ι : Type*} [Fintype ι] (d n : ℕ) : Finset (LatticeLink (Fin d → ℤ) ι) :=
  (latticeBox d n ×ˢ Finset.univ).map LatticeLink.equivProd.symm.toEmbedding

@[simp] theorem mem_linkBox {ι : Type*} [Fintype ι] {d n : ℕ} {l : LatticeLink (Fin d → ℤ) ι} :
    l ∈ linkBox d n ↔ l.site ∈ latticeBox d n := by
  simp [linkBox, Finset.mem_map_equiv]

/-- **The reduction of the bonds onto the cube**: the base site is reduced onto `Λ(N)`
(`Potential.latticeTorus`), the direction is kept. -/
def linkTorus {ι : Type*} (d n : ℕ) (l : LatticeLink (Fin d → ℤ) ι) : LatticeLink (Fin d → ℤ) ι :=
  ⟨latticeTorus d n l.site, l.dir⟩

/-- **The bonds of the cube are a fundamental domain for the periods** `2N ℤᵈ`, which act freely
on the bonds by translating their base sites: Georgii (4.20)(2) for the bonds of `ℤᵈ`. -/
theorem isTorusReduction_linkTorus {ι : Type*} [Fintype ι] (d n : ℕ) :
    IsTorusReduction (piPeriods fun _ : Fin d ↦ intBoxLen n) (linkBox d n)
      (linkTorus (ι := ι) d n) where
  mapsTo l := mem_linkBox.2 ((isTorusReduction_latticeTorus d n).mapsTo l.site)
  eq_self l hl := by
    rw [linkTorus, (isTorusReduction_latticeTorus d n).eq_self _ (mem_linkBox.1 hl)]
  exists_vadd_eq l := by
    obtain ⟨g, hg, h⟩ := (isTorusReduction_latticeTorus d n).exists_vadd_eq l.site
    exact ⟨g, hg, LatticeLink.ext (by simpa [linkTorus] using h) rfl⟩
  apply_vadd l g hg := LatticeLink.ext
    (by simpa [linkTorus] using (isTorusReduction_latticeTorus d n).apply_vadd l.site g hg) rfl
  eq_zero_of_vadd_eq g hg l h := (isTorusReduction_latticeTorus d n).eq_zero_of_vadd_eq g hg
    l.site (by simpa using congrArg LatticeLink.site h)

/-- **The bonds of the cubes exhaust the bonds of `ℤᵈ`.** -/
theorem tendsto_linkBox_atTop {ι : Type*} [Fintype ι] {d : ℕ} :
    Tendsto (linkBox (ι := ι) d) atTop atTop := by
  classical
  refine tendsto_atTop_atTop.2 fun L ↦ ?_
  obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.1 tendsto_latticeBox_atTop (L.image LatticeLink.site)
  exact ⟨n₀, fun n hn l hl ↦ mem_linkBox.2 (hn₀ n hn (Finset.mem_image_of_mem _ hl))⟩

variable {d : ℕ} {ι : Type*} [LinearOrder ι]

/-- The lexicographic code of a bond of `ℤᵈ`: its base site in the lexicographic order of `ℤᵈ`,
then its direction. -/
def linkLex : LatticeLink (Fin d → ℤ) ι ≃ Lex (Lex (Fin d → ℤ) × ι) :=
  LatticeLink.equivProd.trans ((Equiv.prodCongr toLex (Equiv.refl ι)).trans toLex)

omit [LinearOrder ι] in
theorem linkLex_apply (l : LatticeLink (Fin d → ℤ) ι) : linkLex l = toLex (toLex l.site, l.dir) :=
  rfl

/-- The lexicographic order of the bonds is invariant under the translations of `ℤᵈ`. -/
theorem linkLex_vadd_le_vadd_iff (v : Fin d → ℤ) (a b : LatticeLink (Fin d → ℤ) ι) :
    linkLex (v +ᵥ a) ≤ linkLex (v +ᵥ b) ↔ linkLex a ≤ linkLex b := by
  rw [linkLex_apply, linkLex_apply, linkLex_apply, linkLex_apply, Prod.Lex.toLex_le_toLex,
    Prod.Lex.toLex_le_toLex]
  change toLex v + toLex a.site < toLex v + toLex b.site ∨
      toLex v + toLex a.site = toLex v + toLex b.site ∧ a.dir ≤ b.dir ↔ _
  rw [add_lt_add_iff_left, add_right_inj]

variable [Inhabited ι]

/-- **The lexicographic anchor of a set of bonds of `ℤᵈ`**: its least bond, base sites compared
in the lexicographic order of `ℤᵈ` and then directions. -/
def linkLexAnchor (B : Finset (LatticeLink (Fin d → ℤ) ι)) : LatticeLink (Fin d → ℤ) ι :=
  if h : B.Nonempty then linkLex.symm ((B.map linkLex.toEmbedding).min' (h.map)) else ⟨0, default⟩

theorem linkLexAnchor_mem {B : Finset (LatticeLink (Fin d → ℤ) ι)} (hB : B.Nonempty) :
    linkLexAnchor B ∈ B := by
  rw [linkLexAnchor, dite_eq_left hB, ← Finset.mem_map_equiv]
  exact Finset.min'_mem _ _

theorem linkLex_linkLexAnchor_le {B : Finset (LatticeLink (Fin d → ℤ) ι)}
    {l : LatticeLink (Fin d → ℤ) ι} (hl : l ∈ B) : linkLex (linkLexAnchor B) ≤ linkLex l := by
  have hB : B.Nonempty := ⟨l, hl⟩
  rw [linkLexAnchor, dite_eq_left hB, Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_map_of_mem _ hl)

/-- The lexicographic anchor is the bond of `B` below all others. -/
theorem eq_linkLexAnchor {B : Finset (LatticeLink (Fin d → ℤ) ι)} {a : LatticeLink (Fin d → ℤ) ι}
    (ha : a ∈ B) (hmin : ∀ l ∈ B, linkLex a ≤ linkLex l) : a = linkLexAnchor B :=
  linkLex.injective (le_antisymm (hmin _ (linkLexAnchor_mem ⟨a, ha⟩))
    (linkLex_linkLexAnchor_le ha))

/-- **The lexicographic anchor is equivariant under the translations of `ℤᵈ`**: an anchor of the
translation action on the bonds (Georgii (4.20)(2), the representatives `ℛ` of the bonds). -/
theorem isEquivariantAnchor_linkLexAnchor :
    IsEquivariantAnchor (Fin d → ℤ) (linkLexAnchor (d := d) (ι := ι)) where
  mem _ hB := linkLexAnchor_mem hB
  map_vadd B hB v := by
    refine (eq_linkLexAnchor (Finset.mem_map_of_mem _ (linkLexAnchor_mem hB)) fun l hl ↦ ?_).symm
    obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_map.1 hl
    exact (linkLex_vadd_le_vadd_iff v _ _).2 (linkLex_linkLexAnchor_le hl₀)

/-- **The anchor of a plaquette of `ℤᵈ`** is its first bond `⟨x, μ⟩`: the plaquette at `x` in the
directions `μ < ν` has its other bonds at the base sites `x + e_μ`, `x + e_ν`, lexicographically
above `x`, or at `x` in the direction `ν > μ`. -/
theorem linkLexAnchor_links [Inhabited (Fin d)] (p : LatticePlaquette (Fin d → ℤ) (Fin d)) :
    linkLexAnchor (p.links fun i ↦ Pi.single i (1 : ℤ)) = ⟨p.site, p.dir1⟩ := by
  have hpos : ∀ μ : Fin d, (0 : Fin d → ℤ) < Pi.single μ 1 := fun μ ↦
    lt_of_le_of_ne (fun k ↦ by by_cases h : k = μ <;> simp [h])
      fun h ↦ by simpa using congrFun h μ
  have hlt : ∀ μ : Fin d, toLex p.site < toLex (p.site + Pi.single μ (1 : ℤ)) := fun μ ↦
    Pi.toLex_strictMono (lt_add_of_pos_right _ (hpos μ))
  refine (eq_linkLexAnchor (by simp [LatticePlaquette.mem_links]) fun l hl ↦ ?_).symm
  rw [linkLex_apply, linkLex_apply, Prod.Lex.toLex_le_toLex]
  rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (hlt _)
  · exact Or.inl (hlt _)
  · exact Or.inr ⟨rfl, p.dir1_lt_dir2.le⟩

/-- A plaquette's bond set is a representative for the cube `Λ(N)` exactly when the plaquette is
based in the cube. -/
theorem isRep_linkBox_links_iff [Inhabited (Fin d)] {n : ℕ}
    (p : LatticePlaquette (Fin d → ℤ) (Fin d)) :
    IsRep (linkBox d n) linkLexAnchor (p.links fun i ↦ Pi.single i (1 : ℤ)) ↔
      p.site ∈ latticeBox d n := by
  rw [IsRep, linkLexAnchor_links, mem_linkBox]
  exact and_iff_right (LatticePlaquette.links_nonempty _ p)

end BondTorus

/-! ### Georgii (4.20)(2) on the bonds: the torus laws are periodic-boundary Gibbs distributions -/

section TorusGibbs

open Potential

/-- **The bond of the cube over a bond of the torus** `(ℤ/2N)ᵈ`, `N = n + 1`: its base site lifted
to the cube `Λ(N)` (`torusToLattice`), its direction kept. -/
def linkTorusLift (n : ℕ) (t : LatticeLink (Fin d → ZMod (2 * (n + 1))) (Fin d)) :
    LatticeLink (Fin d → ℤ) (Fin d) :=
  ⟨torusToLattice n t.site, t.dir⟩

theorem linkTorusLift_injective (n : ℕ) : Function.Injective (linkTorusLift (d := d) n) :=
  fun t t' h ↦ by
    have h1 := congrArg (fun l ↦ latticeToTorus n l.site) h
    simp only [linkTorusLift, latticeToTorus_torusToLattice] at h1
    have h2 := congrArg LatticeLink.dir h
    exact LatticeLink.ext h1 h2

/-- The lift of the reduction of a site is its reduction onto the cube. -/
theorem torusToLattice_latticeToTorus_eq_latticeTorus (n : ℕ) (x : Fin d → ℤ) :
    torusToLattice n (latticeToTorus n x) = latticeTorus d n x :=
  latticeToTorus_injOn_latticeBox (torusToLattice_mem _)
    ((isTorusReduction_latticeTorus d n).mapsTo x)
    (by rw [latticeToTorus_torusToLattice, latticeToTorus_latticeTorus])

/-- **The periodic continuation from the bonds of the cube is the periodic continuation of the
torus field they carry**: `σ̃_{Λ(N)} U = linkPeriodicPullback N (U ∘ linkTorusLift n)`. -/
theorem periodicExtend_linkTorus {E : Type*} (n : ℕ) (U : LatticeLink (Fin d → ℤ) (Fin d) → E) :
    periodicExtend (linkTorus d n) U = linkPeriodicPullback (n + 1) (U ∘ linkTorusLift n) := by
  funext l
  change U ⟨latticeTorus d n l.site, l.dir⟩ =
    U ⟨torusToLattice n (latticeToTorus n l.site), l.dir⟩
  rw [torusToLattice_latticeToTorus_eq_latticeTorus]

/-- The plaquette of the torus `(ℤ/2N)ᵈ`, `N = n + 1`, under a plaquette of `ℤᵈ`. -/
def plaquetteToTorus (n : ℕ) (p : LatticePlaquette (Fin d → ℤ) (Fin d)) :
    LatticePlaquette (Fin d → ZMod (2 * (n + 1))) (Fin d) :=
  ⟨latticeToTorus n p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩

theorem latticeToTorus_add_single (n : ℕ) (x : Fin d → ℤ) (μ : Fin d) :
    latticeToTorus n (x + Pi.single μ 1) = latticeToTorus n x + Pi.single μ 1 := by
  rw [latticeToTorus_add]
  congr 1
  funext k
  rw [latticeToTorus_apply]
  by_cases h : k = μ
  · subst h
    simp
  · simp [h]

omit [MeasurableSpace G] in
/-- **The holonomies of the periodic continuation are the torus holonomies.** -/
theorem plaquetteHolonomy_linkPeriodicPullback (n : ℕ)
    (U : LatticeLink (Fin d → ZMod (2 * (n + 1))) (Fin d) → G)
    (p : LatticePlaquette (Fin d → ℤ) (Fin d)) :
    plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) (linkPeriodicPullback (n + 1) U) p =
      plaquetteHolonomy (Pi.single · 1) U (plaquetteToTorus n p) := by
  change U ⟨latticeToTorus n p.site, p.dir1⟩ *
      U ⟨latticeToTorus n (p.site + Pi.single p.dir1 1), p.dir2⟩ *
      (U ⟨latticeToTorus n (p.site + Pi.single p.dir2 1), p.dir1⟩)⁻¹ *
      (U ⟨latticeToTorus n p.site, p.dir2⟩)⁻¹ = _
  rw [latticeToTorus_add_single, latticeToTorus_add_single]
  rfl

/-- **The plaquette potential is invariant under the translations of the bonds** (the shifts of
the translation action, `actionShift_eq_cubicalTransformation`). -/
theorem map_actionShift_plaquettePotential {X ι : Type*} [AddCommGroup X] [LinearOrder ι]
    [DecidableEq X] [MeasurableInv G] (e : ι → X) (f : G → ℝ) (v : X) :
    Potential.map (actionShift G v) (plaquettePotential e f) = plaquettePotential e f := by
  rw [actionShift_eq_cubicalTransformation e v]
  exact map_translation_plaquettePotential e f v

/-- **The periodic Hamiltonian of the cube is the action of the torus** (Georgii (4.20)(2) for the
plaquette potential on the bonds): for the periodic modification over the bonds of `Λ(N)`, the
Hamiltonian in the bonds of the cube is the plaquette action `∑_q f(U_q)` of the torus `(ℤ/2N)ᵈ`
over all its plaquettes, `U` read on the torus through `linkTorusLift`. -/
theorem hamiltonian_periodicModification_plaquettePotential [Inhabited (Fin d)] (f : G → ℝ)
    (n : ℕ) (U : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    (periodicModification (plaquettePotential (fun i ↦ Pi.single i (1 : ℤ)) f) (linkBox d n)
        (linkTorus d n) linkLexAnchor).hamiltonian (linkBox d n) U =
      ∑ q, f (plaquetteHolonomy (Pi.single · 1) (U ∘ linkTorusLift n) q) := by
  rw [plaquettePotential, hamiltonian_periodicModification_ofLocal (isTorusReduction_linkTorus d n)
    isEquivariantAnchor_linkLexAnchor (LatticeLink.finite_setOf_mem_links _) U]
  have hset : {p : LatticePlaquette (Fin d → ℤ) (Fin d) |
      IsRep (linkBox d n) linkLexAnchor (p.links fun i ↦ Pi.single i (1 : ℤ))} =
      {p | p.site ∈ latticeBox d n} := Set.ext fun p ↦ isRep_linkBox_links_iff p
  rw [hset, periodicExtend_linkTorus]
  calc ∑ᶠ p ∈ {p : LatticePlaquette (Fin d → ℤ) (Fin d) | p.site ∈ latticeBox d n},
        f (plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ))
          (linkPeriodicPullback (n + 1) (U ∘ linkTorusLift n)) p)
      = ∑ᶠ q ∈ (Set.univ : Set (LatticePlaquette (Fin d → ZMod (2 * (n + 1))) (Fin d))),
          f (plaquetteHolonomy (Pi.single · 1) (U ∘ linkTorusLift n) q) := by
        refine finsum_mem_eq_of_bijOn (plaquetteToTorus n) ⟨fun _ _ ↦ Set.mem_univ _,
          fun p hp p' hp' h ↦ ?_, fun q _ ↦ ?_⟩ fun p _ ↦ ?_
        · have h1 := congrArg LatticePlaquette.dir1 h
          have h2 := congrArg LatticePlaquette.dir2 h
          exact LatticePlaquette.ext
            (latticeToTorus_injOn_latticeBox hp hp' (congrArg LatticePlaquette.site h)) h1 h2
        · exact ⟨⟨torusToLattice n q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩, torusToLattice_mem _,
            LatticePlaquette.ext (latticeToTorus_torusToLattice _) rfl rfl⟩
        · rw [plaquetteHolonomy_linkPeriodicPullback]
    _ = _ := by rw [finsum_mem_univ, finsum_eq_sum_of_fintype]

variable [MeasurableMul₂ G] [MeasurableInv G]

/-- **The Gibbs distribution with periodic boundary condition on the bonds of the cube is the
lifted torus law** (Georgii (4.20)(2)): for a bounded measurable plaquette energy `f`, on the
events seen in the bonds of `Λ(N)` the periodic-boundary Gibbs distribution
`γ^{Φ̃}_{Λ(N)}(·|ω)` of the plaquette potential is, for every boundary condition `ω`, the law of the
periodic continuation of the Gibbs measure `Z⁻¹ e^{-β ∑_q f(U_q)}` of the torus `(ℤ/2N)^{d+1}`. -/
theorem gibbsSpecification_periodicModification_plaquettePotential_apply
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) {f : G → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ g, |f g| ≤ c) (n : ℕ)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) f) (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) f) (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor)]
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)
    {A : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      G) (linkBox (ι := Fin (d + 1)) (d + 1) n : Set (LatticeLink (Fin (d + 1) → ℤ)
        (Fin (d + 1))))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
        (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) f) (linkBox (d + 1) n) (linkTorus (d + 1) n)
        linkLexAnchor) ν β (linkBox (d + 1) n) ω A =
      wilsonMeasure ν (fun i : Fin (d + 1) ↦ Pi.single i (1 : ZMod (2 * (n + 1))))
        (fun g ↦ β * f g) Finset.univ (linkPeriodicPullback (n + 1) ⁻¹' A) := by
  have hAm : MeasurableSet A :=
    cylinderEvents_le_pi (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G) _ hA
  have hR : Measurable fun U : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
      U ∘ linkTorusLift n := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hmap := infinitePi_map_comp_of_injective ν (linkTorusLift_injective (d := d + 1) n)
  have hφ : Measurable fun g ↦ β * f g := measurable_const.mul hf
  have hφc : ∀ g, |β * f g| ≤ |β| * c := fun g ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc g) (abs_nonneg β)
  set W : (LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)) → G) → ℝ≥0∞ :=
    fun V ↦ ENNReal.ofReal (wilsonWeight (Pi.single · 1) (fun g ↦ β * f g) Finset.univ V)
    with hWdef
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (measurable_wilsonWeight _ hφ _)
  have hbf : ∀ U, (periodicModification (plaquettePotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) f) (linkBox (d + 1) n) (linkTorus (d + 1) n)
        linkLexAnchor).boltzmannFactor β (linkBox (d + 1) n) U = W (U ∘ linkTorusLift n) := by
    intro U
    rw [boltzmannFactor, hamiltonian_periodicModification_plaquettePotential]
    simp only [hWdef, wilsonWeight, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib]
  have hV : MeasurableSet (linkPeriodicPullback (G := G) (n + 1) ⁻¹' A) :=
    measurable_linkPeriodicPullback _ hAm
  have hmemA : ∀ U, U ∈ A ↔ U ∘ linkTorusLift n ∈ linkPeriodicPullback (n + 1) ⁻¹' A :=
    fun U ↦ by
      rw [Set.mem_preimage, ← periodicExtend_linkTorus]
      exact mem_congr_of_measurableSet_cylinderEvents hA fun l hl ↦
        (periodicExtend_of_mem (isTorusReduction_linkTorus (d + 1) n) hl U).symm
  have hnum : ∫⁻ U in A, (periodicModification (plaquettePotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) f) (linkBox (d + 1) n) (linkTorus (d + 1) n)
        linkLexAnchor).boltzmannFactor β (linkBox (d + 1) n) U
          ∂(Measure.infinitePi fun _ ↦ ν) =
      ∫⁻ V in linkPeriodicPullback (n + 1) ⁻¹' A, W V ∂(Measure.pi fun _ ↦ ν) := by
    rw [← lintegral_indicator hAm, ← lintegral_indicator hV, ← hmap,
      lintegral_map (hW.indicator hV) hR]
    refine lintegral_congr fun U ↦ ?_
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hmemA U).1 hU), hbf]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem fun h ↦ hU ((hmemA U).2 h)]
  have hden : ∫⁻ U, (periodicModification (plaquettePotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) f) (linkBox (d + 1) n) (linkTorus (d + 1) n)
        linkLexAnchor).boltzmannFactor β (linkBox (d + 1) n) U
          ∂(Measure.infinitePi fun _ ↦ ν) = ∫⁻ V, W V ∂(Measure.pi fun _ ↦ ν) := by
    rw [← hmap, lintegral_map hW hR]
    exact lintegral_congr hbf
  rw [gibbsSpecificationOfAbsolutelySummable_apply_eq_lintegral_of_supported ν β
    (fun _ hB ↦ periodicModification_of_not_subset (isTorusReduction_linkTorus (d + 1) n) hB)
    ω hA, hnum, hden]
  have hZ : 0 < wilsonPartition ν (fun i : Fin (d + 1) ↦ Pi.single i (1 : ZMod (2 * (n + 1))))
      (fun g ↦ β * f g) Finset.univ := wilsonPartition_pos hφ hφc
  have hZeq : ENNReal.ofReal (wilsonPartition ν
      (fun i : Fin (d + 1) ↦ Pi.single i (1 : ZMod (2 * (n + 1)))) (fun g ↦ β * f g) Finset.univ) =
      ∫⁻ V, W V ∂(Measure.pi fun _ ↦ ν) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_wilsonWeight (ν := ν)
      (e := fun i : Fin (d + 1) ↦ Pi.single i (1 : ZMod (2 * (n + 1)))) (P := Finset.univ) hφ hφc)
      (Eventually.of_forall fun V ↦ (wilsonWeight_pos _ (fun g ↦ β * f g) Finset.univ V).le)
  rw [wilsonMeasure, withDensity_apply _ hV, ← hZeq]
  simp_rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
  exact (lintegral_mul_const _ hW).symm

end TorusGibbs

/-! ### The torus-first states are Gibbs states -/

section GibbsHalf

open Potential

variable [TopologicalSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- **On the bonds of the cube, the lifted Wilson law of the torus is the Wilson Gibbs distribution
with periodic boundary condition** (Georgii (4.20)(2)): for every event `A` seen in the bonds of
`Λ(N)`, `N = n + 1`, and every boundary condition `ω`,
`γ^{Φ̃}_{Λ(N)}(A|ω) = μ̃_{2N}(A)`, `Φ̃` the periodic modification of the Wilson potential over the
bonds of `Λ(N)` and `μ̃_{2N}` the lifted law of the torus `(ℤ/2N)^{d+1}` (`wilsonTorusLift`). -/
theorem gibbsSpecification_periodicModification_wilsonPotential_apply
    (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) (n : ℕ)
    [IsPotential (periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) ρ) (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) ρ) (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor)]
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)
    {A : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      G) (linkBox (ι := Fin (d + 1)) (d + 1) n : Set (LatticeLink (Fin (d + 1) → ℤ)
        (Fin (d + 1))))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (wilsonPotential
        (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) (linkBox (d + 1) n) (linkTorus (d + 1) n)
        linkLexAnchor) ν β (linkBox (d + 1) n) ω A =
      wilsonTorusLift (ρ : G →* unitaryGroup n' ℂ) ν β d (n + 1) A := by
  have hAm : MeasurableSet A :=
    cylinderEvents_le_pi (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G) _ hA
  rw [gibbsSpecification_periodicModification_plaquettePotential_apply ν β
      (wilsonEnergy ρ).continuous.measurable (fun g ↦ by
        simpa [Real.norm_eq_abs] using (wilsonEnergy ρ).norm_coe_le_norm g) n ω hA,
    wilsonTorusLift_eq_map, Measure.map_apply (measurable_linkPeriodicPullback _) hAm,
    wilsonTorusMeasure_eq_wilsonMeasure]
  rfl

/-- **The torus-first Wilson states are Gibbs states** (Georgii Example (4.20)(2) on the bonds of
`ℤ^{d+1}`): for sides `N m → ∞`, every cluster point, in the topology of local convergence, of
the lifted Wilson laws `wilsonTorusLift ρ ν β d (N m)` of the tori `(ℤ/2N_m)^{d+1}` is a Gibbs
measure of the Wilson specification `γ^{β, ρ}` on the bonds of `ℤ^{d+1}`, for every continuous
unitary representation `ρ` of a topological gauge group, every probability prior `ν` and every
real `β`. The proof: on the bonds of the cube `Λ(N)` the lifted torus law is the Gibbs
distribution with periodic boundary condition of the Wilson potential
(`gibbsSpecification_periodicModification_wilsonPotential_apply`), the cubes exhaust the bonds,
and the cluster points of the periodic-boundary net are Gibbs measures for a potential invariant
under the translations, which act freely on the bonds
(`mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift`). -/
theorem wilsonGZero_subset_GP (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] (β : ℝ) (d : ℕ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    wilsonGZero (ρ : G →* unitaryGroup n' ℂ) ν β d N ⊆
      GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) := by
  intro μ hμ
  obtain ⟨μs, hμs, hcp⟩ := hμ
  have hπ : ∀ m, IsTorusReduction (piPeriods fun _ : Fin (d + 1) ↦ intBoxLen (N m - 1))
      (linkBox (d + 1) (N m - 1)) (linkTorus (ι := Fin (d + 1)) (d + 1) (N m - 1)) :=
    fun m ↦ isTorusReduction_linkTorus (d + 1) (N m - 1)
  have ha := isEquivariantAnchor_linkLexAnchor (d := d + 1) (ι := Fin (d + 1))
  have hΦ : ∀ v : Fin (d + 1) → ℤ,
      Potential.map (actionShift G v) (wilsonPotential (fun i : Fin (d + 1) ↦
        Pi.single i (1 : ℤ)) ρ) = wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ :=
    fun v ↦ map_actionShift_plaquettePotential _ _ v
  have hΔ : Tendsto (fun m ↦ linkBox (ι := Fin (d + 1)) (d + 1) (N m - 1)) atTop atTop :=
    tendsto_linkBox_atTop.comp ((tendsto_sub_atTop_nat 1).comp hN)
  have instP := fun m ↦ isPotential_periodicModification_of_map_actionShift
    (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) (hπ m) ha hΦ
  have instS := fun m ↦ isAbsolutelySummable_periodicModification_of_map_actionShift
    (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) (hπ m) ha hΦ
  refine mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift ν β hπ ha hΦ hΔ
    (fun _ ↦ ⟨Measure.infinitePi fun _ ↦ ν, inferInstance⟩) ?_
  refine mapClusterPt_of_tendsto_real_sub hcp fun A hA ↦ ?_
  obtain ⟨Λ, hAΛ⟩ := mem_localEvents_iff_cylinderEvents.1 hA
  have hAm : MeasurableSet A := .of_mem_measurableCylinders hA
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hΔ.eventually (eventually_ge_atTop Λ), hN.eventually (eventually_ge_atTop 1)]
    with m hmΛ hm1
  have hAd : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ)
      (Fin (d + 1)) ↦ G) (linkBox (ι := Fin (d + 1)) (d + 1) (N m - 1) :
        Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A :=
    cylinderEvents_mono (Finset.coe_subset.2 hmΛ) A hAΛ
  have hkey : ∀ ω, gibbsSpecificationOfAbsolutelySummable
      (Φ := periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ)
        (linkBox (d + 1) (N m - 1)) (linkTorus (d + 1) (N m - 1)) linkLexAnchor)
      ν β (linkBox (d + 1) (N m - 1)) ω A = (μs m : Measure _) A := by
    intro ω
    rw [hμs m, gibbsSpecification_periodicModification_wilsonPotential_apply ρ ν β (N m - 1) ω hAd,
      Nat.sub_add_cancel hm1]
  have hbind : (((gibbsSpecificationOfAbsolutelySummable
      (Φ := periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ)
        (linkBox (d + 1) (N m - 1)) (linkTorus (d + 1) (N m - 1)) linkLexAnchor) ν β).bindPM
        (linkBox (d + 1) (N m - 1)) ⟨Measure.infinitePi fun _ ↦ ν, inferInstance⟩ :
          ProbabilityMeasure _) : Measure _) A = (μs m : Measure _) A := by
    refine (Measure.bind_apply hAm ((gibbsSpecificationOfAbsolutelySummable
      (Φ := periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ)
        (linkBox (d + 1) (N m - 1)) (linkTorus (d + 1) (N m - 1)) linkLexAnchor)
          ν β).measurable_kernel_toMeasure _).aemeasurable).trans ?_
    refine (lintegral_congr hkey).trans ?_
    rw [lintegral_const]
    have h1 : (Measure.infinitePi fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ ν)
        Set.univ = 1 := measure_univ
    exact (congrArg (fun x ↦ (μs m : Measure _) A * x) h1).trans (mul_one _)
  change (0 : ℝ) = _ - _
  rw [measureReal_def, measureReal_def]
  exact (sub_eq_zero.2 (congrArg ENNReal.toReal hbind).symm).symm

/-- **YM3_I Proposition IV-14-16, Gibbs half, for the torus-first states** (`YM3/YM3_I.tex`
L73268–73273, upstream `5d883a6`): for `SU(n)`, every probability prior `μ` (the Haar probability
in the source), every real `β` and sides `N m → ∞`, the torus-first states — the cluster points of
the lifted Wilson laws of the tori `(ℤ/2N_m)^{d+1}` at coupling `β / n` — are Gibbs states of the
Wilson action `β ∑_p a_p` on the bonds of `ℤ^{d+1}` (`wilsonGibbsStates`). READING: the source
closes in the weak topology of laws, `wilsonGZero` in the topology of local convergence
(Divergences SPEC-YM3-B-C). -/
theorem wilsonGZero_subset_wilsonGibbsStates {n : ℕ}
    (μ : Measure (Matrix.specialUnitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ] (β : ℝ) (d : ℕ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    wilsonGZero Matrix.specialUnitaryGroup.toUnitary μ (β / n) d N ⊆
      wilsonGibbsStates (d + 1) μ β :=
  wilsonGZero_subset_GP (specialUnitaryRep n) μ (β / n) d hN

end GibbsHalf

end LatticeGauge
