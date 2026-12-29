/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AnchoredChain
public import GibbsMeasure.Model.LatticeGauge.WilsonTorusLimit
public import GibbsMeasure.Potential.LowerTangent
public import GibbsMeasure.Specification.Pressure

/-!
# The pressure of a transfer perturbation

YM4/LP §5 "The transfer kernel" (`YM4/LP/YM4_LP.tex` L767–803, upstream `58f1e2e`): for a
periodic Wilson DLR state `ν` on the bonds of `ℤ^{d+1}` and a local perturbation
`φ_Ξ = log (k_Ξ / C_𝓑)` of the transfer kernel at a spatial block `𝓑`, read on the lower array of
the block and the upper array transported by the time links (`transportedPair`),
`ν(φ_Ξ) ≤ 0` (L803).

* `transportedPair_linkPeriodicPullback`, `transportedPair_linkShift`: the pair of the periodic
  continuation of a torus field is the pair of the torus field at the reduced bonds; the pair of a
  translated field is the pair at the translated bonds.
* `integral_prod_wilsonTorusLift_le_one` (**LP's (eq:lp-transfer-contraction) read on the
  bonds of `ℤ^{d+1}`**): for anchors `A` in the cube `Λ(N)` whose translated blocks are disjoint
  copies in their layers, `∫ ∏_{a ∈ A} e^{φ}(pair (τ_a U)) dμ̃_{2N} ≤ 1` for the lifted torus law
  (`abs_integral_wilsonTorusWeight_mul_prod_anchored_le`, Model/LatticeGauge/AnchoredChain).
* `integral_bindPM_eq_integral_wilsonTorusLift`: the periodic-boundary Gibbs law of the cube and
  the lifted torus law have the same integrals on the functions of the bonds of the cube
  (`gibbsSpecification_periodicModification_wilsonPotential_apply`).
* `tail_wilsonPotential_linkBox_le` (the Van Hove estimate for the plaquettes on the bond cubes):
  `tail(Λ(n+1), Λ(n+1)) ≤ c (|bonds of Λ(n+1)| - |bonds of Λ(n)|)`.
* `card_mul_integral_le_tail`: at anchors in `Λ(N)` under which `ν` is invariant,
  `|A| ν(φ) ≤ 4 |β| tail(Λ(N), Λ(N))` (the lower tangent, Lemma `lem:lp-lower-tangent`, at
  `∑_{a ∈ A} φ ∘ τ_a`).
* `integral_transportedPair_le_zero` (**L803**): `ν(φ) ≤ 0` for every periodic Wilson DLR state,
  for the perturbations `φ = log (K / C_𝓑)` with `K` an orthogonal feature limit over `C_𝓑`
  (LP's `φ_Ξ` for the `Ξ` acting on finitely many features by orthogonal matrices, which contain
  the `Ξ_ε = e^{εD}` of L815–837); LP's general bounded `Ξ` (L767–779) is not formalized
  (Divergences GIBBS-PERIODIC-LP).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Filter Matrix
open scoped Topology

namespace LatticeGauge

/-! ### Pairs under the periodic continuation and the translations -/

section Pullback

variable {G B : Type*} [Group G] {d : ℕ}

/-- The reduction of `x + e_i` modulo `N` is the reduction of `x` plus `e_i`. -/
theorem intCast_add_single (N : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (fun k ↦ (((x + Pi.single i (1 : ℤ) : Fin d → ℤ) k : ℤ) : ZMod N)) =
      (fun k ↦ ((x k : ℤ) : ZMod N)) + Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst h
    simp
  · simp [h]

/-- **The pair of the periodic continuation** of a torus field is the pair of the torus field at
the reduced bonds. -/
theorem transportedPair_linkPeriodicPullback (N : ℕ) (μ : Fin d)
    (bond : B → LatticeLink (Fin d → ℤ) (Fin d))
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond (linkPeriodicPullback N U) =
      transportedPair (Pi.single · 1) μ
        (fun b ↦ ⟨fun k ↦ ((bond b).site k : ZMod (2 * N)), (bond b).dir⟩) U := by
  refine Prod.ext (funext fun b ↦ rfl) (funext fun b ↦ ?_)
  simp only [transportedPair, linkPeriodicPullback, intCast_add_single]

/-- **The pair of a translated field** is the pair at the translated bonds. -/
theorem transportedPair_linkShift (μ : Fin d) (bond : B → LatticeLink (Fin d → ℤ) (Fin d))
    (a : Fin d → ℤ) (U : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond (linkShift a U) =
      transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
        (fun b ↦ ⟨(bond b).site + a, (bond b).dir⟩) U := by
  refine Prod.ext (funext fun b ↦ rfl) (funext fun b ↦ ?_)
  simp only [transportedPair, linkShift, add_right_comm _ _ a]

/-- The reduction modulo `N` is additive. -/
theorem intCast_add_apply (N : ℕ) (x a : Fin d → ℤ) :
    (fun k ↦ (((x + a) k : ℤ) : ZMod N)) =
      (fun k ↦ ((x k : ℤ) : ZMod N)) + fun k ↦ ((a k : ℤ) : ZMod N) := by
  funext k
  simp

/-- **The cube is a fundamental domain, coordinatewise**: two integers of `[-(n+1), n+1)` with the
same reduction modulo `2(n+1)` are equal. -/
theorem eq_of_intCast_eq {n : ℕ} {x y : ℤ}
    (hx : x ∈ Finset.Ico (Potential.intBoxLeft n) (Potential.intBoxLeft n + Potential.intBoxLen n))
    (hy : y ∈ Finset.Ico (Potential.intBoxLeft n) (Potential.intBoxLeft n + Potential.intBoxLen n))
    (h : (x : ZMod (2 * (n + 1))) = y) : x = y := by
  have := latticeToTorus_injOn_latticeBox (d := 1) (n := n)
    (Potential.mem_latticeBox.2 fun _ ↦ hx) (Potential.mem_latticeBox.2 fun _ ↦ hy)
    (funext fun _ ↦ h)
  exact congrFun this 0

end Pullback

/-! ### The contraction bound read on the bonds of `ℤ^{d+1}` -/

section Lift

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {n' : Type} [Fintype n'] [DecidableEq n'] (ρ : G →* unitaryGroup n' ℂ) {d : ℕ}

/-- **The contraction bound (eq:lp-transfer-contraction) read on the bonds of `ℤ^{d+1}`** (YM4/LP
L780–800): let the bonds `bond b` of a block lie in the layer `x_μ = 0` and point in spatial
directions, and let `A` be a set of anchors in the cube `Λ(N)`, `N = n + 1`, with the translated
blocks in `Λ(N)` and disjoint copies in their layers (`hA`: two translated bonds of the same
direction with the same spatial site belong to anchors with the same spatial part and are the same
bond of the block). For a bounded measurable block kernel `K` which is an orthogonal feature limit
over the Wilson block kernel `C_𝓑` (`β ≥ 0`) and `F = K / C_𝓑`, the lifted torus law `μ̃_{2N}`
satisfies
`∫ ∏_{a ∈ A} F(pair (τ_a U)) dμ̃_{2N} ≤ 1`: LP's `Z_s(φ_Ξ) / Z_s(0) ≤ 1`, `F = e^{φ_Ξ}`. -/
theorem integral_prod_wilsonTorusLift_le_one
    (hρ : ∀ i j, Measurable fun g ↦ (ρ g : Matrix n' n' ℂ) i j) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (μ : Fin (d + 1)) {B : Type} [Fintype B]
    (bond : B → LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))
    (hbond : ∀ b, (bond b).site μ = 0 ∧ (bond b).dir ≠ μ) (A : Finset (Fin (d + 1) → ℤ))
    (hAbox : ∀ a ∈ A, a ∈ Potential.latticeBox (d + 1) n)
    (hbox : ∀ a ∈ A, ∀ b, (bond b).site + a ∈ Potential.latticeBox (d + 1) n)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ∀ b b', (bond b).dir = (bond b').dir →
      (∀ j, ((bond b).site + a) (μ.succAbove j) = ((bond b').site + a') (μ.succAbove j)) →
        (∀ j, a (μ.succAbove j) = a' (μ.succAbove j)) ∧ b = b')
    {K F : (B → G) × (B → G) → ℝ} (hKm : Measurable K) {c : ℝ} (hKb : ∀ q, |K q| ≤ c)
    (hK : HasOrthogonalFeatureLimit (fun (_ : Unit) x y ↦ K (x, y))
      fun x y ↦ ∏ b, bondWeight ρ β (y b * (x b)⁻¹))
    (hF : ∀ q, F q * ∏ b, bondWeight ρ β (q.2 b * (q.1 b)⁻¹) = K q) :
    ∫ U, ∏ a ∈ A, F (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond (linkShift a U))
      ∂wilsonTorusLift ρ ν β d (n + 1) ≤ 1 := by
  classical
  have hCpos : ∀ q : (B → G) × (B → G), 0 < ∏ b, bondWeight ρ β (q.2 b * (q.1 b)⁻¹) :=
    fun q ↦ Finset.prod_pos fun b _ ↦ bondWeight_pos ρ β _
  have hFm : Measurable F := by
    have hFe : F = fun q ↦ K q / ∏ b, bondWeight ρ β (q.2 b * (q.1 b)⁻¹) := funext fun q ↦ by
      rw [← hF q, mul_div_cancel_right₀ _ (hCpos q).ne']
    rw [hFe]
    exact hKm.div (measurable_prod_bondWeight_uncurry ρ hρ β Finset.univ)
  have hgm : Measurable fun U : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
      ∏ a ∈ A, F (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond (linkShift a U)) :=
    Finset.measurable_prod _ fun a _ ↦
      hFm.comp ((measurable_transportedPair _ _ _).comp (measurable_linkShift a))
  set bondT : B → LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)) :=
    fun b ↦ ⟨latticeToTorus n (bond b).site, (bond b).dir⟩ with hbondT
  have hinj : Set.InjOn (latticeToTorus n) (A : Set (Fin (d + 1) → ℤ)) :=
    fun a ha a' ha' h ↦ latticeToTorus_injOn_latticeBox (hAbox a ha) (hAbox a' ha') h
  have hpair : ∀ (V : LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)) → G)
      (a : Fin (d + 1) → ℤ), transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond
      (linkShift a (linkPeriodicPullback (n + 1) V)) = transportedPair (Pi.single · 1) μ
        (fun b ↦ ⟨(bondT b).site + latticeToTorus n a, (bondT b).dir⟩) V := by
    intro V a
    rw [transportedPair_linkShift, transportedPair_linkPeriodicPullback]
    refine congrArg (fun bd ↦ transportedPair (Pi.single · 1) μ bd V) (funext fun b ↦ ?_)
    exact congrArg (fun s ↦ (⟨s, (bond b).dir⟩ :
      LatticeLink (Fin (d + 1) → ZMod (2 * (n + 1))) (Fin (d + 1)))) (intCast_add_apply _ _ _)
  have hbondT' : ∀ b, (bondT b).site μ = 0 ∧ (bondT b).dir ≠ μ := fun b ↦
    ⟨by simp [hbondT, latticeToTorus_apply, (hbond b).1], (hbond b).2⟩
  have hAT : ∀ α ∈ A.image (latticeToTorus n), ∀ α' ∈ A.image (latticeToTorus n), ∀ b b',
      (bondT b).dir = (bondT b').dir →
      (∀ j, ((bondT b).site + α) (μ.succAbove j) = ((bondT b').site + α') (μ.succAbove j)) →
        (∀ j, α (μ.succAbove j) = α' (μ.succAbove j)) ∧ b = b' := by
    intro α hα α' hα' b b' hd hsp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hα
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hα'
    have hsp' : ∀ j, ((bond b).site + a) (μ.succAbove j) = ((bond b').site + a') (μ.succAbove j) :=
      fun j ↦ eq_of_intCast_eq (n := n) (Potential.mem_latticeBox.1 (hbox a ha b) _)
        (Potential.mem_latticeBox.1 (hbox a' ha' b') _) (by
          have := hsp j
          simp only [hbondT, Pi.add_apply, latticeToTorus_apply] at this
          simp only [Pi.add_apply, Int.cast_add]
          exact this)
    obtain ⟨h1, h2⟩ := hA a ha a' ha' b b' hd hsp'
    exact ⟨fun j ↦ by simp only [latticeToTorus_apply, h1 j], h2⟩
  have key := abs_integral_wilsonTorusWeight_mul_prod_anchored_le ρ hρ ν hβ n μ bondT hbondT'
    (A.image (latticeToTorus n)) hAT hKm hKb hK hF
  have hZ := wilsonTorusPartition_pos (d := d) (N := n + 1) (ν := ν) ρ hρ β
  rw [wilsonTorusLift_eq_map, integral_map (measurable_linkPeriodicPullback _).aemeasurable
    hgm.aestronglyMeasurable, integral_wilsonTorusMeasure ρ hρ]
  have hint : ∀ V, (wilsonTorusWeight ρ β V / wilsonTorusPartition ρ ν β d (n + 1)) •
      ∏ a ∈ A, F (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond
        (linkShift a (linkPeriodicPullback (n + 1) V))) =
      (wilsonTorusWeight ρ β V * ∏ α ∈ A.image (latticeToTorus n), F (transportedPair
        (Pi.single · 1) μ (fun b ↦ ⟨(bondT b).site + α, (bondT b).dir⟩) V)) /
          wilsonTorusPartition ρ ν β d (n + 1) := by
    intro V
    rw [smul_eq_mul, Finset.prod_image hinj]
    simp only [hpair]
    ring
  simp only [hint]
  rw [integral_div, div_le_one hZ]
  exact (le_abs_self _).trans key

end Lift

/-! ### The periodic-boundary law on the functions of the bonds of a cube -/

section Cylinder

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {n' : Type*} [Fintype n'] [DecidableEq n'] {d : ℕ}

/-- **The periodic-boundary Gibbs law of a cube integrates the functions of its bonds as the lifted
torus law** (`gibbsSpecification_periodicModification_wilsonPotential_apply`): for every
probability `μ₀` and every function `f` of the bonds of `Λ(N)`, `N = n + 1`,
`∫ f d(μ₀ γ^{Φ̃}_{Λ(N)}) = ∫ f dμ̃_{2N}`. -/
theorem integral_bindPM_eq_integral_wilsonTorusLift (ρ : G →ₜ* unitaryGroup n' ℂ)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) (n : ℕ)
    [IsPotential (periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) ρ) (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦
      Pi.single i (1 : ℤ)) ρ) (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor)]
    (μ₀ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    {f : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ}
    (hf : StronglyMeasurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ)
      (Fin (d + 1)) ↦ G) (linkBox (ι := Fin (d + 1)) (d + 1) n : Set (LatticeLink (Fin (d + 1) → ℤ)
        (Fin (d + 1))))] f) :
    ∫ U, f U ∂(((gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification
        (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) (linkBox (d + 1) n)
        (linkTorus (d + 1) n) linkLexAnchor) ν β).bindPM (linkBox (d + 1) n) μ₀ :
          ProbabilityMeasure _) : Measure _) =
      ∫ U, f U ∂wilsonTorusLift (ρ : G →* unitaryGroup n' ℂ) ν β d (n + 1) := by
  have hle : cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G)
      (linkBox (ι := Fin (d + 1)) (d + 1) n : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) ≤
        MeasurableSpace.pi := cylinderEvents_le_pi
  have htrim : (((gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification
      (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) (linkBox (d + 1) n)
      (linkTorus (d + 1) n) linkLexAnchor) ν β).bindPM (linkBox (d + 1) n) μ₀ :
        ProbabilityMeasure _) : Measure _).trim hle =
      (wilsonTorusLift (ρ : G →* unitaryGroup n' ℂ) ν β d (n + 1)).trim hle := by
    refine @Measure.ext _ (cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ)
      (Fin (d + 1)) ↦ G) (linkBox (ι := Fin (d + 1)) (d + 1) n :
        Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))) _ _ fun S hS ↦ ?_
    rw [trim_measurableSet_eq hle hS, trim_measurableSet_eq hle hS, Specification.coe_bindPM,
    Measure.bind_apply (hle S hS) ((gibbsSpecificationOfAbsolutelySummable (Φ :=
      periodicModification (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ)
        (linkBox (d + 1) n) (linkTorus (d + 1) n) linkLexAnchor) ν β).measurable_kernel_toMeasure
          _).aemeasurable]
    refine (lintegral_congr fun ω ↦
      gibbsSpecification_periodicModification_wilsonPotential_apply ρ ν β n ω hS).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  rw [integral_trim hle hf, htrim]
  exact (integral_trim hle hf).symm

end Cylinder

/-! ### The boundary term of the Wilson potential on the cubes -/

section Tail

variable {G : Type*} [Group G] [MeasurableSpace G] {n' : Type*} [Fintype n'] [DecidableEq n']
  {D : ℕ}

/-- The sites of two links of a plaquette differ by at most one in every coordinate. -/
theorem site_le_site_add_one_of_mem_links {p : LatticePlaquette (Fin D → ℤ) (Fin D)}
    {l l' : LatticeLink (Fin D → ℤ) (Fin D)} (hl : l ∈ p.links fun i ↦ Pi.single i (1 : ℤ))
    (hl' : l' ∈ p.links fun i ↦ Pi.single i (1 : ℤ)) (k : Fin D) : l'.site k ≤ l.site k + 1 := by
  have h : ∀ l ∈ p.links (fun i ↦ Pi.single i (1 : ℤ)),
      p.site k ≤ l.site k ∧ l.site k ≤ p.site k + 1 := by
    intro l hl
    rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;>
      simp only [Pi.add_apply, Pi.single_apply] <;> omega
  have h1 := h l hl
  have h2 := h l' hl'
  omega

/-- **The plaquettes through a link deep in a cube have all their links in the next cube.** -/
theorem links_subset_linkBox_succ {n : ℕ} {l : LatticeLink (Fin D → ℤ) (Fin D)}
    (hl : l.site ∈ Potential.latticeBox D n) {p : LatticePlaquette (Fin D → ℤ) (Fin D)}
    (hlp : l ∈ p.links fun i ↦ Pi.single i (1 : ℤ)) :
    p.links (fun i ↦ Pi.single i (1 : ℤ)) ⊆ linkBox D (n + 1) := by
  intro l' hl'
  rw [mem_linkBox, Potential.mem_latticeBox]
  intro k
  have h := Potential.mem_latticeBox.1 hl k
  have h1 := site_le_site_add_one_of_mem_links hlp hl' k
  have h2 := site_le_site_add_one_of_mem_links hl' hlp k
  simp only [Finset.mem_Ico, Potential.intBoxLeft, Potential.intBoxLen] at h ⊢
  push_cast at h ⊢
  omega

theorem linkBox_subset_linkBox_succ (n : ℕ) :
    linkBox (ι := Fin D) D n ⊆ linkBox D (n + 1) := by
  intro l hl
  rw [mem_linkBox, Potential.mem_latticeBox] at hl ⊢
  intro k
  have h := hl k
  simp only [Finset.mem_Ico, Potential.intBoxLeft, Potential.intBoxLen] at h ⊢
  push_cast at h ⊢
  omega

/-- **No tail at a link deep in a cube**: every plaquette through a link of `Λ(n)` lies in the
bonds of `Λ(n + 1)`. -/
theorem tailWeight_wilsonPotential_linkBox_singleton_eq_zero [TopologicalSpace G]
    (ρ : G →ₜ* unitaryGroup n' ℂ) {n : ℕ} {l : LatticeLink (Fin D → ℤ) (Fin D)}
    (hl : l.site ∈ Potential.latticeBox D n) :
    (wilsonPotential (fun i : Fin D ↦ Pi.single i (1 : ℤ)) ρ).tailWeight (linkBox D (n + 1))
      {l} = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun A ↦ ?_
  by_cases hA : A ∈ {A : Finset (LatticeLink (Fin D → ℤ) (Fin D)) |
      ¬ Disjoint A {l} ∧ ¬ A ⊆ linkBox D (n + 1)}
  · rw [Set.indicator_of_mem hA]
    refine ENNReal.iSup_eq_zero.2 fun η ↦ ?_
    by_contra hne
    have h0 : ofLocal (LatticePlaquette.links fun i : Fin D ↦ Pi.single i (1 : ℤ))
        (fun p U ↦ wilsonEnergy ρ (plaquetteHolonomy (fun i : Fin D ↦ Pi.single i (1 : ℤ)) U p))
          A ≠ 0 := fun h ↦ hne (by
      change ‖ofLocal (LatticePlaquette.links fun i : Fin D ↦ Pi.single i (1 : ℤ))
        (fun p U ↦ wilsonEnergy ρ (plaquetteHolonomy (fun i : Fin D ↦ Pi.single i (1 : ℤ)) U p))
          A η‖ₑ = 0
      rw [h]
      simp)
    obtain ⟨p, rfl⟩ := exists_supp_eq_of_ofLocal_ne_zero h0
    have hlp : l ∈ p.links fun i ↦ Pi.single i (1 : ℤ) := by
      have := hA.1
      rwa [Finset.disjoint_singleton_right, not_not] at this
    exact hA.2 (links_subset_linkBox_succ hl hlp)
  · exact Set.indicator_of_notMem hA _

/-- The bonds of the cube `Λ(n)`: `D (2(n+1))^D` of them. -/
theorem card_linkBox (n : ℕ) : (linkBox (ι := Fin D) D n).card = (2 * (n + 1)) ^ D * D := by
  rw [linkBox, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Potential.latticeBox, Potential.piBox, Fintype.card_piFinset]
  simp only [Int.card_Ico, add_sub_cancel_left, Potential.intBoxLen, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1

/-- **The boundary term of the Wilson potential on the cubes** (Van Hove for the plaquettes):
`tail(Λ(n+1), Λ(n+1)) ≤ c (|bonds of Λ(n+1)| - |bonds of Λ(n)|)`, `c` the sum of the norms of the
potential at the bonds from the origin (every plaquette through a bond of `Λ(n)` lies in the bonds
of `Λ(n+1)`, and the norm is translation invariant). -/
theorem tail_wilsonPotential_linkBox_le [TopologicalSpace G] [MeasurableInv G]
    (ρ : G →ₜ* unitaryGroup n' ℂ) (n : ℕ) :
    (wilsonPotential (fun i : Fin D ↦ Pi.single i (1 : ℤ)) ρ).tail (linkBox D (n + 1))
        (linkBox D (n + 1)) ≤
      (∑ i : Fin D, ((wilsonPotential (fun i : Fin D ↦ Pi.single i (1 : ℤ)) ρ).normAt
        ⟨0, i⟩).toReal) *
        (((linkBox (ι := Fin D) D (n + 1)).card : ℝ) - (linkBox (ι := Fin D) D n).card) := by
  classical
  set Φ := wilsonPotential (fun i : Fin D ↦ Pi.single i (1 : ℤ)) ρ with hΦ
  set c := ∑ i : Fin D, (Φ.normAt ⟨0, i⟩).toReal with hc
  have hinv : ∀ l : LatticeLink (Fin D → ℤ) (Fin D), Φ.normAt l = Φ.normAt ⟨0, l.dir⟩ := by
    intro l
    have h := normAt_map (actionShift G l.site) Φ ⟨0, l.dir⟩
    rw [hΦ, map_actionShift_plaquettePotential] at h
    rw [← h]
    congr 1
    change l = l.site +ᵥ (⟨0, l.dir⟩ : LatticeLink (Fin D → ℤ) (Fin D))
    exact LatticeLink.ext (by simp) rfl
  have hnorm : ∀ l : LatticeLink (Fin D → ℤ) (Fin D), (Φ.normAt l).toReal ≤ c := fun l ↦ by
    rw [hinv]
    exact Finset.single_le_sum (f := fun i ↦ (Φ.normAt ⟨0, i⟩).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ l.dir)
  have hsub : linkBox (ι := Fin D) D n ⊆ linkBox D (n + 1) := linkBox_subset_linkBox_succ n
  have hne : ∀ l, Φ.tailWeight (linkBox D (n + 1)) {l} ≠ ⊤ := fun l ↦ tailWeight_ne_top _ _
  calc Φ.tail (linkBox D (n + 1)) (linkBox D (n + 1))
      = (Φ.tailWeight (linkBox D (n + 1)) (linkBox D (n + 1))).toReal := rfl
    _ ≤ (∑ l ∈ linkBox D (n + 1), Φ.tailWeight (linkBox D (n + 1)) {l}).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun l _ ↦ hne l) (tailWeight_self_le_sum _)
    _ = ∑ l ∈ linkBox D (n + 1), (Φ.tailWeight (linkBox D (n + 1)) {l}).toReal :=
        ENNReal.toReal_sum fun l _ ↦ hne l
    _ = ∑ l ∈ linkBox D (n + 1) \ linkBox D n, (Φ.tailWeight (linkBox D (n + 1)) {l}).toReal := by
        rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero (s := linkBox D n) fun l hl ↦ by
          rw [tailWeight_wilsonPotential_linkBox_singleton_eq_zero ρ (mem_linkBox.1 hl),
            ENNReal.toReal_zero], add_zero]
    _ ≤ ∑ _l ∈ linkBox D (n + 1) \ linkBox D n, c := Finset.sum_le_sum fun l _ ↦
        (ENNReal.toReal_mono (IsAbsolutelySummable.normAt_ne_top _)
          (tailWeight_singleton_le_normAt _ l)).trans (hnorm l)
    _ = c * (((linkBox (ι := Fin D) D (n + 1)).card : ℝ) - (linkBox (ι := Fin D) D n).card) := by
        rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_le_card hsub)]
        ring

end Tail

/-! ### The pressure comparison at finitely many anchors -/

section Anchors

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {n' : Type} [Fintype n'] [DecidableEq n'] {d : ℕ}

/-- **The pressure comparison at finitely many anchors** (YM4/LP L803, with the lower tangent of
Lemma `lem:lp-lower-tangent` L587–626): for a Wilson DLR state `ν` invariant under the
translations by the anchors `a ∈ A`, a transfer perturbation `φ = log (K / C_𝓑)` of the block
(`K` an orthogonal feature limit over the Wilson block kernel `C_𝓑`, `β ≥ 0`) and anchors in the
cube `Λ(N)`, `N = n + 1`, whose translated blocks lie with their time links in `Λ(N)` and are
disjoint copies in their layers,
`|A| ν(φ(pair U)) ≤ 4 |β| tail(Λ(N), Λ(N))`: the lower tangent of the periodic-boundary law
(`Potential.sub_le_log_integral_exp_periodicModification`) at `∑_{a ∈ A} φ(pair (τ_a U))`, whose
exponential moment under the lifted torus law is at most `1`
(`integral_prod_wilsonTorusLift_le_one`), and `ν(φ(pair (τ_a U))) = ν(φ(pair U))`. -/
theorem card_mul_integral_le_tail (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (n : ℕ) (μ : Fin (d + 1)) {B : Type} [Fintype B]
    (bond : B → LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))
    (hbond : ∀ b, (bond b).site μ = 0 ∧ (bond b).dir ≠ μ) (A : Finset (Fin (d + 1) → ℤ))
    (hper : ∀ a ∈ A, (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
      (linkShift a) = μG)
    (hAbox : ∀ a ∈ A, a ∈ Potential.latticeBox (d + 1) n)
    (hbox : ∀ a ∈ A, ∀ b, (bond b).site + a ∈ Potential.latticeBox (d + 1) n ∧
      (bond b).site + a + Pi.single μ 1 ∈ Potential.latticeBox (d + 1) n ∧
      (bond b).site + a + Pi.single (bond b).dir 1 ∈ Potential.latticeBox (d + 1) n)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ∀ b b', (bond b).dir = (bond b').dir →
      (∀ j, ((bond b).site + a) (μ.succAbove j) = ((bond b').site + a') (μ.succAbove j)) →
        (∀ j, a (μ.succAbove j) = a' (μ.succAbove j)) ∧ b = b')
    {K φ : (B → G) × (B → G) → ℝ} (hKm : Measurable K) {c : ℝ} (hKb : ∀ q, |K q| ≤ c)
    (hK : HasOrthogonalFeatureLimit (fun (_ : Unit) x y ↦ K (x, y))
      fun x y ↦ ∏ b, bondWeight (ρ : G →* unitaryGroup n' ℂ) β (y b * (x b)⁻¹))
    (hφm : Measurable φ) {cφ : ℝ} (hφb : ∀ q, |φ q| ≤ cφ)
    (hφ : ∀ q, Real.exp (φ q) *
      ∏ b, bondWeight (ρ : G →* unitaryGroup n' ℂ) β (q.2 b * (q.1 b)⁻¹) = K q) :
    A.card * ∫ U, φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U)
        ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
      4 * |β| * (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ).tail
        (linkBox (d + 1) n) (linkBox (d + 1) n) := by
  classical
  have hρm : ∀ i j, Measurable fun g ↦ ((ρ : G →* unitaryGroup n' ℂ) g : Matrix n' n' ℂ) i j :=
    fun i j ↦ ((continuous_subtype_val.comp ρ.continuous).matrix_elem i j).measurable
  set Fo : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ := fun U ↦
    ∑ a ∈ A, φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond (linkShift a U)) with hFo
  have hgm : ∀ a, Measurable fun U : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
      φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond (linkShift a U)) := fun a ↦
    hφm.comp ((measurable_transportedPair _ _ _).comp (measurable_linkShift a))
  have hFom : Measurable Fo := Finset.measurable_sum _ fun a _ ↦ hgm a
  have hFob : ∀ U, |Fo U| ≤ A.card * cφ := fun U ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ A, |φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond (linkShift a U))|
        ≤ ∑ _a ∈ A, cφ := Finset.sum_le_sum fun a _ ↦ hφb _
      _ = A.card * cφ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the observable depends only on the bonds of the cube
  have hdep : DependsOn (fun U ↦ Real.exp (1 * Fo U)) (linkBox (ι := Fin (d + 1)) (d + 1) n :
      Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) := by
    intro U U' h
    have hl : ∀ x : Fin (d + 1) → ℤ, x ∈ Potential.latticeBox (d + 1) n → ∀ i,
        U ⟨x, i⟩ = U' ⟨x, i⟩ := fun x hx i ↦ h _ (mem_linkBox.2 hx)
    suffices hs : Fo U = Fo U' by simp only [hs]
    refine Finset.sum_congr rfl fun a ha ↦ congrArg φ ?_
    rw [transportedPair_linkShift, transportedPair_linkShift]
    refine Prod.ext (funext fun b ↦ hl _ (hbox a ha b).1 _) (funext fun b ↦ ?_)
    simp only [transportedPair]
    rw [hl _ (hbox a ha b).1, hl _ (hbox a ha b).2.1, hl _ (hbox a ha b).2.2]
  have hem : Measurable fun U ↦ Real.exp (1 * Fo U) :=
    Real.measurable_exp.comp (measurable_const.mul hFom)
  -- the lower tangent of the periodic-boundary law
  have hπ := isTorusReduction_linkTorus (ι := Fin (d + 1)) (d + 1) n
  have ha := isEquivariantAnchor_linkLexAnchor (d := d + 1) (ι := Fin (d + 1))
  have hΦ : ∀ v : Fin (d + 1) → ℤ, Potential.map (actionShift G v)
      (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) =
        wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ :=
    fun v ↦ map_actionShift_plaquettePotential _ _ v
  have instP := isPotential_periodicModification_of_map_actionShift
    (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) hπ ha hΦ
  have instS := isAbsolutelySummable_periodicModification_of_map_actionShift
    (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) hπ ha hΦ
  have hlt := sub_le_log_integral_exp_periodicModification ν β hπ ha hΦ hμG hFom hFob 1
  rw [integral_bindPM_eq_integral_wilsonTorusLift ρ ν β n μG
    (hem.cylinderEvents_of_dependsOn hdep).stronglyMeasurable] at hlt
  -- the exponential moment under the lifted torus law
  have hle1 : ∫ U, Real.exp (1 * Fo U)
      ∂wilsonTorusLift (ρ : G →* unitaryGroup n' ℂ) ν β d (n + 1) ≤ 1 := by
    have h := integral_prod_wilsonTorusLift_le_one (ρ : G →* unitaryGroup n' ℂ) hρm ν hβ n μ bond
      hbond A hAbox (fun a ha b ↦ (hbox a ha b).1) hA hKm hKb hK (F := fun q ↦ Real.exp (φ q)) hφ
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun U ↦ ?_)) h
    simp only [hFo, one_mul, Real.exp_sum]
  have hlog := Real.log_nonpos (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hle1
  -- the translates have the same expectation
  have hFoint : ∫ U, Fo U ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      A.card * ∫ U, φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U)
        ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
    have hint : ∀ a ∈ A, Integrable (fun U ↦ φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ
        bond (linkShift a U))) (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
      fun a _ ↦ Integrable.of_bound (hgm a).aestronglyMeasurable cφ
        (ae_of_all _ fun U ↦ (Real.norm_eq_abs _).trans_le (hφb _))
    rw [hFo, integral_finsetSum A hint]
    have heq : ∀ a ∈ A, ∫ U, φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond
        (linkShift a U)) ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
        ∫ U, φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U)
          ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := fun a ha ↦ by
      have h := integral_map (μ := (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
        (measurable_linkShift a).aemeasurable ((hφm.comp (measurable_transportedPair (G := G)
          (fun i ↦ Pi.single i (1 : ℤ)) μ bond)).aestronglyMeasurable)
      rw [hper a ha] at h
      exact h.symm
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  linarith [hlt, hlog, hFoint]

end Anchors

/-! ### The pressure of a transfer perturbation is nonpositive -/

section Pressure

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {n' : Type} [Fintype n'] [DecidableEq n'] {d : ℕ}

/-- `(m K + c) / K → m`. -/
theorem tendsto_natCast_mul_add_div_atTop (m c : ℕ) :
    Tendsto (fun K : ℕ ↦ ((m * K + c : ℕ) : ℝ) / K) atTop (𝓝 (m : ℝ)) := by
  have h := (tendsto_const_nhds (x := (m : ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (c : ℝ))
  rw [add_zero] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun K hK ↦ ?_)
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK
  push_cast
  field_simp

/-- `(x / K)^D (2K)^D = (2x)^D` for `K ≠ 0`. -/
theorem div_pow_mul_two_mul_pow {x K : ℝ} (hK : K ≠ 0) (D : ℕ) :
    (x / K) ^ D * (2 * K) ^ D = (2 * x) ^ D := by
  rw [← mul_pow]
  congr 1
  field_simp

/-- The anchors `m' z`, `z ∈ [-K, K)^{d+1}`: their coordinates are multiples of `m'` in
`[-m' K, m' (K - 1)]`, and there are `(2K)^{d+1}` of them. -/
theorem mem_anchorBox {m' K : ℕ} {a : Fin (d + 1) → ℤ}
    (ha : a ∈ (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Ico (-(K : ℤ)) K).image
      fun z ↦ (m' : ℤ) • z) (k : Fin (d + 1)) :
    (m' : ℤ) ∣ a k ∧ -((m' : ℤ) * K) ≤ a k ∧ a k ≤ (m' : ℤ) * K - m' := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
  have hzk := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hz k)
  simp only [Pi.smul_apply, smul_eq_mul]
  have hm : (0 : ℤ) ≤ m' := Nat.cast_nonneg _
  refine ⟨dvd_mul_right _ _, ?_, ?_⟩
  · nlinarith [hzk.1]
  · have : z k ≤ K - 1 := by omega
    nlinarith

theorem card_anchorBox {m' : ℕ} (hm' : m' ≠ 0) (K : ℕ) :
    ((Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Ico (-(K : ℤ)) K).image
      fun z ↦ (m' : ℤ) • z).card = (2 * K) ^ (d + 1) := by
  rw [Finset.card_image_of_injective _ fun z z' h ↦ funext fun k ↦ ?_, Fintype.card_piFinset]
  · simp only [Int.card_Ico, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  · have := congrFun h k
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hm') this

/-- **YM4/LP L803: the pressure comparison**, `ν(φ_Ξ) ≤ 0`. Let `ν` be a periodic Wilson DLR state
on the bonds of `ℤ^{d+1}` (`IsLatticePeriodic`, `β ≥ 0`), let the bonds `bond b` of a finite block
lie in the layer `x_μ = 0` and point in spatial directions, and let `φ = log (K / C_𝓑)` be a bounded
measurable transfer perturbation of the block (`e^{φ} C_𝓑 = K`, `K` bounded measurable and an
orthogonal feature limit over the Wilson block kernel `C_𝓑 = ∏_b e^{β Re tr ρ(y_b x_b⁻¹)}`), read on
the lower array of the block and the upper array transported by the time links
(`transportedPair`). Then `ν(φ) ≤ 0`.

The proof is LP's: the anchors are the points `m' z`, `z ∈ [-K, K)^{d+1}`, of a sublattice of the
period group of `ν` with spacing `m'` larger than the block; the pressure comparison at these
anchors (`card_mul_integral_le_tail`) gives `(2K)^{d+1} ν(φ) ≤ 4|β| tail(Λ(N_K), Λ(N_K))`, and the
boundary term is `O(N_K^d)` (`tail_wilsonPotential_linkBox_le`), `N_K = m' K + R + 1`. The class of
`φ` is LP's `φ_Ξ` for the perturbations `Ξ` acting on finitely many features by orthogonal
matrices, which are those of L815–837 (`Ξ_ε = e^{εD}`); LP's general bounded `Ξ` (L767–779) is
not formalized (Divergences GIBBS-PERIODIC-LP). -/
theorem integral_transportedPair_le_zero (ρ : G →ₜ* unitaryGroup n' ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    (μ : Fin (d + 1)) {B : Type} [Fintype B]
    (bond : B → LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) (hinj : Function.Injective bond)
    (hbond : ∀ b, (bond b).site μ = 0 ∧ (bond b).dir ≠ μ)
    {K φ : (B → G) × (B → G) → ℝ} (hKm : Measurable K) {c : ℝ} (hKb : ∀ q, |K q| ≤ c)
    (hK : HasOrthogonalFeatureLimit (fun (_ : Unit) x y ↦ K (x, y))
      fun x y ↦ ∏ b, bondWeight (ρ : G →* unitaryGroup n' ℂ) β (y b * (x b)⁻¹))
    (hφm : Measurable φ) {cφ : ℝ} (hφb : ∀ q, |φ q| ≤ cφ)
    (hφ : ∀ q, Real.exp (φ q) *
      ∏ b, bondWeight (ρ : G →* unitaryGroup n' ℂ) β (q.2 b * (q.1 b)⁻¹) = K q) :
    ∫ U, φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U)
      ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤ 0 := by
  classical
  obtain ⟨Γ, hΓ, hΓinv⟩ := hper
  set I := ∫ U, φ (transportedPair (fun i ↦ Pi.single i (1 : ℤ)) μ bond U)
    ∂(μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) with hI
  set R : ℕ := Finset.univ.sup fun b : B ↦
    Finset.univ.sup fun k : Fin (d + 1) ↦ ((bond b).site k).natAbs with hRdef
  have hR : ∀ b k, |(bond b).site k| ≤ R := fun b k ↦ by
    have h1 : ((bond b).site k).natAbs ≤ Finset.univ.sup fun k ↦ ((bond b).site k).natAbs :=
      Finset.le_sup (f := fun k ↦ ((bond b).site k).natAbs) (Finset.mem_univ k)
    have h2 : (Finset.univ.sup fun k ↦ ((bond b).site k).natAbs) ≤ R :=
      Finset.le_sup (f := fun b ↦ Finset.univ.sup fun k ↦ ((bond b).site k).natAbs)
        (Finset.mem_univ b)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  set m' : ℕ := Γ.index * (2 * R + 1) with hm'
  have hidx : 1 ≤ Γ.index := Nat.one_le_iff_ne_zero.2 hΓ.index_ne_zero
  have hm'R : 2 * R < m' := by nlinarith
  have hm'0 : m' ≠ 0 := by omega
  set A : ℕ → Finset (Fin (d + 1) → ℤ) := fun K ↦
    (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.Ico (-(K : ℤ)) K).image
      fun z ↦ (m' : ℤ) • z with hAdef
  set cΦ := ∑ i : Fin (d + 1), ((wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
    ρ).normAt ⟨0, i⟩).toReal with hcΦ
  have hcΦ0 : 0 ≤ cΦ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  -- the bound at the anchors of `[-K, K)^{d+1}`
  have hbound : ∀ L : ℕ, 1 ≤ L → (2 * (L : ℝ)) ^ (d + 1) * I ≤
      4 * |β| * (cΦ * ((2 * ((m' * L + R + 1 + 1 : ℕ) : ℝ)) ^ (d + 1) * (d + 1) -
        (2 * ((m' * L + R + 1 : ℕ) : ℝ)) ^ (d + 1) * (d + 1))) := by
    intro L hL
    have hper' : ∀ a ∈ A L, (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
        (linkShift a) = μG := by
      intro a ha
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ha
      refine hΓinv _ ?_
      have e : (m' : ℤ) • z = Γ.index • (((2 * R + 1 : ℕ) : ℤ) • z) := by
        rw [← natCast_zsmul, smul_smul]
        congr 1
      rw [e]
      exact Γ.nsmul_index_mem _
    have hcoord := fun a (ha : a ∈ A L) k ↦ mem_anchorBox (m' := m') (K := L) ha k
    have hin : ∀ x : Fin (d + 1) → ℤ, (∀ k, -((m' : ℤ) * L) - R ≤ x k ∧
        x k ≤ (m' : ℤ) * L - m' + R + 1) →
        x ∈ Potential.latticeBox (d + 1) (m' * L + R + 1) := fun x hx ↦ by
      rw [Potential.mem_latticeBox]
      intro k
      obtain ⟨h1, h2⟩ := hx k
      simp only [Finset.mem_Ico, Potential.intBoxLeft, Potential.intBoxLen]
      push_cast
      constructor <;> linarith
    have hAbox : ∀ a ∈ A L, a ∈ Potential.latticeBox (d + 1) (m' * L + R + 1) := fun a ha ↦
      hin a fun k ↦ by
        obtain ⟨-, h1, h2⟩ := hcoord a ha k
        constructor <;> linarith
    have hsite : ∀ a ∈ A L, ∀ b (i : Fin (d + 1)) (s : ℤ), 0 ≤ s → s ≤ 1 →
        ∀ k, -((m' : ℤ) * L) - R ≤ (bond b).site k + a k + (if k = i then s else 0) ∧
          (bond b).site k + a k + (if k = i then s else 0) ≤ (m' : ℤ) * L - m' + R + 1 := by
      intro a ha b i s hs0 hs1 k
      obtain ⟨-, h1, h2⟩ := hcoord a ha k
      have h3 := abs_le.1 (hR b k)
      split_ifs <;> constructor <;> linarith [h3.1, h3.2]
    have hbox : ∀ a ∈ A L, ∀ b, (bond b).site + a ∈ Potential.latticeBox (d + 1)
        (m' * L + R + 1) ∧ (bond b).site + a + Pi.single μ 1 ∈ Potential.latticeBox (d + 1)
        (m' * L + R + 1) ∧ (bond b).site + a + Pi.single (bond b).dir 1 ∈
          Potential.latticeBox (d + 1) (m' * L + R + 1) := by
      intro a ha b
      refine ⟨hin _ fun k ↦ ?_, hin _ fun k ↦ ?_, hin _ fun k ↦ ?_⟩
      · simpa using hsite a ha b μ 0 le_rfl zero_le_one k
      · simpa [Pi.single_apply] using hsite a ha b μ 1 zero_le_one le_rfl k
      · simpa [Pi.single_apply] using hsite a ha b (bond b).dir 1 zero_le_one le_rfl k
    have hA : ∀ a ∈ A L, ∀ a' ∈ A L, ∀ b b', (bond b).dir = (bond b').dir →
        (∀ j, ((bond b).site + a) (μ.succAbove j) = ((bond b').site + a') (μ.succAbove j)) →
          (∀ j, a (μ.succAbove j) = a' (μ.succAbove j)) ∧ b = b' := by
      intro a ha a' ha' b b' hd hsp
      have hsj : ∀ j, a (μ.succAbove j) = a' (μ.succAbove j) := fun j ↦ by
        have h := hsp j
        simp only [Pi.add_apply] at h
        have hdvd : (m' : ℤ) ∣ a (μ.succAbove j) - a' (μ.succAbove j) :=
          dvd_sub (hcoord a ha _).1 (hcoord a' ha' _).1
        have h1 := abs_le.1 (hR b (μ.succAbove j))
        have h2 := abs_le.1 (hR b' (μ.succAbove j))
        have habs : |a (μ.succAbove j) - a' (μ.succAbove j)| < m' := by
          rw [abs_lt]
          constructor <;> linarith
        linarith [Int.eq_zero_of_abs_lt_dvd hdvd habs]
      refine ⟨hsj, hinj (LatticeLink.ext (funext fun k ↦ ?_) hd)⟩
      rcases Fin.eq_self_or_eq_succAbove μ k with rfl | ⟨j, rfl⟩
      · rw [(hbond b).1, (hbond b').1]
      · have h := hsp j
        simp only [Pi.add_apply] at h
        linarith [hsj j]
    have h1 := card_mul_integral_le_tail ρ ν hβ hμG (m' * L + R + 1) μ bond hbond (A L) hper'
      hAbox hbox hA hKm hKb hK hφm hφb hφ
    have h2 := tail_wilsonPotential_linkBox_le (D := d + 1) ρ (m' * L + R)
    have hcard : (A L).card = (2 * L) ^ (d + 1) := card_anchorBox hm'0 L
    rw [← hI, hcard] at h1
    rw [← hcΦ, card_linkBox, card_linkBox] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * |β|)
    have h4 := h1.trans h3
    push_cast at h4 ⊢
    exact h4
  -- the bound tends to zero
  set u : ℕ → ℝ := fun K ↦ 4 * |β| * cΦ * (d + 1) *
    ((((m' * K + R + 1 + 1 : ℕ) : ℝ) / K) ^ (d + 1) - (((m' * K + R + 1 : ℕ) : ℝ) / K) ^ (d + 1))
    with hudef
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (((tendsto_natCast_mul_add_div_atTop m' (R + 2)).pow (d + 1)).sub
      ((tendsto_natCast_mul_add_div_atTop m' (R + 1)).pow (d + 1))).const_mul
        (4 * |β| * cΦ * (d + 1))
    rw [sub_self, mul_zero] at h
    refine h.congr fun K ↦ ?_
    simp only [hudef]
    push_cast
    ring
  refine ge_of_tendsto hu ((eventually_ge_atTop 1).mono fun L hL ↦ ?_)
  have hK0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpos : (0 : ℝ) < (2 * (L : ℝ)) ^ (d + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  refine (hbound L hL).trans_eq ?_
  simp only [hudef]
  have e1 := div_pow_mul_two_mul_pow (x := ((m' * L + R + 1 + 1 : ℕ) : ℝ)) hK0 (d + 1)
  have e2 := div_pow_mul_two_mul_pow (x := ((m' * L + R + 1 : ℕ) : ℝ)) hK0 (d + 1)
  linear_combination (-(4 * |β| * cΦ * (d + 1))) * e1 + (4 * |β| * cΦ * (d + 1)) * e2

end Pressure

end LatticeGauge
