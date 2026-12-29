/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FoldCoordinateLower
public import GibbsMeasure.Model.LatticeGauge.MirrorFoldPotential

/-!
# The lifted folded law at a mirror normal

YM4/LP's folded measure `μ_{Γ,t}` in the proof of `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex`
L1024–1033, continued periodically to `ℤᵈ`, L1018–1019, upstream `58f1e2e`), stated once for
every torus `ℤᵈ ⧸ Γ`, every mirror normal `n` and every pair of faces `g₀`, `g₁` of `Γ`.

* `mirrorFoldLaw Γ n g₀ g₁ M ρ ν β t B`: the torus Wilson law of the plaquette energy
  `β (|κ| − re tr ρ)` tilted by `t S_f`, `S_f` the folded sum by the faces `g₀`, `g₁` of the
  tangential source of the test `B`, pushed forward by the periodic continuation `U ↦ Ũ`. The
  diagonal `diagFoldLaw` of `FoldDominationDiagonal` is its instance at the normal `e_τ − e_σ`
  (`diagFoldLaw_eq_mirrorFoldLaw`).
* Every normal: a probability (`isProbabilityMeasure_mirrorFoldLaw`), invariant under the folded
  periods `Q_f` (`measurePreserving_linkShift_mirrorFoldLaw`, L1031, L1093), and the
  periodic-boundary Gibbs distribution of `Φ_W + tΨ_f` on every fundamental domain of a torus
  `Γ ≤ Q_f` (`gibbsSpecification_apply_eq_mirrorFoldLaw`, L1089–1091).
* The coordinate faces `2x_μ = m₀`, `m₀ + 2h` of the cubic tori `2Nℤᵈ`, `N = Mh`: invariance under
  the reflection in `2x_μ = m₀` (`measurePreserving_faceReflection_mirrorFoldLaw`, L1086–1087),
  reflection positivity at it on the bonds of the closed positive half of height at most `2N`
  (`isReflectionPositiveOn_faceReflection_mirrorFoldLaw`, L1081–1087, L1094–1097), and the Gibbs
  identification on the cubes `Λ(m + R)`, `m + R + 1 = N`
  (`gibbsSpecification_apply_eq_mirrorFoldLaw_latticeBox`). The lower bound with the `O(1/M)`
  error is `integral_sub_le_integral_map_tilted_faceFoldSum_latticeBox` (`FoldCoordinateLower`),
  whose right side is `mirrorFoldLaw … (β t) B` by definition.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix CubicalCochain Potential

namespace LatticeGauge

/-! ### The lifted folded law -/

section Law

variable {d : ℕ} {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] {κ : Type*}
  [Fintype κ] [DecidableEq κ]

/-- **The lifted folded law** (YM4/LP's `μ_{Γ,t}`, L1029–1033, continued periodically to `ℤᵈ`,
L1018–1019): on the torus `ℤᵈ ⧸ Γ`, the Wilson law of the plaquette energy `β (|κ| − re tr ρ)`
tilted by `t S_f`, `S_f` the folded sum by the faces `g₀`, `g₁` (`2M` slabs) of the tangential
source of the test `B` at the normal `n`, pushed forward by the periodic continuation. -/
def mirrorFoldLaw (Γ : AddSubgroup (Fin d → ℤ)) [Fintype ((Fin d → ℤ) ⧸ Γ)] (n : Fin d → ℤ)
    (g₀ g₁ : periodStabilizer Γ) (M : ℕ) [NeZero M] (ρ : G →* unitaryGroup κ ℂ) (ν : Measure G)
    (β t : ℝ) (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) :
    Measure (LatticeLink (Fin d → ℤ) (Fin d) → G) :=
  ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
    (fun g ↦ β * (Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ)))) Finset.univ).tilted
      fun U ↦ t * RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B) U).map (linkQuotientPullback Γ)

/-- **The diagonal lifted folded law is the lifted folded law of the normal `e_τ − e_σ`**, at the
faces `x_τ − x_σ = k₀`, `k₀ + H` of the split torus `diagSplitLattice τ σ (2L)`. -/
theorem diagFoldLaw_eq_mirrorFoldLaw [MeasurableMul₂ G] {τ σ : Fin d} (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (L : ℕ) (hL : 0 < L) (M H : ℕ) [NeZero M] (ρ : G →* unitaryGroup κ ℂ) (ν : Measure G)
    (β t : ℝ) (k₀ : ℤ) (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) :
    diagFoldLaw τ σ L hL M H ρ ν β t k₀ B =
      letI : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
        finite_quotient_diagSplitLattice (by omega)
      letI := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
      mirrorFoldLaw (diagSplitLattice τ σ (2 * L)) (Pi.single τ 1 - Pi.single σ 1)
        ⟨_, mirrorReflection_single_sub_single_mem_periodStabilizer hτσ hn k₀
          (comp_swap_mem_diagSplitLattice (2 * L))⟩
        ⟨_, mirrorReflection_single_sub_single_mem_periodStabilizer hτσ hn (k₀ + H)
          (comp_swap_mem_diagSplitLattice (2 * L))⟩ M ρ ν β t B := by
  have : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  unfold diagFoldLaw mirrorFoldLaw
  rw [diagFoldSum_eq_faceFoldSum hτσ hn, diagTangentSum_eq_mirrorTangentSum]

end Law

/-! ### Every normal: probability, folded periods, Gibbs identification -/

section Normal

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)] {G : Type*} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : Fin d → ℤ} {hn : n ⬝ᵥ n ∣ 2} {a K : ℤ} {g₀ g₁ : periodStabilizer Γ}

/-- **The lifted folded law is a probability**, for faces of any mirror normal and a bounded
measurable test. -/
theorem isProbabilityMeasure_mirrorFoldLaw
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) (M : ℕ) [NeZero M]
    (ρ : G →* unitaryGroup κ ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j)
    (ν : Measure G) [IsProbabilityMeasure ν] (β t : ℝ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) :
    IsProbabilityMeasure (mirrorFoldLaw Γ n g₀ g₁ M ρ ν β t B) := by
  have := isProbabilityMeasure_wilsonMeasure (ν := ν) (P := Finset.univ)
    (e := (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ))
    (measurable_wilsonPlaquetteAction ρ hρ β) (abs_wilsonPlaquetteAction_le ρ β)
  have h₀ := quotientIsometry_mul_self_of_coe_eq (G := G) hg₀
  have h₁ := quotientIsometry_mul_self_of_coe_eq (G := G) hg₁
  have hSm := RandomField.measurable_faceFoldSum h₀ h₁ M
    (measurable_mirrorTangentSum (Γ := Γ) (n := n) hB)
  have hSc := RandomField.abs_faceFoldSum_le h₀ h₁ M
    (abs_mirrorTangentSum_le (Γ := Γ) (n := n) hBC)
  unfold mirrorFoldLaw
  refine (Measure.isProbabilityMeasure_map_iff measurable_linkQuotientPullback.aemeasurable).2
    (isProbabilityMeasure_tilted (Integrable.of_bound
      (Real.measurable_exp.comp (hSm.const_mul t)).aestronglyMeasurable
      (Real.exp (|t| * (2 * M * ((mirrorTangentFinset Γ n).card * C))))
      (Filter.Eventually.of_forall fun U ↦ ?_)))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hSc U) (abs_nonneg t)

/-- **The lifted folded law is invariant under the folded periods** (YM4/LP L1031, L1093: "the
period `Q_f`"): on a torus with the normal period `MK n`, the shift by `v ∈ Q_f` acts on the
periodic continuations as the torus translation by `[v]`, which preserves the torus Wilson law and
`S_f`. -/
theorem measurePreserving_linkShift_mirrorFoldLaw
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hmem : ((M : ℤ) * K) • n ∈ Γ) (ρ : G →* unitaryGroup κ ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j) (ν : Measure G) [SigmaFinite ν]
    (β t : ℝ) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B)
    {v : Fin d → ℤ} (hv : v ∈ mirrorFoldPeriods n K) :
    MeasurePreserving (linkShift v) (mirrorFoldLaw Γ n g₀ g₁ M ρ ν β t B)
      (mirrorFoldLaw Γ n g₀ g₁ M ρ ν β t B) := by
  have h₀ := quotientIsometry_mul_self_of_coe_eq (G := G) hg₀
  have h₁ := quotientIsometry_mul_self_of_coe_eq (G := G) hg₁
  have hSm := RandomField.measurable_faceFoldSum h₀ h₁ M
    (measurable_mirrorTangentSum (Γ := Γ) (n := n) hB)
  have hpres := (measurePreserving_comp_congr_addLeft_wilsonMeasure ν
    (measurable_wilsonPlaquetteAction ρ hρ β) ((v : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)).tilted
      (hSm.const_mul t) fun U ↦ by
        rw [faceFoldSum_comp_congr_addLeft_of_mem_mirrorFoldPeriods hg₀ hg₁ hmem B hv U]
  unfold mirrorFoldLaw
  exact measurePreserving_map_linkQuotientPullback hpres (measurable_linkShift v)
    fun U ↦ linkShift_linkQuotientPullback v U

/-- **The lifted folded law is the periodic-boundary Gibbs distribution of `Φ_W + tΨ_f`**
(YM4/LP L1089–1091, Georgii (4.20)(2)), at every mirror normal: on the events of the bonds of a
fundamental domain `D` of a torus `Γ ≤ Q_f` with the normal period `MK n`, for every boundary
condition, the periodic-boundary Gibbs distribution of the Wilson plaquette potential plus `t`
times the folded interaction of `B` (with any reflection `θ` lifting the face `Q g₀`) is the
lifted folded law tilted by `β t S_f`. -/
theorem gibbsSpecification_apply_eq_mirrorFoldLaw [Inhabited (Fin d)]
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hK : 0 < K) (hmem : ((M : ℤ) * K) • n ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * K) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ} (hπ : IsTorusReduction Γ D πs)
    (hΓQ : Γ ≤ mirrorFoldPeriods n K) {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
    (hθ : ∀ V, θ.toFun (linkQuotientPullback Γ V) =
      linkQuotientPullback Γ ((quotientIsometry Γ G g₀).toFun V))
    (ν : Measure G) [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup κ ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j) (β t : ℝ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hBm : Measurable B) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : ΛB.Nonempty)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
        t • foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D) (bondReduction πs)
          linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential
      (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
        t • foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D) (bondReduction πs)
          linkLexAnchor)]
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver D : Set (LatticeLink (Fin d → ℤ) (Fin d)))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
      (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
        t • foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D) (bondReduction πs)
          linkLexAnchor) ν β (bondsOver D) ω A =
      mirrorFoldLaw Γ n g₀ g₁ M ρ ν β (β * t) B A := by
  have hf : Measurable fun g : G ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ)) :=
    measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))
  have hcf : ∀ g : G, |Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))| ≤
      2 * Fintype.card κ := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  rw [gibbsSpecification_periodicModification_add_smul_foldPotential_apply hg₀ hg₁ hK hmem hdvd hπ
    hΓQ hθ ν β t hf hcf hBm hBC hΛ ω hA]
  unfold mirrorFoldLaw
  rw [Measure.map_apply measurable_linkQuotientPullback
    (cylinderEvents_le_pi (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G) _ hA)]

end Normal

/-! ### The coordinate faces of the cubic tori -/

section Coordinate

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)] {G : Type*} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {μ : Fin d} {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}
  {N : ℕ} [NeZero N]

omit [Fintype ((Fin d → ℤ) ⧸ Γ)] [NeZero N] in
/-- **The cube `Λ(m + R)` is a fundamental domain of the cubic torus `2Nℤᵈ`**, `N = m + R + 1`
(`Potential.latticeTorus` reduces modulo `2(m + R + 1)`). -/
theorem isTorusReduction_latticeTorus_of_ker_cubicProjHom
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {m R : ℕ} (hmR : m + R + 1 = N) :
    IsTorusReduction Γ (Potential.latticeBox d (m + R)) (Potential.latticeTorus d (m + R)) := by
  have hΓbox : Γ = Potential.piPeriods fun _ : Fin d ↦ Potential.intBoxLen (m + R) := by
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods, Potential.intBoxLen, ← hmR]
    congr 1
  rw [hΓbox]
  exact Potential.isTorusReduction_latticeTorus d (m + R)

omit [NeZero N] in
/-- **The lifted folded law is invariant under the reflection in the face `2x_μ = m₀`** (YM4/LP
L1086–1087): on the cubic torus `2Nℤᵈ`, `N = Mh`, with an inversion-invariant prior, the face acts
on the periodic continuations as the torus reflection, which preserves the folded Wilson law. -/
theorem measurePreserving_faceReflection_mirrorFoldLaw {ν : Measure G} [SigmaFinite ν]
    [ν.IsInvInvariant] (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M]
    (hN : N = M * h) (m₀ : ℤ) (ρ : G →* unitaryGroup κ ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j) (β t : ℝ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B) :
    MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)).toFun
      (mirrorFoldLaw Γ (Pi.single μ 1) (faceReflection μ hsplit m₀)
        (faceReflection μ hsplit (m₀ + 2 * h)) M ρ ν β t B)
      (mirrorFoldLaw Γ (Pi.single μ 1) (faceReflection μ hsplit m₀)
        (faceReflection μ hsplit (m₀ + 2 * h)) M ρ ν β t B) := by
  have key := measurePreserving_tilted_faceFoldSum_faceReflection (ν := ν) (hsplit := hsplit) hΓ
    hN m₀ ρ hρ β (measurable_mirrorTangentSum (Γ := Γ) (n := Pi.single μ 1) hB) t 0
  rw [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at key
  unfold mirrorFoldLaw
  exact measurePreserving_map_linkQuotientPullback_quotientIsometry (faceReflection μ hsplit m₀) key

/-- **Reflection positivity of the lifted folded law at the face `2x_μ = m₀`** (YM4/LP L1081–1087
on the torus, lifted; L1094–1097: "every continuous local test in the closed half-space eventually
lies in the corresponding torus half"): on the cubic torus `2Nℤᵈ`, `N = Mh`, for `β ≥ 0`, a
left-invariant probability prior and a bounded Borel test `B` of the closed slab
`m₀ ≤ 2x_μ ≤ m₀ + 2h`, on the bounded Borel observables of the bonds of the closed positive half
of `2x_μ = m₀` whose endpoints have height `2x_μ − m₀ ≤ 2N`. -/
theorem isReflectionPositiveOn_faceReflection_mirrorFoldLaw {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup κ ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      m₀ ≤ 2 * y μ ∧ 2 * y μ ≤ m₀ + 2 * h) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    {Λ : Set (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : Λ ⊆ mirrorHalfLinks (Pi.single μ 1) m₀)
    (hle : ∀ l ∈ Λ, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      2 * y μ - m₀ ≤ 2 * N) :
    RandomField.IsReflectionPositiveOn
      (mirrorFoldLaw Γ (Pi.single μ 1) (faceReflection μ hsplit m₀)
        (faceReflection μ hsplit (m₀ + 2 * h)) M ρ ν β t B)
      (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)).toFun Λ := by
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have hslab' : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      0 ≤ 2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ y) - m₀ ∧
        2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ y) - m₀ ≤ 2 * h :=
    fun l hl y hy ↦ by
      rw [two_div_mul_single_dotProduct]
      obtain ⟨h1, h2⟩ := hslab l hl y hy
      exact ⟨by linarith, by linarith⟩
  have key := isReflectionPositive_tilted_faceFoldSum_faceReflection (ν := ν) (hsplit := hsplit)
    hΓ hN m₀ ρ hρ hβ (measurable_mirrorTangentSum (Γ := Γ) (n := Pi.single μ 1) hB)
    (dependsOn_mirrorTangentSum (Γ := Γ) hBm hslab') (abs_mirrorTangentSum_le hBC) t 0
  rw [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at key
  have hon := key (Set.toFinite (mirrorStripLinks Γ (Pi.single μ 1) m₀ (2 * N))).toFinset
    (Set.Finite.coe_toFinset _).subset
  rw [Set.Finite.coe_toFinset] at hon
  unfold mirrorFoldLaw
  exact isReflectionPositiveOn_map_linkQuotientPullback_quotientIsometry
    (faceReflection μ hsplit m₀) hon fun l hl ↦ mk_mem_mirrorStripLinks (hΛ hl)
      fun y hy ↦ by
        rw [two_div_mul_single_dotProduct]
        exact hle l hl y hy

omit [NeZero N] in
/-- **The lifted folded law is the periodic-boundary Gibbs distribution of `Φ_W + tΨ_f` on the
cubes** (YM4/LP L1089–1091 at a coordinate normal): on the events of the bonds of the cube
`Λ(m + R)`, the fundamental domain of the cubic torus `2Nℤᵈ`, `N = Mh = m + R + 1`, for every
boundary condition, the periodic-boundary Gibbs distribution of the Wilson plaquette potential plus
`t` times the folded interaction of `B` over `Q_f = P_∥ ⊕ ℤ 2h e_μ` with the reflection in
`2x_μ = m₀` is the lifted folded law of the faces `2x_μ = m₀`, `m₀ + 2h` tilted by `β t S_f`. -/
theorem gibbsSpecification_apply_eq_mirrorFoldLaw_latticeBox [Inhabited (Fin d)]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (hh : 0 < h) (m₀ : ℤ) {m R : ℕ} (hmR : m + R + 1 = N) (ν : Measure G)
    [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup κ ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix κ κ ℂ) i j) (β t : ℝ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hBm : Measurable B) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : ΛB.Nonempty)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
        t • foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h)) (latticeIsometry (R := ℤ)
          (G := G) (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB)
      (bondsOver (Potential.latticeBox d (m + R)))
      (bondReduction (Potential.latticeTorus d (m + R))) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential
      (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
        t • foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h)) (latticeIsometry (R := ℤ)
          (G := G) (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB)
      (bondsOver (Potential.latticeBox d (m + R)))
      (bondReduction (Potential.latticeTorus d (m + R))) linkLexAnchor)]
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver (Potential.latticeBox d (m + R)) : Set (LatticeLink (Fin d → ℤ) (Fin d)))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
      (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card κ - RCLike.re (trace (ρ g : Matrix κ κ ℂ))) +
        t • foldPotential (mirrorFoldPeriods (Pi.single μ 1) (2 * h)) (latticeIsometry (R := ℤ)
          (G := G) (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀)) B ΛB)
      (bondsOver (Potential.latticeBox d (m + R)))
      (bondReduction (Potential.latticeTorus d (m + R))) linkLexAnchor)
        ν β (bondsOver (Potential.latticeBox d (m + R))) ω A =
      mirrorFoldLaw Γ (Pi.single μ 1) (faceReflection μ hsplit m₀)
        (faceReflection μ hsplit (m₀ + 2 * h)) M ρ ν β (β * t) B A :=
  gibbsSpecification_apply_eq_mirrorFoldLaw (θ := latticeIsometry (R := ℤ) (G := G)
    (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m₀))
    (coe_faceReflection m₀)
    (coe_faceReflection (m₀ + 2 * h)) (by positivity)
    (mul_two_mul_smul_single_mem_of_ker_cubicProjHom (N := N) (M := M) (h := h) hΓ hN μ)
    (dvd_two_div_mul_single_dotProduct_of_ker_cubicProjHom (N := N) (M := M) (h := h) hΓ hN μ)
    (isTorusReduction_latticeTorus_of_ker_cubicProjHom hΓ hmR)
    (ker_cubicProjHom_le_mirrorFoldPeriods_single (N := N) (M := M) (h := h) hΓ hN μ)
    (fun V ↦ toFun_latticeIsometry_linkQuotientPullback (faceReflection μ hsplit m₀) V) ν ρ hρ β t
    hBm hBC hΛ ω hA

end Coordinate

end LatticeGauge
