/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorTorus

/-!
# The probe source of a smooth two-form

For a two-form `β` on `ℝ³` (components `β μ ν : ℝ³ → ℝ`) and a mesh `η > 0`, with the centred
differences `δ_{η,μ}` (`centeredDiff`) and the cube average `J_η` over `[-η/2, η/2]³`
(`cubeAverage`):

* `probePotential η β ν = a'_{η,ν} = -∑_{μ ≠ ν} δ_{η,μ} β_{μν}` and
  `probeTest η β μ ν = f^η_{μν} = δ_{η,μ} a'_{η,ν} - δ_{η,ν} a'_{η,μ}` ([RRM1]
  `eq:cells-smooth-test`);
* `probeSource η β`: the unit-lattice bond cochain
  `â_ν(x) = √η (J_η a'_{η,ν})(ηx + ηe_ν/2)` ([RRM1] `eq:cells-midpoint-source`, transported to the
  unit lattice);
* `plaquetteSample η g`: the plaquette cochain `g_{[η]}`, of value `η^{3/2} (J_η g_{μν})` at the
  plaquette centre.

## Main results

* `cubeAverage_centeredDiff`: `J_η` commutes with `δ_{η,μ}` (for continuous functions);
* `coboundary_probeSource` (**the curvature of the probe**, [RRM1]
  `eq:cells-source-curvature`): `d â = (f^η)_{[η]}`, for every continuous `β`: the two bond values
  in a curl sit at `±ηe_μ/2` from the plaquette centre, their difference is
  `η δ_{η,μ} J_η a'_{η,ν}`, and `J_η` commutes with the differences;
* on the torus `∏ᵢ ℤ/mᵢ` of physical sides `η mᵢ`: for a two-form periodic for those periods
  (`IsTorusPeriodic`), the probe and the plaquette cochains are periodic
  (`isPeriodicCochain_probeSource`, `isPeriodicCochain_plaquetteSample`) and descend to the torus
  (`descend`, `torusProbeSource`, `torusPlaquetteSample`); the descent commutes with the coboundary
  (`coboundary_descend`), so `coboundary_torusProbeSource`: `d â = (f^η)_{[η]}` on the torus, and
  `sum_coboundary_torusProbeSource_mul` (**the probe observable**, [RRM1] `eq:cells-observable`):
  `⟨d â, F⟩ = F♯(f^η) := ⟨(f^η)_{[η]}, F⟩` for every plaquette field `F`.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §2,
  lines 361–475.

## Searches

The carrier has the cubical cochains of a lattice (`CubicalCochain.coboundary`,
`coboundary_one_apply`), the periodic extension `coboundary_comp` and the torus projection
`cubicProjHom`; the codex-rrm1 draft `ProbeSource.lean` (uncommitted, not building) defined the
midpoint source without the curvature identity. No probe source, centred difference or cube average
in Mathlib or the carrier (searched `cellAverage`, `centeredDiff`, `cubeAverage`, `probe`,
`stepField` in `GibbsMeasure/`; `cellAverage` and `stepField_discreteCodiff` in
`LatticeGauge/MultiscaleGreen.lean` and the slab files are lattice block averages, not these).
-/

@[expose] public section

open Finset MeasureTheory Set CubicalCochain

namespace AbelianGauge

/-- The physical space `ℝ³`. -/
abbrev ProbeSpace := Fin 3 → ℝ

/-- The unit lattice `ℤ³`. -/
abbrev ProbeLattice := Fin 3 → ℤ

/-- The unit vector `e_μ` of `ℝ³`. -/
abbrev unitVec (μ : Fin 3) : ProbeSpace := Pi.single μ 1

/-- The physical point `η x` of a site `x` of the unit lattice. -/
def latticePoint (η : ℝ) (x : ProbeLattice) : ProbeSpace := fun i ↦ η * x i

theorem latticePoint_add_single (η : ℝ) (x : ProbeLattice) (μ : Fin 3) :
    latticePoint η (x + Pi.single μ 1) = latticePoint η x + η • unitVec μ := by
  ext i
  by_cases h : i = μ
  · subst h
    simp [latticePoint, mul_add]
  · simp [latticePoint, h]

/-- The centred mesh difference `(δ_{η,μ} g)(y) = (g(y + ηe_μ/2) - g(y - ηe_μ/2)) / η`. -/
noncomputable def centeredDiff (η : ℝ) (μ : Fin 3) (g : ProbeSpace → ℝ) (y : ProbeSpace) : ℝ :=
  (g (y + (η / 2) • unitVec μ) - g (y - (η / 2) • unitVec μ)) / η

/-- The closed cube `[-η/2, η/2]³`. -/
def meshCube (η : ℝ) : Set ProbeSpace := Set.univ.pi fun _ ↦ Icc (-(η / 2)) (η / 2)

theorem isCompact_meshCube (η : ℝ) : IsCompact (meshCube η) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The cube average `(J_η g)(y) = η⁻³ ∫_{[-η/2, η/2]³} g(y + z) dz`. -/
noncomputable def cubeAverage (η : ℝ) (g : ProbeSpace → ℝ) (y : ProbeSpace) : ℝ :=
  (η ^ 3)⁻¹ * ∫ z in meshCube η, g (y + z)

theorem continuous_centeredDiff (η : ℝ) (μ : Fin 3) {g : ProbeSpace → ℝ} (hg : Continuous g) :
    Continuous (centeredDiff η μ g) := by
  unfold centeredDiff
  fun_prop

theorem cubeAverage_comp_add (η : ℝ) (g : ProbeSpace → ℝ) (a y : ProbeSpace) :
    cubeAverage η (fun w ↦ g (w + a)) y = cubeAverage η g (y + a) := by
  simp only [cubeAverage, add_right_comm y a]

theorem integrableOn_meshCube {g : ProbeSpace → ℝ} (hg : Continuous g) (η : ℝ) (y : ProbeSpace) :
    IntegrableOn (fun z ↦ g (y + z)) (meshCube η) :=
  (hg.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
    (isCompact_meshCube η)

theorem cubeAverage_sub {g₁ g₂ : ProbeSpace → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (η : ℝ) (y : ProbeSpace) :
    cubeAverage η (fun w ↦ g₁ w - g₂ w) y = cubeAverage η g₁ y - cubeAverage η g₂ y := by
  simp only [cubeAverage]
  rw [integral_sub (integrableOn_meshCube h₁ η y) (integrableOn_meshCube h₂ η y), mul_sub]

theorem cubeAverage_const_mul (η c : ℝ) (g : ProbeSpace → ℝ) (y : ProbeSpace) :
    cubeAverage η (fun w ↦ c * g w) y = c * cubeAverage η g y := by
  simp only [cubeAverage, integral_const_mul]
  ring

theorem cubeAverage_neg (η : ℝ) (g : ProbeSpace → ℝ) (y : ProbeSpace) :
    cubeAverage η (fun w ↦ -g w) y = -cubeAverage η g y := by
  simp only [cubeAverage, integral_neg]
  ring

theorem cubeAverage_sum {ι : Type*} (s : Finset ι) {g : ι → ProbeSpace → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) (η : ℝ) (y : ProbeSpace) :
    cubeAverage η (fun w ↦ ∑ i ∈ s, g i w) y = ∑ i ∈ s, cubeAverage η (g i) y := by
  simp only [cubeAverage]
  rw [integral_finsetSum _ fun i hi ↦ integrableOn_meshCube (hg i hi) η y, mul_sum]

/-- **The cube average commutes with the centred differences.** -/
theorem cubeAverage_centeredDiff {g : ProbeSpace → ℝ} (hg : Continuous g) (η : ℝ) (μ : Fin 3)
    (y : ProbeSpace) :
    cubeAverage η (centeredDiff η μ g) y = centeredDiff η μ (cubeAverage η g) y := by
  have h₁ : Continuous fun w ↦ g (w + (η / 2) • unitVec μ) := by fun_prop
  have h₂ : Continuous fun w ↦ g (w - (η / 2) • unitVec μ) := by fun_prop
  have e : centeredDiff η μ g = fun w ↦ η⁻¹ * (g (w + (η / 2) • unitVec μ) -
      g (w - (η / 2) • unitVec μ)) := by
    funext w
    simp [centeredDiff, div_eq_inv_mul]
  rw [e, cubeAverage_const_mul, cubeAverage_sub h₁ h₂, cubeAverage_comp_add,
    show (fun w ↦ g (w - (η / 2) • unitVec μ)) = fun w ↦ g (w + -((η / 2) • unitVec μ)) by
      funext w; rw [sub_eq_add_neg],
    cubeAverage_comp_add]
  simp [centeredDiff, div_eq_inv_mul, sub_eq_add_neg]

/-- The smooth probe potential `a'_{η,ν} = -∑_{μ ≠ ν} δ_{η,μ} β_{μν}`. -/
noncomputable def probePotential (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (ν : Fin 3) :
    ProbeSpace → ℝ :=
  fun y ↦ -∑ μ ∈ univ.filter (· ≠ ν), centeredDiff η μ (β μ ν) y

/-- The smooth test two-form `f^η_{μν} = δ_{η,μ} a'_{η,ν} - δ_{η,ν} a'_{η,μ}`. -/
noncomputable def probeTest (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (μ ν : Fin 3) :
    ProbeSpace → ℝ :=
  fun y ↦ centeredDiff η μ (probePotential η β ν) y - centeredDiff η ν (probePotential η β μ) y

theorem continuous_probePotential (η : ℝ) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) (ν : Fin 3) : Continuous (probePotential η β ν) := by
  unfold probePotential
  exact (continuous_finsetSum _ fun μ _ ↦ continuous_centeredDiff η μ (hβ μ ν)).neg

/-- **The probe source** on the unit lattice: `â_ν(x) = √η (J_η a'_{η,ν})(ηx + ηe_ν/2)`. -/
noncomputable def probeSource (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    CubicalCell ProbeLattice (Fin 3) 1 → ℝ := fun c ↦
  √η * cubeAverage η (probePotential η β (CubicalCell.linkEquiv.symm c).2)
    (latticePoint η (CubicalCell.linkEquiv.symm c).1 +
      (η / 2) • unitVec (CubicalCell.linkEquiv.symm c).2)

theorem probeSource_link (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (x : ProbeLattice)
    (ν : Fin 3) :
    probeSource η β (CubicalCell.linkEquiv (x, ν)) =
      √η * cubeAverage η (probePotential η β ν) (latticePoint η x + (η / 2) • unitVec ν) := by
  simp only [probeSource, Equiv.symm_apply_apply]

/-- The plaquette cochain `g_{[η]}` of a two-form: `η^{3/2} (J_η g_{μν})` at the plaquette
centre. -/
noncomputable def plaquetteSample (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    CubicalCell ProbeLattice (Fin 3) 2 → ℝ := fun σ ↦
  η * √η * cubeAverage η (g (CubicalCell.plaquetteEquiv.symm σ).2.1.1
      (CubicalCell.plaquetteEquiv.symm σ).2.1.2)
    (latticePoint η (CubicalCell.plaquetteEquiv.symm σ).1 +
      (η / 2) • (unitVec (CubicalCell.plaquetteEquiv.symm σ).2.1.1 +
        unitVec (CubicalCell.plaquetteEquiv.symm σ).2.1.2))

theorem plaquetteSample_plaquette (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (x : ProbeLattice) {μ ν : Fin 3} (h : μ < ν) :
    plaquetteSample η g (CubicalCell.plaquetteEquiv (x, ⟨(μ, ν), h⟩)) =
      η * √η * cubeAverage η (g μ ν) (latticePoint η x + (η / 2) • (unitVec μ + unitVec ν)) := by
  simp only [plaquetteSample, Equiv.symm_apply_apply]

/-- **The curvature of the probe source** ([RRM1] `eq:cells-source-curvature`):
`d â = (f^η)_{[η]}`, for every continuous two-form `β`. -/
theorem coboundary_probeSource {η : ℝ} (hη : η ≠ 0) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) :
    coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) 1 (probeSource η β) =
      plaquetteSample η (probeTest η β) := by
  funext σ
  obtain ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, rfl⟩ := CubicalCell.plaquetteEquiv.surjective σ
  rw [coboundary_one_apply, plaquetteSample_plaquette, probeSource_link, probeSource_link,
    probeSource_link, probeSource_link, latticePoint_add_single, latticePoint_add_single]
  have hP := continuous_probePotential η hβ
  have hT : probeTest η β μ ν = fun w ↦ centeredDiff η μ (probePotential η β ν) w -
      centeredDiff η ν (probePotential η β μ) w := rfl
  rw [hT, cubeAverage_sub (continuous_centeredDiff η μ (hP ν))
    (continuous_centeredDiff η ν (hP μ)), cubeAverage_centeredDiff (hP ν),
    cubeAverage_centeredDiff (hP μ)]
  set p := latticePoint η x + (η / 2) • (unitVec μ + unitVec ν)
  have e1 : latticePoint η x + (η / 2) • unitVec μ = p - (η / 2) • unitVec ν := by
    simp only [p, smul_add]; abel
  have e2 : latticePoint η x + η • unitVec μ + (η / 2) • unitVec ν =
      p + (η / 2) • unitVec μ := by
    simp only [p, smul_add]
    rw [show η • unitVec μ = (η / 2) • unitVec μ + (η / 2) • unitVec μ by
      rw [← add_smul]; ring_nf]
    abel
  have e3 : latticePoint η x + η • unitVec ν + (η / 2) • unitVec μ =
      p + (η / 2) • unitVec ν := by
    simp only [p, smul_add]
    rw [show η • unitVec ν = (η / 2) • unitVec ν + (η / 2) • unitVec ν by
      rw [← add_smul]; ring_nf]
    abel
  have e4 : latticePoint η x + (η / 2) • unitVec ν = p - (η / 2) • unitVec μ := by
    simp only [p, smul_add]; abel
  rw [e1, e2, e3, e4]
  simp only [centeredDiff]
  field_simp
  ring

theorem latticePoint_add (η : ℝ) (x y : ProbeLattice) :
    latticePoint η (x + y) = latticePoint η x + latticePoint η y := by
  ext i
  simp [latticePoint, mul_add]

/-! ### Periodic two-forms and the torus -/

section Periodic

variable {a : ProbeSpace}

theorem centeredDiff_periodic {g : ProbeSpace → ℝ} (hg : ∀ y, g (y + a) = g y) (η : ℝ)
    (μ : Fin 3) (y : ProbeSpace) : centeredDiff η μ g (y + a) = centeredDiff η μ g y := by
  simp only [centeredDiff, add_right_comm y a, sub_eq_add_neg, hg]

theorem cubeAverage_periodic {g : ProbeSpace → ℝ} (hg : ∀ y, g (y + a) = g y) (η : ℝ)
    (y : ProbeSpace) : cubeAverage η g (y + a) = cubeAverage η g y := by
  simp only [cubeAverage, add_right_comm y a, hg]

theorem probePotential_periodic {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν y, β μ ν (y + a) = β μ ν y) (η : ℝ) (ν : Fin 3) (y : ProbeSpace) :
    probePotential η β ν (y + a) = probePotential η β ν y := by
  simp only [probePotential, centeredDiff_periodic (hβ _ _)]

theorem probeTest_periodic {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν y, β μ ν (y + a) = β μ ν y) (η : ℝ) (μ ν : Fin 3) (y : ProbeSpace) :
    probeTest η β μ ν (y + a) = probeTest η β μ ν y := by
  simp only [probeTest, centeredDiff_periodic (probePotential_periodic hβ η _)]

end Periodic

variable (m : Fin 3 → ℕ)

/-- The steps of the torus `∏ᵢ ℤ/mᵢ`. -/
abbrev torusStep (ν : Fin 3) : ∀ i, ZMod (m i) := cubicProjHom m (Pi.single ν 1)

/-- The lift of a torus site to the fundamental domain `∏ᵢ [0, mᵢ)`. -/
def torusLift (t : ∀ i, ZMod (m i)) : ProbeLattice := fun i ↦ ((t i).val : ℤ)

/-- The displacement `(mᵢ zᵢ)ᵢ` of a period. -/
def periodVec (z : ProbeLattice) : ProbeLattice := fun i ↦ m i * z i

variable {m}

theorem cubicProjHom_torusLift [∀ i, NeZero (m i)] (t : ∀ i, ZMod (m i)) :
    cubicProjHom m (torusLift m t) = t := by
  funext i
  simp [torusLift]

theorem torusLift_cubicProjHom [∀ i, NeZero (m i)] (x : ProbeLattice) :
    ∃ z, x = torusLift m (cubicProjHom m x) + periodVec m z := by
  refine ⟨fun i ↦ x i / m i, ?_⟩
  funext i
  simp only [Pi.add_apply, torusLift, cubicProjHom_apply, periodVec, ZMod.val_intCast]
  have := Int.mul_ediv_add_emod (x i) (m i)
  linarith

/-- A cochain on `ℤ³` invariant under the periods `(mᵢ zᵢ)` of the torus. -/
def IsPeriodicCochain {R : Type*} {k : ℕ} (u : CubicalCell ProbeLattice (Fin 3) k → R) : Prop :=
  ∀ (x z : ProbeLattice) I, u ⟨x + periodVec m z, I⟩ = u ⟨x, I⟩

/-- The cochain on the torus of a periodic cochain on `ℤ³`. -/
def descend {R : Type*} {k : ℕ} (u : CubicalCell ProbeLattice (Fin 3) k → R) :
    CubicalCell (∀ i, ZMod (m i)) (Fin 3) k → R := fun c ↦ u ⟨torusLift m c.site, c.dirs⟩

theorem descend_apply_cubicProjHom [∀ i, NeZero (m i)] {R : Type*} {k : ℕ}
    {u : CubicalCell ProbeLattice (Fin 3) k → R} (hu : IsPeriodicCochain (m := m) u)
    (x : ProbeLattice) (I : Set.powersetCard (Fin 3) k) :
    descend (m := m) u ⟨cubicProjHom m x, I⟩ = u ⟨x, I⟩ := by
  obtain ⟨z, hz⟩ := torusLift_cubicProjHom (m := m) x
  simp only [descend]
  conv_rhs => rw [hz]
  exact (hu _ z I).symm

theorem isPeriodicCochain_coboundary {R : Type*} [CommRing R] {k : ℕ}
    {u : CubicalCell ProbeLattice (Fin 3) k → R} (hu : IsPeriodicCochain (m := m) u) :
    IsPeriodicCochain (m := m) (coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) k u) := by
  intro x z I
  have h := coboundary_comp (R := R) (e := fun i ↦ (Pi.single i 1 : ProbeLattice))
    (e' := fun i ↦ (Pi.single i 1 : ProbeLattice)) (φ := fun y ↦ y + periodVec m z)
    (k := k) (fun y i ↦ add_right_comm _ _ _) u
  have hu' : (fun c : CubicalCell ProbeLattice (Fin 3) k ↦
      u ⟨c.site + periodVec m z, c.dirs⟩) = u :=
    funext fun c ↦ hu c.site z c.dirs
  rw [hu'] at h
  exact (congrFun h ⟨x, I⟩).symm

/-- **The coboundary commutes with the descent to the torus.** -/
theorem coboundary_descend [∀ i, NeZero (m i)] {R : Type*} [CommRing R] {k : ℕ}
    {u : CubicalCell ProbeLattice (Fin 3) k → R} (hu : IsPeriodicCochain (m := m) u) :
    coboundary (torusStep m) k (descend (m := m) u) =
      descend (m := m) (coboundary (fun i ↦ (Pi.single i 1 : ProbeLattice)) k u) := by
  have h := coboundary_comp (R := R) (e := fun i ↦ (Pi.single i 1 : ProbeLattice))
    (e' := torusStep m) (φ := cubicProjHom m) (k := k) (fun y i ↦ map_add _ _ _)
    (descend (m := m) u)
  have hu' : (fun c : CubicalCell ProbeLattice (Fin 3) k ↦
      descend (m := m) u ⟨cubicProjHom m c.site, c.dirs⟩) = u :=
    funext fun c ↦ descend_apply_cubicProjHom hu c.site c.dirs
  rw [hu'] at h
  funext c
  have := congrFun h ⟨torusLift m c.site, c.dirs⟩
  simp only [cubicProjHom_torusLift] at this
  exact this.symm

/-- `β` is periodic for the periods `η (mᵢ zᵢ)` of the torus of sides `η mᵢ`. -/
def IsTorusPeriodic (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) : Prop :=
  ∀ μ ν y z, β μ ν (y + latticePoint η (periodVec m z)) = β μ ν y

theorem isPeriodicCochain_probeSource {η : ℝ} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : IsTorusPeriodic (m := m) η β) : IsPeriodicCochain (m := m) (probeSource η β) := by
  intro x z I
  simp only [probeSource]
  change √η * cubeAverage η (probePotential η β (CubicalCell.linkEquiv.symm ⟨x, I⟩).2)
      (latticePoint η (x + periodVec m z) + _) = _
  rw [latticePoint_add, add_right_comm,
    cubeAverage_periodic (probePotential_periodic (fun μ ν y ↦ hβ μ ν y z) η _)]
  rfl

theorem isPeriodicCochain_plaquetteSample {η : ℝ} {g : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hg : IsTorusPeriodic (m := m) η g) : IsPeriodicCochain (m := m) (plaquetteSample η g) := by
  intro x z I
  simp only [plaquetteSample]
  change η * √η * cubeAverage η _ (latticePoint η (x + periodVec m z) + _) = _
  rw [latticePoint_add, add_right_comm, cubeAverage_periodic (fun y ↦ hg _ _ y z)]
  rfl

theorem isTorusPeriodic_probeTest {η : ℝ} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : IsTorusPeriodic (m := m) η β) : IsTorusPeriodic (m := m) η (probeTest η β) :=
  fun μ ν y z ↦ probeTest_periodic (fun μ' ν' y' ↦ hβ μ' ν' y' z) η μ ν y

variable (m) in
/-- **The probe source on the torus** `∏ᵢ ℤ/mᵢ`, of a two-form periodic for the periods of the
physical torus of sides `η mᵢ`. -/
noncomputable def torusProbeSource (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1 → ℝ :=
  descend (m := m) (probeSource η β)

variable (m) in
/-- The plaquette cochain `g_{[η]}` on the torus. -/
noncomputable def torusPlaquetteSample (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2 → ℝ :=
  descend (m := m) (plaquetteSample η g)

/-- **The curvature of the torus probe source** ([RRM1] `eq:cells-source-curvature`, periodized):
`d â = (f^η)_{[η]}` on the torus. -/
theorem coboundary_torusProbeSource [∀ i, NeZero (m i)] {η : ℝ} (hη : η ≠ 0)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβc : ∀ μ ν, Continuous (β μ ν))
    (hβ : IsTorusPeriodic (m := m) η β) :
    coboundary (torusStep m) 1 (torusProbeSource m η β) =
      torusPlaquetteSample m η (probeTest η β) := by
  rw [torusProbeSource, coboundary_descend (isPeriodicCochain_probeSource hβ),
    coboundary_probeSource hη hβc]
  rfl

/-- **The probe observable** ([RRM1] `eq:cells-observable`): pairing the curvature of the probe
with a field strength `F` is `F♯(f^η)`, the pairing of `F` with the plaquette cochain of the test
two-form. -/
theorem sum_coboundary_torusProbeSource_mul [∀ i, NeZero (m i)] {η : ℝ} (hη : η ≠ 0)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβc : ∀ μ ν, Continuous (β μ ν))
    (hβ : IsTorusPeriodic (m := m) η β) [∀ i, Fintype (ZMod (m i))]
    (F : CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2 → ℝ) :
    ∑ σ, coboundary (torusStep m) 1 (torusProbeSource m η β) σ * F σ =
      ∑ σ, torusPlaquetteSample m η (probeTest η β) σ * F σ := by
  rw [coboundary_torusProbeSource hη hβc hβ]

end AbelianGauge
