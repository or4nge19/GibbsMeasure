/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Isometry
public import GibbsMeasure.Model.AbelianGauge.ProbeVariance
public import GibbsMeasure.Specification.RandomField.LatticeMirror
public import GibbsMeasure.Specification.RandomField.PeriodicExtension
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Placements of the probe: translations, reflections, transversality, periodization

The probe of `ProbeSource` for a two-form `β` on `ℝ³` (`probeSource`, `plaquetteSample`,
`probeTest`) is compatible with the Euclidean motions that place it in a reference cell, it is
coexact, and its periodization on a torus that is wider than its support keeps its counting norm,
while separated placements have orthogonal curvatures.

## Main results

* Translations (`translateForm v β = β(· - v)`): `probeTest_translateForm`; for `v = η w` on the
  mesh, `probeSource_translateForm`, `plaquetteSample_translateForm` (the probe of the translate is
  the translated cochain) and `tsum_plaquetteSample_translateForm_sq` (the counting norm is
  invariant).
* Coordinate reflections (`reflectPoint μ h`: `y_μ ↦ h - y_μ`; `reflectForm μ h β`:
  `(Uβ)_{αγ} = s_α s_γ β_{αγ} ∘ R`, the wall maps of [RRM1] §4): the cube average and the centred
  differences are equivariant (`cubeAverage_comp_reflectPoint`, `centeredDiff_comp_reflectPoint`),
  `probeTest_reflectForm`, and for `h = η a` the probe and the plaquette sample of `Uβ` are the
  oriented pullbacks along the lattice reflection `LatticeReflection.coordinatePlane μ a`
  (`probeSource_reflectForm`, `plaquetteSample_reflectForm`), so the counting norm is invariant
  (`tsum_plaquetteSample_reflectForm_sq`).
* Transversality ([RRM1] §2, "the source is transverse"): `probeSource_eq_smul_codiff`,
  `â = η⁻² d* (β_{[η]})` for an antisymmetric continuous `β` (`a^o_η = d_η^* b_η`); on the torus,
  `codiff_descend` and `sum_torusProbeSource_mul_eq_zero`: `∑_b â(b) u(b) = 0` for every closed
  bond cochain `u`.
* Periodization ([RRM1] §4): a two-form supported in the cube `‖y - z‖ ≤ r` has its plaquette
  sample on the sites `‖η x - z‖ ≤ r + η` (`norm_latticePoint_sub_le_of_plaquetteSample_ne_zero`),
  hence finitely supported (`finite_support_plaquetteSample`); its image on the torus
  `∏ᵢ ℤ/mᵢ` (`Finsupp.mapDomain` along `RandomField.torusCell`, the periodization) has the
  covering counting norm when `2(r + η) < η mᵢ` (`normSq_mapDomain_plaquetteSample`), and two
  placements separated in one coordinate on the circle of length `η mᵢ` have orthogonal periodized
  curvatures (`pairing_mapDomain_plaquetteSample_eq_zero`, [RRM1] `eq:cells-orthogonality`).

With `tsum_coboundary_probeSource_sq`, the counting norm of the plaquette sample of `probeTest η β`
is the variance `v_η = latticeVariance η β`, so a periodized cell copy has variance `v_η`, and
distinct copies are orthogonal. The arithmetic of the reference cells of [RRM1] §4 (the side
`ℓ_c = R*/(2L)`, the admitted placements `v + Q_β ⊂ [ℓ_c/8, 7ℓ_c/8]³`, the stop-scale counts
`p_β`, `d_sep`) is not in this file.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §2
  (lines 383–503) and §4 (lines 1584–1777).

## Searches

The carrier has the lattice reflections and their oriented pullback
(`CubicalCochain.LatticeReflection`, `LatticeReflection.coordinatePlane`, `pullback_eq`,
`orientation`), the periodic extension and the image cochain of a finitely supported cochain
(`RandomField.periodicExtension`, `RandomField.torusCell`, `normSq_mapDomain_of_injOn`), and
`coboundary_comp`; `codiff_comp` (`CubicalCochain/Hodge.lean`) and
`LatticeReflection.tsum_pullback_sq` (`CubicalCochain/Isometry.lean`) are added there. No
translation or reflection of a smooth two-form compatible with cube averages in Mathlib or the
carrier (searched `translateForm`, `reflectForm`, `reflectPoint`, `comp_reflect`, `cubeAverage`).
-/

@[expose] public section

open Finset MeasureTheory Set CubicalCochain
open scoped ContDiff

namespace AbelianGauge

/-! ### Translations -/

/-- The translate `(τ_v β)(y) = β(y - v)` of a two-form. -/
def translateForm (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    Fin 3 → Fin 3 → ProbeSpace → ℝ := fun μ ν y ↦ β μ ν (y - v)

theorem translateForm_eq (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (μ ν : Fin 3) :
    translateForm v β μ ν = fun y ↦ β μ ν (y - v) :=
  rfl

theorem centeredDiff_comp_sub (η : ℝ) (μ : Fin 3) (g : ProbeSpace → ℝ) (v y : ProbeSpace) :
    centeredDiff η μ (fun w ↦ g (w - v)) y = centeredDiff η μ g (y - v) := by
  simp only [centeredDiff, sub_right_comm y v, add_sub_right_comm y _ v]

theorem cubeAverage_comp_sub (η : ℝ) (g : ProbeSpace → ℝ) (v y : ProbeSpace) :
    cubeAverage η (fun w ↦ g (w - v)) y = cubeAverage η g (y - v) := by
  have := cubeAverage_comp_add η g (-v) y
  simp only [← sub_eq_add_neg] at this
  exact this

theorem probePotential_translateForm (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (ν : Fin 3) :
    probePotential η (translateForm v β) ν = fun y ↦ probePotential η β ν (y - v) := by
  funext y
  simp only [probePotential, translateForm_eq, centeredDiff_comp_sub]

/-- **The test form of a translate is the translate of the test form.** -/
theorem probeTest_translateForm (η : ℝ) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    probeTest η (translateForm v β) = translateForm v (probeTest η β) := by
  funext μ ν y
  simp only [probeTest, translateForm_eq, probePotential_translateForm, centeredDiff_comp_sub]

theorem latticePoint_sub (η : ℝ) (x y : ProbeLattice) :
    latticePoint η (x - y) = latticePoint η x - latticePoint η y := by
  ext i
  simp [latticePoint, mul_sub]

/-- **Translation compatibility of the probe source**: the probe of `τ_{ηw} β` is the probe of `β`
translated by `w`. -/
theorem probeSource_translateForm (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (w : ProbeLattice)
    (c : CubicalCell ProbeLattice (Fin 3) 1) :
    probeSource η (translateForm (latticePoint η w) β) c =
      probeSource η β ⟨c.site - w, c.dirs⟩ := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
  have hc : (⟨(CubicalCell.linkEquiv (x, ν)).site - w, (CubicalCell.linkEquiv (x, ν)).dirs⟩ :
      CubicalCell ProbeLattice (Fin 3) 1) = CubicalCell.linkEquiv (x - w, ν) := rfl
  rw [hc, probeSource_link, probeSource_link, probePotential_translateForm, cubeAverage_comp_sub,
    latticePoint_sub, sub_add_eq_add_sub]

/-- **Translation compatibility of the plaquette sample.** -/
theorem plaquetteSample_translateForm (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (w : ProbeLattice) (c : CubicalCell ProbeLattice (Fin 3) 2) :
    plaquetteSample η (translateForm (latticePoint η w) g) c =
      plaquetteSample η g ⟨c.site - w, c.dirs⟩ := by
  obtain ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, rfl⟩ := CubicalCell.plaquetteEquiv.surjective c
  have hc : (⟨(CubicalCell.plaquetteEquiv (x, ⟨(μ, ν), h⟩)).site - w,
      (CubicalCell.plaquetteEquiv (x, ⟨(μ, ν), h⟩)).dirs⟩ : CubicalCell ProbeLattice (Fin 3) 2) =
      CubicalCell.plaquetteEquiv (x - w, ⟨(μ, ν), h⟩) := rfl
  rw [hc, plaquetteSample_plaquette, plaquetteSample_plaquette]
  rw [translateForm_eq, cubeAverage_comp_sub, latticePoint_sub, sub_add_eq_add_sub]

/-! ### Coordinate reflections -/

/-- The sign `s_α` of the reflection in a coordinate plane normal to `e_μ`: `-1` for `α = μ`. -/
def reflSign (μ α : Fin 3) : ℝ := if α = μ then -1 else 1

theorem reflSign_mul_self (μ α : Fin 3) : reflSign μ α * reflSign μ α = 1 := by
  unfold reflSign; split_ifs <;> norm_num

/-- The reflection `y_μ ↦ h - y_μ` in the plane `y_μ = h/2`. -/
def reflectPoint (μ : Fin 3) (h : ℝ) (y : ProbeSpace) : ProbeSpace :=
  Function.update y μ (h - y μ)

theorem reflectPoint_add_smul (μ : Fin 3) (h : ℝ) (y : ProbeSpace) (α : Fin 3) (t : ℝ) :
    reflectPoint μ h (y + t • unitVec α) = reflectPoint μ h y + (reflSign μ α * t) • unitVec α := by
  funext i
  by_cases hi : i = μ
  · subst hi
    by_cases hα : α = i
    · subst hα; simp [reflectPoint, reflSign]; ring
    · simp [reflectPoint, reflSign, hα, Ne.symm hα]
  · by_cases hα : α = μ
    · subst hα; simp [reflectPoint, reflSign, hi]
    · simp [reflectPoint, reflSign, hi, hα]

theorem reflectPoint_sub_smul (μ : Fin 3) (h : ℝ) (y : ProbeSpace) (α : Fin 3) (t : ℝ) :
    reflectPoint μ h (y - t • unitVec α) = reflectPoint μ h y - (reflSign μ α * t) • unitVec α := by
  rw [sub_eq_add_neg, ← neg_smul, reflectPoint_add_smul, mul_neg, neg_smul, ← sub_eq_add_neg]

theorem reflectPoint_add (μ : Fin 3) (h : ℝ) (y z : ProbeSpace) :
    reflectPoint μ h (y + z) = reflectPoint μ h y + reflectPoint μ 0 z := by
  funext i
  by_cases hi : i = μ
  · subst hi; simp [reflectPoint]; ring
  · simp [reflectPoint, hi]

theorem reflectPoint_reflectPoint (μ : Fin 3) (h : ℝ) (y : ProbeSpace) :
    reflectPoint μ h (reflectPoint μ h y) = y := by
  funext i
  by_cases hi : i = μ
  · subst hi; simp [reflectPoint]
  · simp [reflectPoint, hi]

theorem measurable_reflectPoint (μ : Fin 3) (h : ℝ) : Measurable (reflectPoint μ h) := by
  unfold reflectPoint
  fun_prop

/-- The reflection as a measurable equivalence. -/
def reflectEquiv (μ : Fin 3) (h : ℝ) : ProbeSpace ≃ᵐ ProbeSpace where
  toFun := reflectPoint μ h
  invFun := reflectPoint μ h
  left_inv := reflectPoint_reflectPoint μ h
  right_inv := reflectPoint_reflectPoint μ h
  measurable_toFun := measurable_reflectPoint μ h
  measurable_invFun := measurable_reflectPoint μ h

theorem measurePreserving_reflectPoint_zero (μ : Fin 3) :
    MeasurePreserving (reflectPoint μ 0) volume volume := by
  have e : reflectPoint μ 0 = fun z i ↦ (fun t : ℝ ↦ if i = μ then -t else t) (z i) := by
    funext z i
    by_cases hi : i = μ
    · subst hi; simp [reflectPoint]
    · simp [reflectPoint, hi]
  rw [e]
  refine volume_preserving_pi (α' := fun _ : Fin 3 ↦ ℝ) (β' := fun _ : Fin 3 ↦ ℝ)
    (f := fun i (t : ℝ) ↦ if i = μ then -t else t) fun i ↦ ?_
  by_cases hi : i = μ
  · simp only [hi, ite_true]; exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [hi, ite_false]; exact MeasurePreserving.id (volume : Measure ℝ)

theorem preimage_reflectPoint_zero_meshCube (μ : Fin 3) (η : ℝ) :
    reflectPoint μ 0 ⁻¹' meshCube η = meshCube η := by
  ext z
  simp only [meshCube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i = μ
  · subst hi
    simp only [reflectPoint, Function.update_self, zero_sub]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · simp [reflectPoint, hi]

/-- **The cube average commutes with the coordinate reflections.** -/
theorem cubeAverage_comp_reflectPoint (η : ℝ) (μ : Fin 3) (h : ℝ) (g : ProbeSpace → ℝ)
    (y : ProbeSpace) :
    cubeAverage η (fun w ↦ g (reflectPoint μ h w)) y = cubeAverage η g (reflectPoint μ h y) := by
  simp only [cubeAverage, reflectPoint_add]
  congr 1
  have := (measurePreserving_reflectPoint_zero μ).setIntegral_preimage_emb
    (reflectEquiv μ 0).measurableEmbedding (fun z ↦ g (reflectPoint μ h y + z)) (meshCube η)
  rw [preimage_reflectPoint_zero_meshCube] at this
  exact this

/-- **The centred differences anticommute with the reflection in their direction.** -/
theorem centeredDiff_comp_reflectPoint (η : ℝ) (μ α : Fin 3) (h : ℝ) (g : ProbeSpace → ℝ)
    (y : ProbeSpace) :
    centeredDiff η α (fun w ↦ g (reflectPoint μ h w)) y =
      reflSign μ α * centeredDiff η α g (reflectPoint μ h y) := by
  simp only [centeredDiff, reflectPoint_add_smul, reflectPoint_sub_smul]
  unfold reflSign
  split_ifs
  · simp only [neg_mul, one_mul, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  · simp

theorem centeredDiff_const_mul (η c : ℝ) (α : Fin 3) (g : ProbeSpace → ℝ) (y : ProbeSpace) :
    centeredDiff η α (fun w ↦ c * g w) y = c * centeredDiff η α g y := by
  simp only [centeredDiff]
  ring

/-- The reflected two-form `(U β)_{αγ}(y) = s_α s_γ β_{αγ}(R y)`, `R` the reflection in the plane
`y_μ = h/2`. -/
def reflectForm (μ : Fin 3) (h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    Fin 3 → Fin 3 → ProbeSpace → ℝ :=
  fun α γ y ↦ reflSign μ α * reflSign μ γ * β α γ (reflectPoint μ h y)

theorem reflectForm_eq (μ : Fin 3) (h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (α γ : Fin 3) :
    reflectForm μ h β α γ = fun y ↦ reflSign μ α * reflSign μ γ * β α γ (reflectPoint μ h y) :=
  rfl

theorem probePotential_reflectForm (η : ℝ) (μ : Fin 3) (h : ℝ)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (ν : Fin 3) :
    probePotential η (reflectForm μ h β) ν =
      fun y ↦ reflSign μ ν * probePotential η β ν (reflectPoint μ h y) := by
  funext y
  simp only [probePotential, reflectForm_eq, centeredDiff_const_mul,
    centeredDiff_comp_reflectPoint, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  linear_combination (reflSign μ ν * centeredDiff η α (β α ν) (reflectPoint μ h y)) *
    reflSign_mul_self μ α

/-- **The test form of a reflected two-form is the reflected test form.** -/
theorem probeTest_reflectForm (η : ℝ) (μ : Fin 3) (h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    probeTest η (reflectForm μ h β) = reflectForm μ h (probeTest η β) := by
  funext α γ y
  simp only [probeTest, reflectForm_eq, probePotential_reflectForm, centeredDiff_const_mul,
    centeredDiff_comp_reflectPoint]
  ring

/-! ### Reflection compatibility on cochains -/

theorem cast_coordinatePlane_sign (μ a ν) :
    (((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign ν : ℤ) : ℝ) = reflSign μ ν := by
  simp only [LatticeReflection.coordinatePlane, reflSign]
  split_ifs <;> simp

theorem filter_coordinatePlane_sign (μ : Fin 3) (a : ℤ) (I : Finset (Fin 3)) :
    I.filter (fun i ↦ (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i = -1) =
      I.filter (· = μ) := by
  refine Finset.filter_congr fun i _ ↦ ?_
  simp only [LatticeReflection.coordinatePlane]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    decide

theorem orientation_coordinatePlane (μ : Fin 3) (a : ℤ) (I : Finset (Fin 3)) :
    orientation (R := ℝ) (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs
      (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign I =
      ∏ i ∈ I, (((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i : ℤ) : ℝ) := by
  rw [orientation, Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun b _ ↦
    ite_eq_right fun h ↦ lt_asymm h.1 h.2, mul_one]

/-- The reflection of a cell centre `η x + (η/2) ∑_{i ∈ I} e_i` is the centre of the image cell. -/
theorem reflectPoint_cellCentre (η : ℝ) (μ : Fin 3) (a : ℤ) (x : ProbeLattice)
    (I : Finset (Fin 3)) :
    reflectPoint μ (η * a) (latticePoint η x + (η / 2) • ∑ i ∈ I, unitVec i) =
      latticePoint η ((LatticeReflection.coordinatePlane μ a).toFun x -
        ∑ i ∈ I with (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i = -1,
          unitStep (Fin 3) ((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs i)) +
        (η / 2) • ∑ i ∈ I, unitVec i := by
  rw [filter_coordinatePlane_sign, Finset.filter_eq']
  funext j
  have hd : (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs = Equiv.refl _ := rfl
  by_cases hj : j = μ
  · subst hj
    by_cases hI : j ∈ I
    · simp [reflectPoint, latticePoint, hI, hd, LatticeReflection.coordinatePlane_apply,
        Finset.sum_apply, Pi.single_apply]
      ring
    · simp [reflectPoint, latticePoint, hI, hd, LatticeReflection.coordinatePlane_apply,
        Finset.sum_apply, Pi.single_apply]
      ring
  · split_ifs <;> simp [reflectPoint, latticePoint, hj, hd, LatticeReflection.coordinatePlane_apply,
      Finset.sum_apply, Pi.single_apply]

theorem cubeAverage_reflectForm (η : ℝ) (μ : Fin 3) (h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (α γ : Fin 3) (y : ProbeSpace) :
    cubeAverage η (reflectForm μ h β α γ) y =
      reflSign μ α * reflSign μ γ * cubeAverage η (β α γ) (reflectPoint μ h y) := by
  rw [reflectForm_eq, cubeAverage_const_mul, cubeAverage_comp_reflectPoint]

/-- **Reflection compatibility of the probe source**: the probe of the reflected two-form `U β`,
reflected in the plane `y_μ = ηa/2`, is the oriented pullback of the probe of `β` along the
lattice reflection `x_μ ↦ a - x_μ` (`LatticeReflection.coordinatePlane`). -/
theorem probeSource_reflectForm (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (μ : Fin 3)
    (a : ℤ) :
    probeSource η (reflectForm μ (η * a) β) =
      pullback (LatticeReflection.coordinatePlane μ a).toFun
        (LatticeReflection.coordinatePlane μ a).dirs (LatticeReflection.coordinatePlane μ a).sign
        (unitStep (Fin 3)) 1 (probeSource η β) := by
  funext c
  obtain ⟨⟨x, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
  rw [pullback_apply, probeSource_link]
  have hdirs : ((CubicalCell.linkEquiv (x, ν)).dirs : Finset (Fin 3)) = {ν} := rfl
  have hcell : (⟨(LatticeReflection.coordinatePlane μ a).toFun (CubicalCell.linkEquiv (x, ν)).site -
      ∑ i ∈ ((CubicalCell.linkEquiv (x, ν)).dirs : Finset (Fin 3)) with
        (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i = -1,
        unitStep (Fin 3) ((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs i),
      Set.powersetCard.map 1 (LatticeReflection.coordinatePlane μ a).dirs.toEmbedding
        (CubicalCell.linkEquiv (x, ν)).dirs⟩ : CubicalCell ProbeLattice (Fin 3) 1) =
      CubicalCell.linkEquiv ((LatticeReflection.coordinatePlane μ a).toFun x -
        ∑ i ∈ ({ν} : Finset (Fin 3)) with
          (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i = -1,
          unitStep (Fin 3) ((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs i), ν) := by
    refine CubicalCell.ext rfl (Subtype.ext ?_)
    simp [Set.powersetCard.val_map, LatticeReflection.coordinatePlane]
  rw [hcell, probeSource_link, hdirs, probePotential_reflectForm, cubeAverage_const_mul,
    cubeAverage_comp_reflectPoint]
  have hc := reflectPoint_cellCentre η μ a x {ν}
  rw [Finset.sum_singleton] at hc
  rw [hc, orientation_coordinatePlane, Finset.prod_singleton, cast_coordinatePlane_sign]
  ring

/-- **Reflection compatibility of the plaquette sample.** -/
theorem plaquetteSample_reflectForm (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (μ : Fin 3)
    (a : ℤ) :
    plaquetteSample η (reflectForm μ (η * a) g) =
      pullback (LatticeReflection.coordinatePlane μ a).toFun
        (LatticeReflection.coordinatePlane μ a).dirs (LatticeReflection.coordinatePlane μ a).sign
        (unitStep (Fin 3)) 2 (plaquetteSample η g) := by
  funext c
  obtain ⟨⟨x, ⟨⟨α, γ⟩, hαγ⟩⟩, rfl⟩ := CubicalCell.plaquetteEquiv.surjective c
  rw [pullback_apply, plaquetteSample_plaquette]
  have hdirs : ((CubicalCell.plaquetteEquiv (x, ⟨(α, γ), hαγ⟩)).dirs : Finset (Fin 3)) =
      {α, γ} := rfl
  have hcell : (⟨(LatticeReflection.coordinatePlane μ a).toFun
        (CubicalCell.plaquetteEquiv (x, ⟨(α, γ), hαγ⟩)).site -
      ∑ i ∈ ((CubicalCell.plaquetteEquiv (x, ⟨(α, γ), hαγ⟩)).dirs : Finset (Fin 3)) with
        (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i = -1,
        unitStep (Fin 3) ((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs i),
      Set.powersetCard.map 2 (LatticeReflection.coordinatePlane μ a).dirs.toEmbedding
        (CubicalCell.plaquetteEquiv (x, ⟨(α, γ), hαγ⟩)).dirs⟩ :
        CubicalCell ProbeLattice (Fin 3) 2) =
      CubicalCell.plaquetteEquiv ((LatticeReflection.coordinatePlane μ a).toFun x -
        ∑ i ∈ ({α, γ} : Finset (Fin 3)) with
          (LatticeReflection.coordinatePlane (ι := Fin 3) μ a).sign i = -1,
          unitStep (Fin 3) ((LatticeReflection.coordinatePlane (ι := Fin 3) μ a).dirs i),
        ⟨(α, γ), hαγ⟩) := by
    refine CubicalCell.ext rfl (Subtype.ext ?_)
    simp [Set.powersetCard.val_map, LatticeReflection.coordinatePlane]
  rw [hcell, plaquetteSample_plaquette, hdirs, cubeAverage_reflectForm]
  have hc := reflectPoint_cellCentre η μ a x {α, γ}
  rw [Finset.sum_pair hαγ.ne] at hc
  rw [hc, orientation_coordinatePlane, Finset.prod_pair hαγ.ne, cast_coordinatePlane_sign,
    cast_coordinatePlane_sign]
  simp only [smul_add]
  ring

/-! ### Transversality -/

theorem extend_plaquette (S : CubicalCell ProbeLattice (Fin 3) 2 → ℝ) (y : ProbeLattice)
    {a b : Fin 3} (h : a < b) :
    extend 2 S y {a, b} = S (CubicalCell.plaquetteEquiv (y, ⟨(a, b), h⟩)) := by
  rw [extend_apply_of_card_eq _ _ (Finset.card_pair h.ne)]
  rfl

theorem latticePoint_sub_single (η : ℝ) (x : ProbeLattice) (j : Fin 3) :
    latticePoint η (x - Pi.single j 1) = latticePoint η x - η • unitVec j := by
  rw [latticePoint_sub]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp [latticePoint]
  · simp [latticePoint, h]

/-- **The probe source is a coexact cochain** ([RRM1] §2, "the source is transverse"): for an
antisymmetric continuous two-form, `â = η⁻² d* (β_{[η]})`, the adjoint coboundary of the plaquette
sample of `β` (`a^o_η = d_η^* b_η` in mesh units). -/
theorem probeSource_eq_smul_codiff {η : ℝ} (hη : η ≠ 0) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) (hanti : ∀ μ ν y, β ν μ y = -β μ ν y) :
    probeSource η β =
      (η ^ 2)⁻¹ • codiff (fun i ↦ (Pi.single i 1 : ProbeLattice)) 1 (plaquetteSample η β) := by
  funext c
  obtain ⟨⟨x, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
  have hdirs : ((CubicalCell.linkEquiv (x, ν)).dirs : Finset (Fin 3)) = {ν} := rfl
  have hsite : (CubicalCell.linkEquiv (x, ν)).site = x := rfl
  rw [probeSource_link, Pi.smul_apply, smul_eq_mul]
  change _ = (η ^ 2)⁻¹ * totalCodiff (fun i ↦ (Pi.single i 1 : ProbeLattice))
    (extend 2 (plaquetteSample η β)) x {ν}
  rw [totalCodiff_apply]
  set p := latticePoint η x + (η / 2) • unitVec ν
  have hJ : cubeAverage η (probePotential η β ν) p =
      -∑ j ∈ univ.filter (· ≠ ν), centeredDiff η j (cubeAverage η (β j ν)) p := by
    unfold probePotential
    rw [cubeAverage_neg, cubeAverage_sum _ (fun j _ ↦ continuous_centeredDiff η j (hβ j ν))]
    simp only [cubeAverage_centeredDiff (hβ _ ν)]
  have hfilter : univ.filter (· ∉ ({ν} : Finset (Fin 3))) = univ.filter (· ≠ ν) := by
    ext j; simp
  rw [hJ, hfilter, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j ≠ ν := (Finset.mem_filter.1 hj).2
  have e1 : latticePoint η (x - Pi.single j 1) + (η / 2) • (unitVec j + unitVec ν) =
      p - (η / 2) • unitVec j := by
    rw [latticePoint_sub_single]; simp only [p]; module
  have e2 : latticePoint η x + (η / 2) • (unitVec j + unitVec ν) = p + (η / 2) • unitVec j := by
    simp only [p]; module
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hins : insert j ({ν} : Finset (Fin 3)) = {j, ν} := rfl
    rw [hins, extend_plaquette _ _ hlt, extend_plaquette _ _ hlt, plaquetteSample_plaquette,
      plaquetteSample_plaquette, Finset.filter_singleton, ite_eq_right (not_lt.2 hlt.le),
      Finset.card_empty, pow_zero, one_mul, e1, e2]
    unfold centeredDiff
    field_simp
    ring
  · have hins : insert j ({ν} : Finset (Fin 3)) = {ν, j} := Finset.pair_comm _ _
    have hneg : β ν j = fun y ↦ -β j ν y := funext (hanti j ν)
    rw [hins, extend_plaquette _ _ hgt, extend_plaquette _ _ hgt, plaquetteSample_plaquette,
      plaquetteSample_plaquette, Finset.filter_singleton, ite_eq_left hgt, Finset.card_singleton,
      pow_one, hneg, cubeAverage_neg, cubeAverage_neg, add_comm (unitVec ν), e1, e2]
    unfold centeredDiff
    field_simp
    ring

variable {m : Fin 3 → ℕ}

theorem codiff_descend [∀ i, NeZero (m i)] {R : Type*} [CommRing R] {k : ℕ}
    {u : CubicalCell ProbeLattice (Fin 3) (k + 1) → R} (hu : IsPeriodicCochain (m := m) u) :
    codiff (torusStep m) k (descend (m := m) u) =
      descend (m := m) (codiff (fun i ↦ (Pi.single i 1 : ProbeLattice)) k u) := by
  have h := codiff_comp (R := R) (e := fun i ↦ (Pi.single i 1 : ProbeLattice))
    (e' := torusStep m) (φ := cubicProjHom m) (k := k) (fun y i ↦ map_sub _ _ _)
    (descend (m := m) u)
  have hu' : (fun c : CubicalCell ProbeLattice (Fin 3) (k + 1) ↦
      descend (m := m) u ⟨cubicProjHom m c.site, c.dirs⟩) = u :=
    funext fun c ↦ descend_apply_cubicProjHom hu c.site c.dirs
  rw [hu'] at h
  funext c
  have := congrFun h ⟨ZMod.torusLift c.site, c.dirs⟩
  simp only [cubicProjHom_torusLift] at this
  exact this.symm

/-- **The torus probe is orthogonal to the closed bond cochains** ([RRM1] §2, transversality of
the periodized source): `∑_b â(b) u(b) = 0` whenever `d u = 0`. -/
theorem sum_torusProbeSource_mul_eq_zero [∀ i, NeZero (m i)] {η : ℝ} (hη : η ≠ 0)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβc : ∀ μ ν, Continuous (β μ ν))
    (hanti : ∀ μ ν y, β ν μ y = -β μ ν y) (hβ : IsTorusPeriodic (m := m) η β)
    {u : CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1 → ℝ} (hu : coboundary (torusStep m) 1 u = 0) :
    ∑ c, torusProbeSource m η β c * u c = 0 := by
  have h : torusProbeSource m η β =
      (η ^ 2)⁻¹ • codiff (torusStep m) 1 (torusPlaquetteSample m η β) := by
    rw [torusPlaquetteSample, codiff_descend (isPeriodicCochain_plaquetteSample hβ),
      torusProbeSource, probeSource_eq_smul_codiff hη hβc hanti]
    rfl
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [sum_codiff_mul, hu]
  simp

/-! ### Counting norms under translations and reflections -/

/-- **The counting norm of a plaquette sample is translation invariant.** -/
theorem tsum_plaquetteSample_translateForm_sq (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (w : ProbeLattice) :
    ∑' σ, plaquetteSample η (translateForm (latticePoint η w) g) σ ^ 2 =
      ∑' σ, plaquetteSample η g σ ^ 2 := by
  let e : CubicalCell ProbeLattice (Fin 3) 2 ≃ CubicalCell ProbeLattice (Fin 3) 2 :=
    { toFun := fun σ ↦ ⟨σ.site - w, σ.dirs⟩
      invFun := fun σ ↦ ⟨σ.site + w, σ.dirs⟩
      left_inv := fun σ ↦ by simp
      right_inv := fun σ ↦ by simp }
  simp only [plaquetteSample_translateForm]
  exact e.tsum_eq (fun σ ↦ plaquetteSample η g σ ^ 2)

/-- **The counting norm of a plaquette sample is reflection invariant.** -/
theorem tsum_plaquetteSample_reflectForm_sq (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (μ : Fin 3) (a : ℤ) :
    ∑' σ, plaquetteSample η (reflectForm μ (η * a) g) σ ^ 2 = ∑' σ, plaquetteSample η g σ ^ 2 := by
  rw [plaquetteSample_reflectForm]
  exact (LatticeReflection.coordinatePlane μ a).tsum_pullback_sq _

/-! ### Bounded support and the periodized curvature -/

theorem norm_smul_unitVec_add_le {η : ℝ} (hη : 0 ≤ η) {μ ν : Fin 3} (h : μ ≠ ν) :
    ‖(η / 2) • (unitVec μ + unitVec ν)‖ ≤ η / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ((pi_norm_le_iff_of_nonneg zero_le_one).2 ?_)
  intro i
  by_cases hi : i = μ
  · subst hi; simp [h]
  · by_cases hi' : i = ν
    · subst hi'; simp [hi]
    · simp [hi, hi']

/-- The plaquette sample of a two-form supported in the cube `‖y - z‖ ≤ r` lives on the plaquettes
with sites `‖η x - z‖ ≤ r + η`. -/
theorem norm_latticePoint_sub_le_of_plaquetteSample_ne_zero {g : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} {r : ℝ} (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 ≤ η)
    {σ : CubicalCell ProbeLattice (Fin 3) 2} (hσ : plaquetteSample η g σ ≠ 0) :
    ‖latticePoint η σ.site - z‖ ≤ r + η := by
  obtain ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, rfl⟩ := CubicalCell.plaquetteEquiv.surjective σ
  rw [plaquetteSample_plaquette] at hσ
  have hc : ‖latticePoint η x + (η / 2) • (unitVec μ + unitVec ν) - z‖ ≤ r + η / 2 := by
    by_contra hc
    push Not at hc
    exact hσ (by rw [cubeAverage_eq_zero_of_far (hg μ ν) hη hc, mul_zero])
  have hs := norm_smul_unitVec_add_le hη h.ne
  change ‖latticePoint η x - z‖ ≤ r + η
  calc ‖latticePoint η x - z‖ =
        ‖(latticePoint η x + (η / 2) • (unitVec μ + unitVec ν) - z) -
          (η / 2) • (unitVec μ + unitVec ν)‖ := by congr 1; abel
    _ ≤ (r + η / 2) + η / 2 := (norm_sub_le _ _).trans (add_le_add hc hs)
    _ = r + η := by ring

/-- **The plaquette sample of a two-form of bounded support is finitely supported.** -/
theorem finite_support_plaquetteSample {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    {r : ℝ} (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) :
    (Function.support (plaquetteSample η g)).Finite := by
  set R := r + η
  have hbox : {x : ProbeLattice | ‖latticePoint η x - z‖ ≤ R}.Finite := by
    refine (Set.Finite.pi (t := fun i ↦ Set.Icc ⌈(z i - R) / η⌉ ⌊(z i + R) / η⌋)
      fun i ↦ Set.finite_Icc _ _).subset ?_
    intro x hx
    have hi : ∀ i, |η * x i - z i| ≤ R := fun i ↦
      (norm_le_pi_norm (latticePoint η x - z) i).trans hx
    refine fun i _ ↦ ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · rw [div_le_iff₀ hη]; have := (abs_le.1 (hi i)).1; linarith
    · rw [le_div_iff₀ hη]; have := (abs_le.1 (hi i)).2; linarith
  have h2 : (_ ×ˢ (Set.univ : Set PlaquetteDir)).Finite := hbox.prod Set.finite_univ
  refine (h2.image (CubicalCell.plaquetteEquiv (X := ProbeLattice) (ι := Fin 3))).subset ?_
  intro σ hσ
  refine ⟨CubicalCell.plaquetteEquiv.symm σ, ⟨?_, Set.mem_univ _⟩, Equiv.apply_symm_apply _ _⟩
  exact norm_latticePoint_sub_le_of_plaquetteSample_ne_zero hg hη.le hσ

theorem normSq_ofSupportFinite {S : Type*} (f : S → ℝ) (h : (Function.support f).Finite) :
    RandomField.normSq (Finsupp.ofSupportFinite f h) = ∑' s, f s ^ 2 := by
  classical
  rw [RandomField.normSq, Finsupp.sum, tsum_eq_sum (s := (Finsupp.ofSupportFinite f h).support)]
  · rfl
  · intro s hs
    rw [Finsupp.notMem_support_iff, Finsupp.ofSupportFinite_coe] at hs
    rw [hs, sq, mul_zero]

/-- Cells of `ℤᵈ` with the same image in the torus `∏ᵢ ℤ/mᵢ` and sites closer than the periods
in each coordinate are equal. -/
theorem eq_of_torusCell_eq {d k : ℕ} {m : Fin d → ℕ} {c c' : CubicalCell (Fin d → ℤ) (Fin d) k}
    (h : RandomField.torusCell (cubicProjHom m) k c = RandomField.torusCell (cubicProjHom m) k c')
    (hlt : ∀ i, |c.site i - c'.site i| < m i) : c = c' := by
  have hs := congrArg CubicalCell.site h
  have hd := congrArg CubicalCell.dirs h
  simp only [RandomField.torusCell] at hs hd
  refine CubicalCell.ext (funext fun i ↦ ?_) hd
  have := congrFun hs i
  simp only [cubicProjHom_apply] at this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  have h0 := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_sub_comm]; exact hlt i)
  linarith

/-- **The periodized curvature has the covering norm** when the torus `∏ᵢ ℤ/mᵢ` of physical sides
`η mᵢ` is wider than the support: `‖((g)_{[η]} periodized)‖² = ∑_σ (g_{[η]} σ)²` ([RRM1] §4,
"periodization preserves its counting norm"). -/
theorem normSq_mapDomain_plaquetteSample {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    {r : ℝ} (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) {m : Fin 3 → ℕ}
    (hm : ∀ i, 2 * (r + η) < η * m i)
    (h : (Function.support (plaquetteSample η g)).Finite) :
    RandomField.normSq ((Finsupp.ofSupportFinite _ h).mapDomain
        (RandomField.torusCell (cubicProjHom m) 2)) = ∑' σ, plaquetteSample η g σ ^ 2 := by
  rw [RandomField.normSq_mapDomain_of_injOn, normSq_ofSupportFinite]
  intro c hc c' hc' hcc'
  refine eq_of_torusCell_eq hcc' fun i ↦ ?_
  have hc0 : plaquetteSample η g c ≠ 0 := by
    simpa [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] using hc
  have hc0' : plaquetteSample η g c' ≠ 0 := by
    simpa [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] using hc'
  have h1 := (norm_le_pi_norm _ i).trans (norm_latticePoint_sub_le_of_plaquetteSample_ne_zero hg
    hη.le hc0)
  have h2 := (norm_le_pi_norm _ i).trans (norm_latticePoint_sub_le_of_plaquetteSample_ne_zero hg
    hη.le hc0')
  simp only [Pi.sub_apply, latticePoint, Real.norm_eq_abs] at h1 h2
  have hlt : η * |((c.site i - c'.site i : ℤ) : ℝ)| < η * m i := by
    rw [← abs_of_pos hη, ← abs_mul, abs_of_pos hη]
    calc |η * ((c.site i - c'.site i : ℤ) : ℝ)| =
          |(η * c.site i - z i) - (η * c'.site i - z i)| := by push_cast; ring_nf
      _ ≤ |η * c.site i - z i| + |η * c'.site i - z i| := abs_sub _ _
      _ < η * m i := by linarith [hm i]
  have := lt_of_mul_lt_mul_left hlt hη.le
  exact_mod_cast this

/-- **Separated placements have orthogonal periodized curvatures** ([RRM1] §4, "distinct cell
curvatures have disjoint plaquette supports", the orthogonality `eq:cells-orthogonality`): if the
supports `‖y - z‖ ≤ r`, `‖y - z'‖ ≤ r'` are separated in one coordinate on the circle of length
`η mᵢ`, the torus images of the two plaquette samples have disjoint supports, so their pairing
vanishes. -/
theorem pairing_mapDomain_plaquetteSample_eq_zero {g g' : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z z' : ProbeSpace} {r r' : ℝ} (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hg' : ∀ μ ν y, g' μ ν y ≠ 0 → ‖y - z'‖ ≤ r') {η : ℝ} (hη : 0 < η) {m : Fin 3 → ℕ}
    (hsep : ∃ i, ∀ k : ℤ, r + r' + 2 * η < |z i - z' i - η * m i * k|)
    (h : (Function.support (plaquetteSample η g)).Finite)
    (h' : (Function.support (plaquetteSample η g')).Finite) :
    RandomField.pairing ((Finsupp.ofSupportFinite _ h).mapDomain
        (RandomField.torusCell (cubicProjHom m) 2))
      ⇑((Finsupp.ofSupportFinite _ h').mapDomain (RandomField.torusCell (cubicProjHom m) 2)) =
      0 := by
  classical
  obtain ⟨i, hi⟩ := hsep
  rw [RandomField.pairing, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  suffices hnot : RandomField.torusCell (cubicProjHom m) 2 c ∉
      ((Finsupp.ofSupportFinite _ h').mapDomain
        (RandomField.torusCell (cubicProjHom m) 2)).support by
    rw [Finsupp.notMem_support_iff.1 hnot, mul_zero]
  intro hmem
  obtain ⟨c', hc', hcc'⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
  have hc0 : plaquetteSample η g c ≠ 0 := by
    simpa [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] using hc
  have hc0' : plaquetteSample η g' c' ≠ 0 := by
    simpa [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] using hc'
  have h1 := (norm_le_pi_norm _ i).trans (norm_latticePoint_sub_le_of_plaquetteSample_ne_zero hg
    hη.le hc0)
  have h2 := (norm_le_pi_norm _ i).trans (norm_latticePoint_sub_le_of_plaquetteSample_ne_zero hg'
    hη.le hc0')
  simp only [Pi.sub_apply, latticePoint, Real.norm_eq_abs] at h1 h2
  have hs := congrFun (congrArg CubicalCell.site hcc') i
  simp only [RandomField.torusCell, cubicProjHom_apply] at hs
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hs
  obtain ⟨k, hk⟩ := hs
  have hk' : (c.site i : ℝ) - c'.site i = (m i : ℝ) * k := by exact_mod_cast hk
  have := hi k
  have key : z i - z' i - η * m i * k = (z i - η * c.site i) - (z' i - η * c'.site i) := by
    linear_combination η * hk'
  rw [key] at this
  have h3 := abs_sub (z i - η * c.site i) (z' i - η * c'.site i)
  rw [abs_sub_comm (z i), abs_sub_comm (z' i)] at h3
  linarith

end AbelianGauge
