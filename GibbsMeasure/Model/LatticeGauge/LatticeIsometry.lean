/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Isometry

/-!
# Gauge fields along a lattice isometry

A lattice isometry `φ : CubicalCochain.LatticeIsometry e e'` with all signs `+1` relabels the sites
and the directions of one lattice as those of another, `φ (x + e i) = φ x + e' (σ i)`. It carries

* the links, `⟨x, i⟩ ↦ ⟨φ x, σ i⟩` (`linkEquiv`), hence the gauge fields, `U ↦ U ∘ φ⁻¹`, and the
  product of a measure over the links (`measurePreserving_comp_linkEquiv_symm`);
* the plaquettes, `⟨x, i, j⟩ ↦` the plaquette at `φ x` spanned by `σ i, σ j` (`plaquetteEquiv`),
  with the holonomy of the image the holonomy of the plaquette or its inverse, as `σ` keeps or
  reverses the order of the two directions (`plaquetteHolonomy_plaquetteEquiv`).

The translations `x ↦ x + a` are such isometries (`translate`).

Hence for plaquette weights invariant under inversion (the Wilson weights), the integral of the
plaquette product over the gauge fields of one lattice is the integral over the other
(`integral_prod_plaquette_comp_plaquetteEquiv`): a partition function does not depend on the
labelling of the sites and the directions.
-/

@[expose] public section

open MeasureTheory

namespace CubicalCochain.LatticeIsometry

open LatticeGauge

variable {X Y ι κ G : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [LinearOrder κ]
  {e : ι → X} {e' : κ → Y} (φ : LatticeIsometry e e')

omit [LinearOrder ι] [LinearOrder κ] in
/-- The links under a lattice isometry: `⟨x, i⟩ ↦ ⟨φ x, σ i⟩`. -/
def linkEquiv : LatticeLink X ι ≃ LatticeLink Y κ :=
  LatticeLink.congr φ.toEquiv φ.dirs

omit [LinearOrder ι] [LinearOrder κ] in
@[simp]
theorem linkEquiv_apply (l : LatticeLink X ι) :
    φ.linkEquiv l = ⟨φ.toEquiv l.site, φ.dirs l.dir⟩ :=
  rfl

/-- The plaquettes under a lattice isometry: the plaquette at `φ x` spanned by `σ i, σ j`. -/
def plaquetteEquiv : LatticePlaquette X ι ≃ LatticePlaquette Y κ where
  toFun p := .ofNe (φ.toEquiv p.site) (φ.dirs.injective.ne p.dir1_lt_dir2.ne)
  invFun q := .ofNe (φ.toEquiv.symm q.site) (φ.dirs.symm.injective.ne q.dir1_lt_dir2.ne)
  left_inv := by
    rintro ⟨x, i, j, hij⟩
    rcases lt_or_gt_of_ne (φ.dirs.injective.ne hij.ne) with h | h
    · simp only [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
      exact LatticePlaquette.ofNe_eq_of_lt _ hij (by simp) (by simp) (by simp)
    · simp only [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]
      exact LatticePlaquette.ofNe_eq_of_gt _ hij (by simp) (by simp) (by simp)
  right_inv := by
    rintro ⟨y, α, β, hαβ⟩
    rcases lt_or_gt_of_ne (φ.dirs.symm.injective.ne hαβ.ne) with h | h
    · simp only [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
      exact LatticePlaquette.ofNe_eq_of_lt _ hαβ (by simp) (by simp) (by simp)
    · simp only [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]
      exact LatticePlaquette.ofNe_eq_of_gt _ hαβ (by simp) (by simp) (by simp)

theorem plaquetteEquiv_apply (p : LatticePlaquette X ι) :
    φ.plaquetteEquiv p = .ofNe (φ.toEquiv p.site) (φ.dirs.injective.ne p.dir1_lt_dir2.ne) :=
  rfl

theorem plaquetteEquiv_symm_apply (q : LatticePlaquette Y κ) :
    φ.plaquetteEquiv.symm q =
      .ofNe (φ.toEquiv.symm q.site) (φ.dirs.symm.injective.ne q.dir1_lt_dir2.ne) :=
  rfl

omit [LinearOrder ι] in
/-- **The translation by `a`**, a lattice isometry of `(X, e)` onto itself with all signs `+1`:
`x ↦ x + a`, every direction fixed. -/
def translate (e : ι → X) (a : X) : LatticeIsometry e e :=
  { Equiv.addRight a with
    dirs := Equiv.refl _
    sign := fun _ ↦ 1
    map_add_step := fun x i ↦ by
      change x + e i + a = x + a + _
      rw [Units.val_one, one_zsmul, Equiv.refl_apply, add_right_comm] }

omit [LinearOrder ι] in
@[simp]
theorem translate_apply (e : ι → X) (a x : X) : (translate e a).toEquiv x = x + a :=
  rfl

omit [LinearOrder ι] in
@[simp]
theorem translate_sign (e : ι → X) (a : X) (i : ι) : (translate e a).sign i = 1 :=
  rfl

variable [Group G]

/-- **The holonomy of the image plaquette** is the holonomy of the plaquette for the transported
field, or its inverse when `σ` reverses the order of the two directions. -/
theorem plaquetteHolonomy_plaquetteEquiv (hs : ∀ i, φ.sign i = 1) (U : LatticeLink X ι → G)
    (p : LatticePlaquette X ι) :
    plaquetteHolonomy e' (U ∘ φ.linkEquiv.symm) (φ.plaquetteEquiv p) =
      if φ.dirs p.dir1 < φ.dirs p.dir2 then plaquetteHolonomy e U p
      else (plaquetteHolonomy e U p)⁻¹ := by
  have hstep : ∀ x i, φ.toEquiv (x + e i) = φ.toEquiv x + e' (φ.dirs i) := fun x i ↦ by
    have := φ.map_add_step x i
    rw [hs i, Units.val_one, one_zsmul] at this
    exact this
  have hU : ∀ x i, (U ∘ φ.linkEquiv.symm) ⟨φ.toEquiv x, φ.dirs i⟩ = U ⟨x, i⟩ := fun x i ↦ by
    simp only [Function.comp_apply]
    congr 1
    rw [Equiv.symm_apply_eq]
    rfl
  have hsq : squareHolonomy e' (U ∘ φ.linkEquiv.symm) (φ.toEquiv p.site) (φ.dirs p.dir1)
      (φ.dirs p.dir2) = plaquetteHolonomy e U p := by
    simp only [squareHolonomy, plaquetteHolonomy, ← hstep, hU]
  rw [plaquetteEquiv_apply]
  split_ifs with h
  · rw [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
    exact hsq
  · have h' : φ.dirs p.dir2 < φ.dirs p.dir1 :=
      lt_of_le_of_ne (not_lt.1 h) (φ.dirs.injective.ne p.dir1_lt_dir2.ne).symm
    rw [LatticePlaquette.ofNe_eq_of_gt _ h' rfl rfl rfl]
    change squareHolonomy e' _ _ _ _ = _
    rw [squareHolonomy_swap, hsq]

/-- **A partition function does not depend on the labelling**: for plaquette weights `f` of the
second lattice invariant under inversion, the integral over the gauge fields of the first lattice
of `∏ₚ f (φ p) (U_p)` is the integral over the second lattice of `∏_q f q (V_q)`. -/
theorem integral_prod_plaquette_comp_plaquetteEquiv [Fintype X] [Fintype Y] [Fintype ι]
    [Fintype κ] [MeasurableSpace G] (hs : ∀ i, φ.sign i = 1) (ν : Measure G) [SigmaFinite ν]
    {f : LatticePlaquette Y κ → G → ℂ} (hinv : ∀ q g, f q g⁻¹ = f q g) :
    ∫ U, ∏ p, f (φ.plaquetteEquiv p) (plaquetteHolonomy e U p) ∂(Measure.pi fun _ ↦ ν) =
      ∫ V, ∏ q, f q (plaquetteHolonomy e' V q) ∂(Measure.pi fun _ ↦ ν) := by
  have hmp := measurePreserving_piCongrLeft (α := fun _ : LatticeLink Y κ ↦ G) (fun _ ↦ ν)
    φ.linkEquiv
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  have hU : (MeasurableEquiv.piCongrLeft (fun _ : LatticeLink Y κ ↦ G) φ.linkEquiv U) =
      U ∘ φ.linkEquiv.symm := by
    funext l
    obtain ⟨l, rfl⟩ := φ.linkEquiv.surjective l
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Function.comp_apply,
      Equiv.symm_apply_apply]
  simp only
  rw [hU, ← Fintype.prod_equiv φ.plaquetteEquiv
    (fun p ↦ f (φ.plaquetteEquiv p) (plaquetteHolonomy e' (U ∘ φ.linkEquiv.symm)
      (φ.plaquetteEquiv p))) _ fun _ ↦ rfl]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy_plaquetteEquiv φ hs U p]
  split_ifs
  · rfl
  · exact (hinv _ _).symm

end CubicalCochain.LatticeIsometry
