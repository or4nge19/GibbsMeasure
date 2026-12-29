/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisLinkHolder
public import GibbsMeasure.Model.AbelianGauge.DiagonalQuarterTurn
public import GibbsMeasure.Model.AbelianGauge.ChamberLawIsometry
public import GibbsMeasure.Model.AbelianGauge.DualChainHolder
public import GibbsMeasure.Model.AbelianGauge.AxisSlabInsertion

/-!
# The fold of a photon insertion along `x₃` on `D(a, b, c)` at any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`,
`eq:sides-slab-norm` (L4275–4277, proof L4297–4308) along the coordinate family `ℓ³ = x₃` of the
cross-section `Ξ₃ = ⟨a e₋, b e₊⟩` (both characters `-1`): on the replacement torus
`𝕋(Ξ₃; 2k t) = D(a, b, 2k t)`, for a bounded scalar function `G` of the curvatures of one slab
between the link planes `x₃ = c₃` and `x₃ = c₃ + t` (`c₃ ∈ ℤ + 1/2`, L4423–4424) and its fold
(L4271–4273),

  `Z_{D}[fold G] = Tr (𝔖[G]⋆ 𝔖[G])^k = ‖𝔖[G]‖_{2k}^{2k} ≥ 0`,

for all sides `a`, `b` and every slab height `t ≥ 2`, odd included. These are the replacement tori
of the third fold `D(m/2, m, n) → D_m` of `prop:fold-any-side` (L4517–4523): `D_m = D(m/2, m, m)`
(`t = h`, `k = k₃ = m/2h`) and `𝕋₃^exc = D(m/2, m, 2k₃(h + s))` (`t = h + s`, odd when `n` is).

The fold along `x₃` is the fold along `x₁` of the link planes (`integral_photonFermionWeight_
axisLinkFold_eq`, AxisLinkFold) read through a coordinate rotation:

* **The rotated torus** (`diagTorusRot`, `diagTorusRotIsometry`): `D(a, b, c)` in the coordinates
  `y = (x₃, x₁, x₂)`, the lattice isometry `y ↦ (y₂, y₃, y₁)` of the quotients
  (`CubicalCochain.LatticeIsometry.quotientSignedPerm`); its pulled-back background is
  `τ_S · σ₁` (`pullbackLinkField_diagTorusRotIsometry_diagTorusBackground`), `σ₁` the seam of
  `y₁ mod c` and `τ_S = φ* τ` the pulled-back diagonal seams (`diagTorusRotSeam`), a TRANSVERSE
  background: it depends on `y₂, y₃` only and is trivial on the links along `e₁`
  (`diagTorusRotSeam_transverse`, `diagTorusRotSeam_linkEquiv_zero`).
* **Transverse backgrounds are backgrounds of the link fold** (`readLinkField_cellTranslate_
  axisStep_of_transverse`, `reflectLinkField_planeRefl_axisNormal_of_transverse`,
  `readLinkField_eq_one_of_mem_cutCells_one`: the hypotheses `hτt`, `hτθ`, `hτc` of the link fold).
* **The transport** (`integral_photonFermionWeight_mul_comp_pullback`, any lattice isometry): for a
  measurable observable `G`, `Z_Y[G ∘ φ*] = Z_X[G]` in the pulled-back background
  (`photonFermionWeight_pullbackConfig`, `measurePreserving_pullbackConfig`).
* **The fold** (`integral_photonFermionWeight_diagTorusRot_fold_eq_tsum_inner`, `…_eq_schattenNorm`
  on the rotated torus; `integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm` on
  `D(a, b, c)` itself, for the observable `G ∘ φ*`, `G` measurable).
* **The witness** (`exists_integral_photonFermionWeight_diagTorus_axisThree_fold_nonneg`, a
  non-constant insertion `sin F(σ₀)`) and its instances on the two replacement tori of the third
  fold at the printed scale `h = 18`, `m = 72` and the odd cubic side `n = 73`: `D(36, 72, 72)` and
  `D(36, 72, 76)` (slab height `19`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §3.1 (lattice isometry covariance), §10 `prop:unequal-slabs`,
  `prop:fold-any-side`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### Transverse backgrounds of the cylinder along `e₁` -/

section Transverse

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  {u : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle}

/-- **A link field of the torus read on the cylinder from `0`**, on the link `y → y + e_ν`. -/
theorem readLinkField_planeProj_zero_linkEquiv_mk (y : Fin 3 → ℤ) (ν : Fin 3) :
    readLinkField (planeProj hSΓ) 0 u (linkEquiv ((y : PlaneCylinder S), ν)) =
      u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ Γ), ν)) := by
  change u (linkEquiv (((y + 0 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ), ν)) = _
  rw [add_zero]

/-- **A link field trivial on the links along `e₁` reads `1` on them on the cylinder.** -/
theorem readLinkField_eq_one_of_mem_dirs (hu0 : ∀ x, u (linkEquiv (x, 0)) = 1)
    {b : CubicalCell (PlaneCylinder S) (Fin 3) 1} (hb : (0 : Fin 3) ∈ (b.dirs : Finset (Fin 3))) :
    readLinkField (planeProj hSΓ) 0 u b = 1 := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  have hν : ν = 0 := by
    by_contra h
    exact (by simp [Ne.symm h] :
      (0 : Fin 3) ∉ ((linkEquiv (x, ν)).dirs : Finset (Fin 3))) hb
  subst hν
  change u (linkEquiv (planeProj hSΓ (x + 0), 0)) = 1
  exact hu0 _

/-- The same at a cell given by its site and its direction. -/
theorem readLinkField_mk_eq_one_of_mem (hu0 : ∀ x, u (linkEquiv (x, 0)) = 1)
    {d : Set.powersetCard (Fin 3) 1} (hd : (0 : Fin 3) ∈ (d : Finset (Fin 3)))
    (x : PlaneCylinder S) : readLinkField (planeProj hSΓ) 0 u ⟨x, d⟩ = 1 :=
  readLinkField_eq_one_of_mem_dirs hSΓ hu0 (b := ⟨x, d⟩) hd

/-- **A transverse link field read on the cylinder is invariant under the translations along
`e₁`** (the hypothesis `hτt` of `integral_photonFermionWeight_axisLinkFold_eq`): `u` on the link
`y → y + e_ν` depends on `y₂, y₃` only. -/
theorem readLinkField_cellTranslate_axisStep_of_transverse
    (hu : ∀ (y y' : Fin 3 → ℤ) (ν : Fin 3), y 1 = y' 1 → y 2 = y' 2 →
      u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ Γ), ν)) = u (linkEquiv ((y' : (Fin 3 → ℤ) ⧸ Γ), ν)))
    (n : ℤ) (b : CubicalCell (PlaneCylinder S) (Fin 3) 1) :
    readLinkField (planeProj hSΓ) 0 u (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΓ) 0 u b := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change readLinkField (planeProj hSΓ) 0 u
    (linkEquiv (((y + n • Pi.single 0 1 : Fin 3 → ℤ) : PlaneCylinder S), ν)) = _
  rw [readLinkField_planeProj_zero_linkEquiv_mk, readLinkField_planeProj_zero_linkEquiv_mk]
  exact hu _ _ ν (by simp) (by simp)

/-- **A transverse link field read on the cylinder is invariant under `x₁ ↦ -x₁`** (the hypothesis
`hτθ` of `integral_photonFermionWeight_axisLinkFold_eq`): `u` depends on `y₂, y₃` only and is
trivial on the links along `e₁`. -/
theorem reflectLinkField_planeRefl_axisNormal_of_transverse
    (hu : ∀ (y y' : Fin 3 → ℤ) (ν : Fin 3), y 1 = y' 1 → y 2 = y' 2 →
      u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ Γ), ν)) = u (linkEquiv ((y' : (Fin 3 → ℤ) ⧸ Γ), ν)))
    (hu0 : ∀ x, u (linkEquiv (x, 0)) = 1) :
    reflectLinkField (planeRefl axisNormal_dvd_two hS) (readLinkField (planeProj hSΓ) 0 u) =
      readLinkField (planeProj hSΓ) 0 u := by
  have hS0 := apply_zero_eq_zero_of_axisNormal hS
  rw [planeRefl_axisNormal_eq_axisSite hS (map_axisNeg_zero_eq hS0)]
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [reflectLinkField]
  have hcm := LatticeReflection.axisSite_cellMap (Γ := S) (μ := 0) (map_axisNeg_zero_eq hS0)
    (linkEquiv ((y : PlaneCylinder S), ν))
  have ho := LatticeReflection.axisSite_orientation (Γ := S) (μ := 0) (map_axisNeg_zero_eq hS0)
    ((linkEquiv ((y : PlaneCylinder S), ν)).dirs : Finset (Fin 3))
  change readLinkField (planeProj hSΓ) 0 u
      ((LatticeReflection.axisSite (Γ := S) 0 (map_axisNeg_zero_eq hS0)).cellMap
        (linkEquiv ((y : PlaneCylinder S), ν))) ^
      orientation (R := ℤ) (LatticeReflection.axisSite (Γ := S) 0 (map_axisNeg_zero_eq hS0)).dirs
        (LatticeReflection.axisSite (Γ := S) 0 (map_axisNeg_zero_eq hS0)).sign
        ((linkEquiv ((y : PlaneCylinder S), ν)).dirs : Finset (Fin 3)) = _
  rw [hcm, ho]
  by_cases hν : ν = 0
  · subst hν
    have h0 : (0 : Fin 3) ∈ ((linkEquiv ((y : PlaneCylinder S), (0 : Fin 3))).dirs :
        Finset (Fin 3)) := by simp
    rw [readLinkField_eq_one_of_mem_dirs hSΓ hu0 h0]
    simp only [readLinkField_mk_eq_one_of_mem hSΓ hu0 h0, _root_.one_zpow]
  · have h0 : (0 : Fin 3) ∉ ((linkEquiv ((y : PlaneCylinder S), ν)).dirs : Finset (Fin 3)) := by
      simp [Ne.symm hν]
    simp only [h0, ↓reduceIte, zpow_one]
    change readLinkField (planeProj hSΓ) 0 u
      (linkEquiv (((axisNeg 0 y : Fin 3 → ℤ) : PlaneCylinder S), ν)) = _
    rw [readLinkField_planeProj_zero_linkEquiv_mk, readLinkField_planeProj_zero_linkEquiv_mk]
    exact hu _ _ ν (by simp [axisNeg_apply]) (by simp [axisNeg_apply])

include hS in
/-- **A link field trivial on the links along `e₁` reads `1` on the links cut by the link level
`1`** (the hypothesis `hτc` of `integral_photonFermionWeight_axisLinkFold_eq`). -/
theorem readLinkField_eq_one_of_mem_cutCells_one (hu0 : ∀ x, u (linkEquiv (x, 0)) = 1)
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1) :
    readLinkField (planeProj hSΓ) 0 u b = 1 :=
  readLinkField_eq_one_of_mem_dirs hSΓ hu0 (site_of_mem_cutCells_one hS hb).2

end Transverse

/-! ### The transport of an observable along a lattice isometry -/

section Transport

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] {p : (Fin 3 → ℤ) →+ X} {p' : (Fin 3 → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1))) {r : ℝ}

/-- **Lattice isometry covariance of the photon partition functions** ([LP1] §3.1, the law
covariance `map_pullbackConfig_chamberLaw` at a measurable observable): for a lattice isometry
`φ : X ≃ Y` and a measurable observable `G` of the plaquette fields of `X`,
`Z_Y[G ∘ φ*] = Z_X[G]` in the pulled-back background `φ* τ`
(`photonFermionWeight_pullbackConfig`, `fieldStrength_pullbackConfig`,
`measurePreserving_pullbackConfig`). -/
theorem integral_photonFermionWeight_mul_comp_pullback (hr : 0 < r) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell Y (Fin 3) 1 → Circle) {G : (CubicalCell X (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hG : Measurable G) :
    ∫ ω : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1, photonFermionWeight p' pauli w ρ M τ ω *
        G (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) (1 + 1)
          (fieldStrength _ r 1 ω)) =
      ∫ ω : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        photonFermionWeight p pauli w ρ M (pullbackLinkField φ τ) ω *
          G (fieldStrength _ r 1 ω) := by
  have hf := measurePreserving_pullbackConfig φ (k := 1) hr (r := r)
  have hg : Measurable fun ω : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      photonFermionWeight p pauli w ρ M (pullbackLinkField φ τ) ω * G (fieldStrength _ r 1 ω) :=
    (measurable_photonFermionWeight p pauli w ρ M _).mul (hG.comp measurable_fieldStrength)
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [photonFermionWeight_pullbackConfig φ isHermitian_pauli pauli_mul_add_pauli_mul,
    fieldStrength_pullbackConfig]

end Transport

/-! ### `D(a, b, c)` in the coordinates `(x₃, x₁, x₂)` -/

section Rot

variable (a b c : ℕ)

/-- **`D(a, b, c)` in the coordinates `y = (x₃, x₁, x₂)`**: the preimage of `D(a, b, c)` under the
signed permutation `y ↦ (y₂, y₃, y₁)` of `ℤ³` (`e₁ ↦ e₃`, `e₂ ↦ e₁`, `e₃ ↦ e₂`). Its periods are
`c e₁`, `a (e₂ - e₃)`, `b (e₂ + e₃)`, and the mirror family `x₃` of `D(a, b, c)` is the
coordinate family `y₁` (`mem_diagTorusRot`). -/
def diagTorusRot : AddSubgroup (Fin 3 → ℤ) :=
  (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)).comap
    (CubicalCochain.signedPerm (finRotate 3).symm 1).toAddMonoidHom

/-- The signed permutation of the rotation: `y ↦ (y₂, y₃, y₁)`. -/
theorem signedPerm_finRotate_symm_one (y : Fin 3 → ℤ) :
    CubicalCochain.signedPerm (finRotate 3).symm 1 y = ![y 1, y 2, y 0] := by
  funext i
  fin_cases i <;>
    simp only [CubicalCochain.signedPerm_apply, Pi.one_apply, Units.val_one, one_mul] <;> rfl

theorem mem_diagTorusRot {y : Fin 3 → ℤ} :
    y ∈ diagTorusRot a b c ↔ ![y 1, y 2, y 0] ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) := by
  rw [diagTorusRot, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
    signedPerm_finRotate_symm_one]

theorem map_diagTorusRot :
    (diagTorusRot a b c).map (CubicalCochain.signedPerm (finRotate 3).symm 1).toAddMonoidHom =
      diagTorus (a : ℤ) (b : ℤ) (c : ℤ) :=
  AddSubgroup.map_comap_eq_self_of_surjective (CubicalCochain.signedPerm _ _).surjective _

/-- **The coordinate rotation** `ℤ³ ⧸ diagTorusRot a b c → D(a, b, c)`, `[y] ↦ [(y₂, y₃, y₁)]`:
the lattice isometry of the quotients with the directions `e₁ ↦ e₃`, `e₂ ↦ e₁`, `e₃ ↦ e₂` and the
signs `+1` (`CubicalCochain.LatticeIsometry.quotientSignedPerm`). -/
noncomputable def diagTorusRotIsometry :
    LatticeIsometry (fun i ↦ QuotientAddGroup.mk' (diagTorusRot a b c) (Pi.single i 1))
      (fun i ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Pi.single i 1)) :=
  LatticeIsometry.quotientSignedPerm (finRotate 3).symm 1 (map_diagTorusRot a b c)

/-- **The periods of the rotated torus along `y₁` are multiples of `c`.** -/
theorem dvd_zero_of_mem_diagTorusRot : ∀ γ ∈ diagTorusRot a b c, (c : ℤ) ∣ γ 0 := fun γ hγ ↦ by
  have h := dvd_two_of_mem_diagTorus a b c _ ((mem_diagTorusRot a b c).1 hγ)
  simpa using h

/-- **The pullback of a link field of `D(a, b, c)` along the rotation**, on the link
`y → y + e_ν`: the value on the link `(y₂, y₃, y₁) → (y₂, y₃, y₁) + e_{σ ν}`, `σ` the rotation
`e₁ ↦ e₃`, `e₂ ↦ e₁`, `e₃ ↦ e₂` (`pullbackLinkField_linkEquiv`, all signs `+1`). -/
theorem pullbackLinkField_diagTorusRotIsometry_linkEquiv_mk
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → Circle)
    (y : Fin 3 → ℤ) (ν : Fin 3) :
    pullbackLinkField (diagTorusRotIsometry a b c) u
        (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorusRot a b c), ν)) =
      u (linkEquiv (((![y 1, y 2, y 0] : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ)), (finRotate 3).symm ν)) := by
  have hs : ¬((diagTorusRotIsometry a b c).sign ν = -1) := by
    change ¬((1 : ℤˣ) = -1)
    decide
  rw [pullbackLinkField_linkEquiv, ite_eq_right hs, sub_zero]
  change u (linkEquiv (((CubicalCochain.signedPerm (finRotate 3).symm 1 y : Fin 3 → ℤ) :
    (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)), (finRotate 3).symm ν)) ^
      ((1 : ℤˣ) : ℤ) = _
  rw [signedPerm_finRotate_symm_one, Units.val_one, zpow_one]

/-- **The pulled-back seam of `x₃ mod c` is the seam of `y₁ mod c`.** -/
theorem pullbackLinkField_diagTorusRotIsometry_axisCoordSeam :
    pullbackLinkField (diagTorusRotIsometry a b c)
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c)) =
      axisCoordSeam 0 (dvd_zero_of_mem_diagTorusRot a b c) := by
  have h2 : finRotate 3 2 = 0 := by decide
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [pullbackLinkField_diagTorusRotIsometry_linkEquiv_mk, axisCoordSeam_linkEquiv,
    axisCoordSeam_linkEquiv, axisCoord_mk, axisCoord_mk]
  simp only [Equiv.symm_apply_eq, h2]
  exact if_congr Iff.rfl rfl rfl

/-- **The transverse seams of the rotated torus**: the pullback along the rotation of the diagonal
seams of `D(a, b, c)` (`x₁ - x₂ mod 2a` to the power `ea`, `x₁ + x₂ mod 2b` to the power `eb`:
the background with the characters `(-1)^{ea}`, `(-1)^{eb}`, `+1` on `a e₋`, `b e₊`, `c e₃`), a
link field of `ℤ³ ⧸ diagTorusRot a b c`, typed on the directions `Fin 3` of the rotated torus
(`pullbackLinkField_diagTorusRotIsometry_diagTorusBackground`). -/
noncomputable def diagTorusRotSeam (ea eb : ℤ) :
    CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) 1 → Circle :=
  pullbackLinkField (diagTorusRotIsometry a b c) (diagTorusBackground a b c ea eb 0)

/-- **The transverse seams of the rotated torus are transverse**: on the link `y → y + e_ν` they
depend on `y₂, y₃` only. -/
theorem diagTorusRotSeam_transverse (ea eb : ℤ) (y y' : Fin 3 → ℤ)
    (ν : Fin 3) (h1 : y 1 = y' 1) (h2 : y 2 = y' 2) :
    diagTorusRotSeam a b c ea eb (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorusRot a b c), ν)) =
      diagTorusRotSeam a b c ea eb (linkEquiv ((y' : (Fin 3 → ℤ) ⧸ diagTorusRot a b c), ν)) := by
  rw [diagTorusRotSeam, pullbackLinkField_diagTorusRotIsometry_linkEquiv_mk,
    pullbackLinkField_diagTorusRotIsometry_linkEquiv_mk]
  simp only [diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, Pi.one_apply, mul_one,
    diagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv, diagCoord_mk, antidiagCoord_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]

/-- **The transverse seams of the rotated torus are trivial on the links along `e₁`** (the links
along `e₃` of `D(a, b, c)`, which no diagonal seam crosses). -/
theorem diagTorusRotSeam_linkEquiv_zero (ea eb : ℤ) (x : (Fin 3 → ℤ) ⧸ diagTorusRot a b c) :
    diagTorusRotSeam a b c ea eb (linkEquiv (x, 0)) = 1 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h0 : (finRotate 3).symm 0 = 2 := by decide
  rw [diagTorusRotSeam, pullbackLinkField_diagTorusRotIsometry_linkEquiv_mk, h0]
  simp only [diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, Pi.one_apply, mul_one,
    diagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv]
  simp

/-- **The pulled-back background of `D(a, b, c)` with the character `-1` on `c e₃`** is the
transverse background times the seam of `y₁ mod c`, the background of the link fold along `y₁`
(`integral_photonFermionWeight_axisLinkFold_eq`). -/
theorem pullbackLinkField_diagTorusRotIsometry_diagTorusBackground (ea eb : ℤ) :
    pullbackLinkField (diagTorusRotIsometry a b c) (diagTorusBackground a b c ea eb 1) =
      diagTorusRotSeam a b c ea eb * axisCoordSeam 0 (dvd_zero_of_mem_diagTorusRot a b c) := by
  have h : diagTorusBackground a b c ea eb 1 =
      diagTorusBackground a b c ea eb 0 * axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c) := by
    simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  rw [h, pullbackLinkField_mul, pullbackLinkField_diagTorusRotIsometry_axisCoordSeam]
  rfl

end Rot

/-! ### The fold along `x₃` on the rotated torus -/

section RotFold

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b c ∧ axisNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorusRot a b c)] [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorusRot a b c)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
  {t : ℤ} (ht1 : 1 < t) {k : ℕ} (hc : (c : ℤ) = (2 * k + 2) * t) (ea eb : ℤ)

include hSec ht1 hc in
/-- **The link fold along `y₁` on the rotated torus, for every transverse background** (the
case of `integral_photonFermionWeight_axisLinkFold_eq` at `diagTorusRot a b c`,
`c = (2k + 2) t`, `t > 1`): for a background `τS` of the rotated torus whose value on the link
`y → y + e_ν` depends on `y₂, y₃` only and which is trivial on the links along `e₁` (`hu`, `hu0`;
these give the hypotheses `hτt`, `hτθ`, `hτc` of the link fold), with the seam of `y₁ mod c`,
`Z[G] = Tr ((𝔖[Y]⋆ 𝔖[Y])^{k+1})` for the fold observable `G` of `Y`. -/
theorem integral_photonFermionWeight_diagTorusRot_fold_eq_tsum_inner_of_transverse (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {τS : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) 1 → Circle}
    (hu : ∀ (y y' : Fin 3 → ℤ) (ν : Fin 3), y 1 = y' 1 → y 2 = y' 2 →
      τS (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorusRot a b c), ν)) =
        τS (linkEquiv ((y' : (Fin 3 → ℤ) ⧸ diagTorusRot a b c), ν)))
    (hu0 : ∀ x, τS (linkEquiv (x, 0)) = 1)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ D, |Y D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' (diagTorusRot a b c))
      (Pi.single i 1)) x) =
        ∏ l : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id Y l
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    ((∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorusRot a b c)) (Pi.single μ 1)) r
        1, photonFermionWeight (QuotientAddGroup.mk' (diagTorusRot a b c)) pauli w ρ M
          (τS * axisCoordSeam 0 (dvd_zero_of_mem_diagTorusRot a b c)) ω *
            G (fieldStrength _ r 1 ω) : ℝ) : ℂ) =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1)
          w ρ M (readLinkField (planeProj (le_of_isSection hSec)) 0 τS)
          1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) *
        axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M
          (readLinkField (planeProj (le_of_isSection hSec)) 0 τS)
          1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) ^ (k + 1)) (B i)⟫_ℂ := by
  have hSΓ := le_of_isSection hSec
  have hΓS : ∀ v ∈ diagTorusRot a b c, v 0 = 0 → v ∈ S := fun v hv h0 ↦
    (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩
  have hg : ![(c : ℤ), 0, 0] ∈ diagTorusRot a b c := by
    rw [mem_diagTorusRot, mem_diagTorus]
    simp
  have hdom : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4) (axisStep t) 1
          D := fun D ↦
    (mul_le_mul_of_nonneg_right (hYb D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
        hC)
  exact integral_photonFermionWeight_axisLinkFold_eq hS hSΓ hfin r w ρ M ht1 k hc
    (dvd_zero_of_mem_diagTorusRot a b c) τS
    (readLinkField_cellTranslate_axisStep_of_transverse hSΓ hu) hΓS hr hw hρ hg
    (reflectLinkField_planeRefl_axisNormal_of_transverse hS hSΓ hu hu0)
    (fun _ hb ↦ readLinkField_eq_one_of_mem_cutCells_one hS hSΓ hu0 hb) hYm
    (by norm_num : (0 : ℝ) < 1 / 4) hC hdom hYG B

include hSec ht1 hc in
/-- **FOLD-TRACE along `x₃` for a photon insertion, on the rotated torus** ([LP1]
`prop:unequal-slabs`, `eq:sides-slab-norm` L4275–4277 in its trace form, along the coordinate
family `x₃` of the cross-section `⟨a e₋, b e₊⟩`, between the link planes of the half-integer offset
`c₃` of L4423–4424): `D(a, b, c)`, `c = (2k + 2) t`, `t > 1`, read in the coordinates
`y = (x₃, x₁, x₂)` (`diagTorusRot`, the pulled-back background with the characters `(-1)^{ea}`,
`(-1)^{eb}`, `-1` on `a e₋`, `b e₊`, `c e₃`). For `w ≥ 0`, `|ρ| ≤ 1`, a measurable insertion `Y`
of the standard link slab `[1, 2t + 1]` along `y₁` with `|Y| ≤ C` and an observable `G` reading the
fold of `Y` on the chain `l t e₁` (`axisLinkFoldIns`), `Z[G] = Tr ((𝔖[Y]⋆ 𝔖[Y])^{k+1})` in every
countable Hilbert basis of the dual mirror space, `𝔖[Y]` the standard link slab operator in the
read `τ'` of the pulled-back diagonal seams (`integral_photonFermionWeight_axisLinkFold_eq` with
the transverse seams `diagTorusRotSeam`, `diagTorusRotSeam_transverse`,
`diagTorusRotSeam_linkEquiv_zero`; `integral_photonFermionWeight_diagTorusRot_fold_eq_tsum_inner_
of_transverse`). The background is the pulled-back background of `D(a, b, c)`
(`pullbackLinkField_diagTorusRotIsometry_diagTorusBackground`). -/
theorem integral_photonFermionWeight_diagTorusRot_fold_eq_tsum_inner (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ D, |Y D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' (diagTorusRot a b c))
      (Pi.single i 1)) x) =
        ∏ l : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id Y l
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    ((∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorusRot a b c)) (Pi.single μ 1)) r
        1, photonFermionWeight (QuotientAddGroup.mk' (diagTorusRot a b c)) pauli w ρ M
          (diagTorusRotSeam a b c ea eb * axisCoordSeam 0 (dvd_zero_of_mem_diagTorusRot a b c)) ω *
            G (fieldStrength _ r 1 ω) : ℝ) : ℂ) =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1)
          w ρ M (readLinkField (planeProj (le_of_isSection hSec)) 0 (diagTorusRotSeam a b c ea eb))
          1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) *
        axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M
          (readLinkField (planeProj (le_of_isSection hSec)) 0 (diagTorusRotSeam a b c ea eb))
          1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) ^ (k + 1)) (B i)⟫_ℂ :=
  integral_photonFermionWeight_diagTorusRot_fold_eq_tsum_inner_of_transverse hSec hS hfin r w ρ M
    ht1 hc hr hw hρ (diagTorusRotSeam_transverse a b c ea eb)
    (diagTorusRotSeam_linkEquiv_zero a b c ea eb) hYm hC hYb hYG B

include hSec ht1 hc in
/-- **eq:sides-slab-norm along `x₃` for a photon insertion, on the rotated torus** ([LP1]
`eq:sides-slab-norm` L4275–4277, `Z_{𝕋ⱼ}[fold_ℓ Gⱼ] = ‖𝔖[Gⱼ]‖_{2k}^{2k} ≥ 0`, `2k = 2(k + 1)`):
under the hypotheses of `integral_photonFermionWeight_diagTorusRot_fold_eq_tsum_inner`,
`Z[G] = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}` (`tsum_enorm_axisLinkSlabOp_apply_sq_ne_top`,
`ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner`). -/
theorem integral_photonFermionWeight_diagTorusRot_fold_eq_schattenNorm (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ D, |Y D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' (diagTorusRot a b c))
      (Pi.single i 1)) x) =
        ∏ l : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id Y l
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x)) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorusRot a b c)) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorusRot a b c)) pauli w ρ M
          (diagTorusRotSeam a b c ea eb * axisCoordSeam 0 (dvd_zero_of_mem_diagTorusRot a b c)) ω *
            G (fieldStrength _ r 1 ω) =
      (axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M
          (readLinkField (planeProj (le_of_isSection hSec)) 0 (diagTorusRotSeam a b c ea eb))
          1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm
            (2 * ((k + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (unitOfs 1) (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (unitOfs 1 ()) ×ₗ Fin 2))
  have hdom : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4) (axisStep t) 1
          D := fun D ↦
    (mul_le_mul_of_nonneg_right (hYb D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
        hC)
  have hHS := tsum_enorm_axisLinkSlabOp_apply_sq_ne_top hS hfin r (zero_lt_one.trans ht1) w ρ M
    hr ht1 (readLinkField (planeProj (le_of_isSection hSec)) 0 (diagTorusRotSeam a b c ea eb))
    (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
    (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap (Complex.measurable_ofReal.comp hYm) K)
    (by norm_num : (0 : ℝ) < 1 / 4) hC (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hdom D) K) B
  exact ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner B hHS (Nat.succ_ne_zero k)
    (integral_photonFermionWeight_diagTorusRot_fold_eq_tsum_inner hSec hS hfin r w ρ M ht1 hc ea eb
      hr hw hρ hYm hC hYb hYG B)

end RotFold

/-! ### The fold along `x₃` on `D(a, b, c)` -/

section AxisThree

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b c ∧ axisNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
  {t : ℤ} (ht1 : 1 < t) {k : ℕ} (hc : (c : ℤ) = (2 * k + 2) * t) (ea eb : ℤ)

include hSec ht1 hc in
/-- **eq:sides-slab-norm along `x₃` for a photon insertion, as printed, on `D(a, b, c)` at every
side** ([LP1] `prop:unequal-slabs`, `eq:sides-slab-norm` L4275–4277,
`Z_{𝕋ⱼ}[fold_ℓ Gⱼ] = ‖𝔖[Gⱼ]‖_{2k}^{2k} ≥ 0`, on `𝕋ⱼ = 𝕋(Ξ₃; 2(k + 1) t) = D(a, b, (2k + 2) t)`;
the replacement tori `D_m = D(m/2, m, m)` and `D(m/2, m, 2k₃(h + s))` of the third fold of
`prop:fold-any-side`, L4517–4523, are `a = m/2`, `b = m`, `ea = eb = 1`, `t = h`, resp. `h + s`,
`k + 1 = k₃`): for all sides `a`, `b`, `c = (2k + 2) t`, `t > 1` (odd included), the characters
`(-1)^{ea}`, `(-1)^{eb}`, `-1` on `a e₋`, `b e₊`, `c e₃`, `w ≥ 0`, `|ρ| ≤ 1`, a measurable insertion
`Y` (the source's `G_j`) of the standard link slab with `|Y| ≤ C` and a measurable observable `G`
reading its fold on the rotated torus (`hYG`), the fold observable `G ∘ φ*` of `D(a, b, c)`
(`φ = diagTorusRotIsometry`) has `Z_D[G ∘ φ*] = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}`
(`integral_photonFermionWeight_mul_comp_pullback`,
`integral_photonFermionWeight_diagTorusRot_fold_eq_schattenNorm`); in particular `≥ 0`. -/
theorem integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ D, |Y D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hGm : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' (diagTorusRot a b c))
      (Pi.single i 1)) x) =
        ∏ l : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id Y l
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x)) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea eb 1) ω *
            G (pullback (diagTorusRotIsometry a b c).toFun (diagTorusRotIsometry a b c).dirs
              (diagTorusRotIsometry a b c).sign (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
                (b : ℤ) (c : ℤ))) (Pi.single μ 1)) (1 + 1) (fieldStrength _ r 1 ω)) =
      (axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M
          (readLinkField (planeProj (le_of_isSection hSec)) 0 (diagTorusRotSeam a b c ea eb))
          1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm
            (2 * ((k + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) := by
  classical
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) :=
    Finite.of_equiv _ (diagTorusRotIsometry a b c).toEquiv.symm
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) := Fintype.ofFinite _
  rw [integral_photonFermionWeight_mul_comp_pullback (diagTorusRotIsometry a b c) hr w ρ M _ hGm,
    pullbackLinkField_diagTorusRotIsometry_diagTorusBackground]
  exact integral_photonFermionWeight_diagTorusRot_fold_eq_schattenNorm hSec hS hfin r w ρ M ht1 hc
    ea eb hr hw hρ hYm hC hYb hYG

end AxisThree

/-! ### The witness: a non-constant photon insertion at any side -/

section Witness

/-- **The fold along `x₃` of a non-constant photon insertion has a nonnegative partition function
on `D(a, b, c)`, at every side** (the witness of
`integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm`; [LP1]
`eq:sides-slab-norm` L4275–4277, `Z_{𝕋ⱼ}[fold_ℓ Gⱼ] ≥ 0`): for all sides `a`, `b`,
`c = (2k + 2) t`, `t > 1`, the characters `(-1)^{ea}`, `(-1)^{eb}`, `-1`, `r > 0`, `w ≥ 0`,
`|ρ| ≤ 1`, the insertion `Y = sin F(σ₀)` of the curvature of the transverse plaquette
`σ₀ = [e₁; e₂, e₃]` of the standard link slab along `y₁` (the plaquette `[e₃; e₁, e₂]` of
`D(a, b, c)` at the height `1` in `[1/2, t + 1/2]`) and its reflection on the odd slabs give an
observable `G` of `D(a, b, c)`, the fold of `Y`, which is not constant (`G 0 = 0`, `G F ≠ 0` for
some `F`) and has `Z_D[G] ≥ 0`. -/
theorem exists_integral_photonFermionWeight_diagTorus_axisThree_fold_nonneg {a b c : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] (r : ℝ) (w : Fin 4 → ℝ)
    (ρ M : ℝ) (ea eb : ℤ) {t : ℤ} (ht1 : 1 < t) {k : ℕ} (hc : (c : ℤ) = (2 * k + 2) * t)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ (∃ F, G F ≠ 0) ∧
        0 ≤ ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          (c : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea eb 1)
              ω * G (fieldStrength _ r 1 ω) := by
  classical
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) :=
    Finite.of_equiv _ (diagTorusRotIsometry a b c).toEquiv.symm
  have hSec : ∀ v, v ∈ planeSection (diagTorusRot a b c) axisNormal ↔
      v ∈ diagTorusRot a b c ∧ axisNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage axisNormal_dvd_two hSec
  have : Countable (PlaneCylinder (planeSection (diagTorusRot a b c) axisNormal)) :=
    Quotient.countable
  let _ : Encodable ((PlaneCylinder (planeSection (diagTorusRot a b c) axisNormal) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) := Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder (planeSection (diagTorusRot a b c) axisNormal) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin o H
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  -- the transverse plaquette `σ₀ = [e₁; e₂, e₃]` of the standard link slab and its mirror image
  obtain ⟨σ₀, hσ₀def⟩ : ∃ σ₀ : CubicalCell (PlaneCylinder (planeSection (diagTorusRot a b c)
      axisNormal)) (Fin 3) (1 + 1), σ₀ = ⟨planeCylinderHom (planeSection (diagTorusRot a b c)
        axisNormal) (Pi.single 0 1), ⟨{1, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩⟩ :=
    ⟨_, rfl⟩
  have hσ₀ : σ₀ ∈ slabWindowCells (fun i ↦ planeCylinderHom (planeSection (diagTorusRot a b c)
      axisNormal) (Pi.single i 1)) hfin 0 1 (planeHeight hS (axisStep (S := planeSection
        (diagTorusRot a b c) axisNormal) t) + 1) (1 + 1) := by
    rw [slabWindowCells, mem_windowCells]
    have h1 := heightMin_plane_axis hS σ₀
    have h3 := (heightMax_sub_heightMin_le (planeHeight hS) (fun i ↦ planeCylinderHom
      (planeSection (diagTorusRot a b c) axisNormal) (Pi.single i 1)) σ₀).trans
      (sum_abs_planeHeightHom_single_le axisNormal_dvd_two)
    have hsite : planeHeight hS σ₀.site = 2 := by
      rw [hσ₀def]
      exact (planeHeight_single_axis hS 0).trans (ite_eq_left rfl)
    rw [hsite] at h1
    rw [planeHeight_axisStep]
    change 1 - 0 ≤ _ ∧ _ ≤ 2 * t + 1 + 0
    constructor <;> omega
  have hθσ₀ := cellMap_mem_slabWindowCells (axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS)
    (axisLinkHeight_oH hS (t := t)) (axisLinkHeight_Ho hS (t := t)) hσ₀
  -- the fold observable on the rotated torus
  obtain ⟨G, hG⟩ : ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) (1 + 1) → ℝ) →
      ℝ, G = fun F ↦ ∏ l : Fin (2 * k + 2), Real.sin ((if Even (l : ℕ) then 1 else
        (cellSign (axisSlabRefl hS (t + 1)) σ₀ : ℝ)) * F (cellProj (planeProj (le_of_isSection
          hSec)) (cellTranslate ((l : ℕ) • axisStep t) (if Even (l : ℕ) then σ₀ else
            (axisSlabRefl hS (t + 1)).cellMap σ₀)))) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact Finset.measurable_prod _ fun l _ ↦
      Real.measurable_sin.comp ((measurable_pi_apply _).const_mul _)
  have key := integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm hSec hS hfin r
    w ρ M ht1 hc ea eb hr hw hρ
    (Y := fun D ↦ Real.sin (slabField (fun i ↦ planeCylinderHom (planeSection (diagTorusRot a b c)
      axisNormal) (Pi.single i 1)) hfin 0 r D σ₀))
    (Real.continuous_sin.measurable.comp (measurable_slabField_apply _ hfin 0 r σ₀))
    zero_le_one (fun D ↦ Real.abs_sin_le_one _) (G := G) hGm
    (fun x ↦ by
      rw [hG]
      beta_reduce
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      by_cases he : Even (l : ℕ)
      · rw [ite_eq_left he, ite_eq_left he, one_mul, axisLinkFoldIns_of_even hS hfin r _ he,
          slabField_readSlab (fun _ ↦ rfl) _ x hσ₀]
        rfl
      · rw [ite_eq_right he, ite_eq_right he, axisLinkFoldIns_of_not_even hS hfin r _ he]
        beta_reduce
        rw [slabField_slabMirrorVar _ r _ (axisLinkHeight_oH hS (t := t))
          (axisLinkHeight_Ho hS (t := t)) _ hσ₀, slabField_readSlab (fun _ ↦ rfl) _ x hθσ₀]
        rfl)
  have h1 : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi one_pos (lt_of_lt_of_le one_lt_two Real.two_le_pi)).ne'
  have hG0 : G 0 = 0 := by
    rw [hG]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  have hG1 : G 1 ≠ 0 := by
    rw [hG]
    beta_reduce
    refine Finset.prod_ne_zero_iff.2 fun l _ ↦ ?_
    rw [Pi.one_apply, mul_one]
    split_ifs
    · exact h1
    · rcases cellSign_eq_one_or (axisSlabRefl hS (t + 1)) σ₀ with hs | hs
      · simpa only [hs, Int.cast_one] using h1
      · simpa only [hs, Int.cast_neg, Int.cast_one, Real.sin_neg, neg_ne_zero] using h1
  obtain ⟨GD, hGD⟩ : ∃ GD : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3)
      (1 + 1) → ℝ) → ℝ, GD = fun F ↦ G (pullback (diagTorusRotIsometry a b c).toFun
        (diagTorusRotIsometry a b c).dirs (diagTorusRotIsometry a b c).sign
          (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1))
            (1 + 1) F) := ⟨_, rfl⟩
  refine ⟨GD, ?_, ⟨((diagTorusRotIsometry a b c).pullbackEquiv ℝ (1 + 1)).symm 1, ?_⟩, ?_⟩
  · rw [hGD]
    exact (congrArg G (map_zero _)).trans hG0
  · rw [hGD]
    exact fun h ↦ hG1 ((congrArg G (((diagTorusRotIsometry a b c).pullbackEquiv ℝ
      (1 + 1)).apply_symm_apply 1)).symm.trans h)
  · rw [hGD]
    refine le_of_le_of_eq ?_ key.symm
    exact pow_nonneg ENNReal.toReal_nonneg _

/-- **The regular replacement torus of the third fold**: the case `D_m = D(36, 72, 72)` of
`exists_integral_photonFermionWeight_diagTorus_axisThree_fold_nonneg` at the printed scale of
`prop:fold-any-side` ([LP1] L4421–4430: `h = 18`, `m = 4h = 72`; L4517–4523: `k₃ = m/2h = 2`, a
chain of `2k₃ = 4` slabs of height `t = h` between link planes), all characters `-1`. -/
theorem exists_integral_photonFermionWeight_diagTorus_axisThree_regular_fold_nonneg
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))
        (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ (∃ F, G F ≠ 0) ∧
        0 ≤ ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) pauli
              w ρ M (diagTorusBackground 36 72 72 1 1 1) ω * G (fieldStrength _ r 1 ω) :=
  exists_integral_photonFermionWeight_diagTorus_axisThree_fold_nonneg r w ρ M 1 1 (t := 18)
    (by norm_num) (k := 1) (by norm_num) hr hw hρ

/-- **The exceptional replacement torus of the third fold at the odd cubic side `n = 73`**: the
case `D(m/2, m, 2k₃(h + s)) = D(36, 72, 76)` of
`exists_integral_photonFermionWeight_diagTorus_axisThree_fold_nonneg` ([LP1] L4520–4522 at
`h = 18`, `m = 72`, `n = 73`, `s = n - m = 1`, `k₃ = 2`, slab height `t = h + s = 19`, odd), all
characters `-1`. -/
theorem exists_integral_photonFermionWeight_diagTorus_axisThree_exceptional_fold_nonneg
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))
        (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ (∃ F, G F ≠ 0) ∧
        0 ≤ ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))) pauli
              w ρ M (diagTorusBackground 36 72 76 1 1 1) ω * G (fieldStrength _ r 1 ω) :=
  exists_integral_photonFermionWeight_diagTorus_axisThree_fold_nonneg r w ρ M 1 1 (t := 19)
    (by norm_num) (k := 1) (by norm_num) hr hw hρ

end Witness

end AbelianGauge
