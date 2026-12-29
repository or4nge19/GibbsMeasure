/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisLinkSlabInsertion
public import GibbsMeasure.Model.AbelianGauge.CoordinateRectangularSource

/-!
# The folds between link planes of `x₁` read on `C(a, 4a, c)`

The fold Hölder inequality between link planes of `x₁`
(`exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli`) bounds `Z_{D(a, 2a, c)}` by the
partition functions of `C(a, 4a, c)` of the folds `Ψ_l` of the layer insertions `F_l`: `F_l` on the
even link slabs `m`, its reflection `Θ (F_l ∘ μ)` on the odd ones. This file reads those factors on
`C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)` as products of the source's evaluations of
cover observables, the dictionary of [QED3] QED3.tex 31a47c5 L2025–2030 (copies `G^{[κ']}`) and
L2081 (the arrays of the retained layers):

* `map_extendByZero_readSlab_coordTorus_axisLink_translate`: a link layer insertion reading
  `∏_j ι F_j` at the slab `l` reads `∏_j ι (τ_{(m - l) t e₁} F_j)` at the slab `m`
  (`map_extendByZero_readSlab_add_of_eq_prod`);
* `map_extendByZero_slabReflectIns_readSlab_coordTorus_axisLink`: its reflection `Θ (F_l ∘ μ)` at
  the slab `m` reads `∏_j ι (Θ_g F_j)`, `g` the cover reflection in
  `x₁ = (t + 1 + l t + m t)/2` and `J = γ_{e₁}` (`coe_reflectAut_apply_of_readSlab`,
  `coe_reflectAut_eq_quotRead_obsReflect`);
* `map_extendByZero_axisLinkFoldIns_coordTorus`: the factor `m` of the fold `Ψ_l` is the moved
  layer product transformed by the sign of the sites `x₁ ≡ 0` (`gaugeAut`; trivial below the last
  slab, `inv_axisCoordSign_chamberProj_coordTorus_of_lt`; the seam gauge `planeSeamGauge (2t)` on
  the last, `inv_axisCoordSign_chamberProj_last_coordTorus`);
* `exists_axisLinkFold_coordTorus`, `chamberFunctional_axisLinkFold_eq_translate_coordTorus`: the
  fold is an observable of `C(a, 4a, c)` and `Z_{τ_C}[Ψ_l] = Z_{τ_{-e₁}^* τ_C}[∏_m X_m]`, the
  sign moving the seam of `x₁` to the cut links of the link plane `x₁ = ½`
  (`mul_gaugeLinkField_axisCoordSign_eq_pullbackLinkField_coordTorus`).

The identification of the moves `X_m` with the source's moves `coordCellMove γ 0 1 t 0 m` of the
translate `τ_{-l t e₁}` of the layer (`coordCellMove_obsTranslate_of_even`,
`coordCellMove_obsTranslate_of_odd`), the chessboard of `C(a, 4a, c)` of each array and the source
sides are `AxisLinkChessboard`.

These are steps of the proof of [QED3, eq:slab-chessboard-coordinate] at the half-integer offsets
of `x₁` (the source statement there is
`norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_odd`, AxisLinkChessboard).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L2015–2154.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

namespace AbelianGauge

section LinkLayerRead

open AffineSignedPerm LatticeGauge

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
/-- **A link layer insertion read on `C(a, 4a, c)` at a translated slab** (the translation half of
the dictionary of the folds between link planes; the translations of the copies `G^{[κ']}`,
QED3.tex 31a47c5 L2025–2030): if `f`, read at `l t e₁` on `C(a, 4a, c)` and placed there, is
`∏_j ι F_j`, then `f` read at `m t e₁` and placed there is `∏_j ι (τ_{(m - l) t e₁} F_j)`
(`map_extendByZero_readSlab_add_of_eq_prod`, `injective_chamberProj_coordTorus_axisLink`). -/
theorem map_extendByZero_readSlab_coordTorus_axisLink_translate
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {N₀ : ℕ} (ha : (a : ℤ) = (2 * N₀ + 2) * t)
    (l : Fin (2 * N₀ + 2)) (m : ℕ) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (F j)
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod)
    (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Fin 3) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)) :
    ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
      chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec))) (m • axisStep t) y.1.1, y.1.2)))
      (f (readSlab (planeProj (le_of_isSection
        (isSection_coordTorus_of_isSection_diagTorus hSec)))
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (m • axisStep t) 1
        (planeHeight hS (axisStep (S := S) t) + 1)
        (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
          (Fin 3) (1 + 1) → ℤ)))) =
      (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
        (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j))
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod := by
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  have hpos : m • axisStep (S := S) t =
      (l : ℕ) • axisStep t + planeCylinderHom S (Pi.single 0 (((m : ℤ) - l) * t)) := by
    rw [nsmul_axisStep, nsmul_axisStep, axisStep, axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i
    · simp
      ring
    · simp
    · simp
  rw [hpos]
  exact map_extendByZero_readSlab_add_of_eq_prod hr hF (planeProj hSΛ) (planeCylinderHom S)
    (fun x ↦ planeProj_planeCylinderHom hSΛ x) _ _
    (P := fun y ↦ y.1 ∈ stdChamberBlock (planeHeight hS) axisNormal 1
      (planeHeight hS (axisStep (S := S) t) + 1))
    (injective_chamberProj_coordTorus_axisLink hSec hS ht1 ha l) hf A z

/-- **The cover reflection in `x_μ = c₀/2` covers the torus reflection `x_μ ↦ c₀ - x_μ`** of
`ℤⁿ⁺¹ ⧸ Γ` (`LatticeReflection.axisSite` translated by `c₀ e_μ`): the witness of the covering
hypothesis of `coe_reflectAut_eq_quotRead_obsReflect` at the coordinate mirrors. -/
theorem mk'_mirrorReflection_single_smul {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    (μ : Fin (n + 1)) (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (c₀ : ℤ)
    (v : Fin (n + 1) → ℤ) :
    QuotientAddGroup.mk' Γ
        (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c₀ • v) =
      ((LatticeReflection.axisSite μ hneg).translate
        (((c₀ • Pi.single μ 1 : Fin (n + 1) → ℤ)) : (Fin (n + 1) → ℤ) ⧸ Γ)
        fun x ↦ LatticeReflection.axisSite_toFun_add_zsmul_single μ hneg x _).toFun
        (QuotientAddGroup.mk' Γ v) := by
  change _ = axisRefl μ hneg ((v : (Fin (n + 1) → ℤ) ⧸ Γ)) +
    (((c₀ • Pi.single μ 1 : Fin (n + 1) → ℤ)) : (Fin (n + 1) → ℤ) ⧸ Γ)
  rw [QuotientAddGroup.mk'_apply, axisRefl_mk, ← QuotientAddGroup.mk_add]
  congr 1
  funext i
  by_cases hi : i = μ
  · subst hi
    simp [mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, isometry_apply,
      signedPerm_apply, add_comm]
  · simp [mirrorReflection_single_eq_ofIsometry, ofIsometry_smul, isometry_apply,
      signedPerm_apply, hi]

/-- **The reflection of a product of evaluated admissible products is the product of the evaluated
reflected products** (the reflected copies `G^{[κ']}` of QED3.tex 31a47c5 L2025–2030): if the cover
reflection `g` covers `θ` (`p (g • v) = θ (p v)`, linear part `θ.signedPerm`), then
`Θ ∏_j ι F_j = ∏_j ι (Θ_g F_j)`, `J = γ_{m̂}` (`coe_reflectAut_eq_quotRead_obsReflect`). -/
theorem coe_reflectAut_prod_quotRead {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    (p : (Fin (n + 1) → ℤ) →+ X) (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {g : AffineSignedPerm (Fin (n + 1))} (hp : ∀ v, p (g • v) = θ.toFun (p v))
    (hR : g.right = θ.signedPerm) {r : ℝ} (hr : r ≠ 0) {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {k' : ℕ}
    {U : Fin k' → Set (Fin (n + 1) → ℝ)}
    {F : Fin k' → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ j, F j ∈ admissible s r ⊥ (U j))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (θ.reflectAut hm hγ hγγ (∏ j, (fun u ↦ ⟨quotRead p r (F j) u, quotRead_mem_even (hF j) p u⟩ :
        ConfigEven s p r)) c : ExteriorAlgebra ℂ _) =
      (List.ofFn fun j ↦
        quotRead p r (obsReflect g (spinMatrix γ (unitNormal m)) (F j)) c).prod := by
  rw [map_prod, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
  exact congrArg List.prod (List.ofFn_inj.2 (funext fun j ↦
    coe_reflectAut_eq_quotRead_obsReflect p θ hp hR hr (hF j) hm hγ hγγ (fun _ ↦ rfl) c))

include hSec in
/-- **The reflection of a link layer insertion read on `C(a, 4a, c)`** (the reflection half of the
dictionary of the folds between link planes; the reflections `Θ` of the copies `G^{[κ']}`,
QED3.tex 31a47c5 L2025–2030, `eq:reg-grassmann-reflection` L1136–1141): if `f`, read at `l t e₁`
on `C(a, 4a, c)` and placed there, is `∏_j ι F_j`, then the reflected insertion
`Θ_J (f ∘ μ)` (`slabReflectIns` at `J = γ_{e₁}`, `μ = axisLinkMirror`) of the slab at `m t e₁`,
placed there, is `∏_j ι (Θ_g F_j)`, `g` the cover reflection in
`x₁ = (t + 1 + l t + m t)/2` (`mirrorReflection`; `coe_reflectAut_apply_of_readSlab` with the
torus reflection `x₁ ↦ t + 1 + l t + m t - x₁`, `planeProj_axisSlabRefl_add`,
`coe_reflectAut_eq_quotRead_obsReflect`). -/
theorem map_extendByZero_slabReflectIns_readSlab_coordTorus_axisLink
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {N₀ : ℕ} (ha : (a : ℤ) = (2 * N₀ + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (l : Fin (2 * N₀ + 2)) (m : ℕ) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (F j)
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod)
    (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Fin 3) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)) :
    ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
      chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec))) (m • axisStep t) y.1.1, y.1.2)))
      (slabReflectIns axisNormal_dvd_two (signedPerm_axisSlabRefl hS (t + 1))
        (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2) (spinMatrix γ (unitNormal axisNormal))
        (axisLinkHeight_oH hS) (axisLinkHeight_oH hS)
        (f (axisLinkMirror hS hfin r (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (m • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))))) =
      (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
        (obsReflect (mirrorReflection (Pi.single 0 1)
            (dotProduct_single_self_dvd_two 0) (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
          (spinMatrix γ (unitNormal axisNormal)) (F j))
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod := by
  classical
  have hSec' := isSection_coordTorus_of_isSection_diagTorus hSec
  have hSΛ := le_of_isSection hSec'
  have hneg := map_axisNeg_frameLattice_coordFrame (0 : Fin 3) ![(a : ℤ), 4 * a, c]
  -- the placement of the standard link block at `l t e₁` is injective
  have hcl := closing_coordTorus_axis (a : ℤ) (c : ℤ)
  have hq := injOn_chamberProj_axisTwistChain hS hSΛ
    (fun v hv h0 ↦ (hSec' v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩) ht1 N₀ ha
    (d := 0) (map_zero _) (g := ![(a : ℤ), 0, 0]) (by
      rw [add_zero, nsmul_axisStep, axisStep]
      congr 1
      funext i
      fin_cases i <;> simp [ha]) hcl.1 (fun γ hγ ↦ by
      have h := hcl.2 γ hγ
      rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
      simpa using h) 1 l
  rw [nsmul_axisStep] at hq
  -- the layer read on `C(a, 4a, c)` as one even insertion
  let G : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r :=
    ∏ j, fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
      r (F j) u, quotRead_mem_even (hF j) _ u⟩
  have hG : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
      (Fin 3) 1 → ℝ) (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      (G ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1) :
          ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
          chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (chamberProj (planeProj hSΛ) (axisStep ((l : ℕ) * t)) y.1.1, y.1.2)))
          (f (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (axisStep ((l : ℕ) * t)) 1 (planeHeight hS (axisStep (S := S) t) + 1)
            (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
              (Fin 3) (1 + 1) → ℤ)))) := fun A z ↦ by
    rw [← nsmul_axisStep, hf A z]
    simp only [G, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
  -- the torus reflection `x₁ ↦ t + 1 + l t + m t - x₁` and the cover reflection covering it
  let θ' := (LatticeReflection.axisSite 0 hneg).translate
    ((((t + 1 + (l : ℤ) * t + (m : ℤ) * t) • Pi.single 0 1 : Fin 3 → ℤ)) :
      (Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
    fun x ↦ LatticeReflection.axisSite_toFun_add_zsmul_single 0 hneg x _
  have key := coe_reflectAut_apply_of_readSlab (θ := axisSlabRefl hS (t + 1)) (θ' := θ')
    (v := axisStep ((l : ℕ) * t)) (v' := axisStep ((m : ℤ) * t))
    (axisSlabRefl_dirs_eq hS hneg _) (axisSlabRefl_sign_eq hS hneg _)
    (fun x ↦ planeProj_axisSlabRefl_add hS hSΛ hneg ((l : ℕ) * t) ((m : ℤ) * t) x)
    axisNormal_dvd_two (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS)
    (Fin 2 ⊕ Fin 2) r hγ hγγ (fun i ↦ planeProj_planeCylinderHom hSΛ _) (axisLinkHeight_oH hS)
    (axisLinkHeight_Ho hS) (axisLinkHeight_oH hS) (axisLinkHeight_oH hS) hq hG A z
  rw [nsmul_axisStep]
  refine key.symm.trans ?_
  have h2 := coe_reflectAut_prod_quotRead
    (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) θ'
    (mk'_mirrorReflection_single_smul 0 hneg (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
    (by rw [mirrorReflection_single_eq_ofIsometry]; rfl) hr
    axisNormal_dvd_two hγ hγγ hF ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)
  exact h2

include hSec in
/-- **The seam gauge of the last link slab of `C(a, 4a, c)` is the sign of the sites `x₁ ≡ 0`**
(`a = (2k + 2) t`): on the standard link block placed at `(2k + 1) t e₁`, the sign `-1` of the
sites `x₁ ≡ 0 mod a` of `C(a, 4a, c)` (`axisCoord`) is the seam gauge `planeSeamGauge (2t)` of the
cylinder (the sites at the top height `2t` of the block). -/
theorem inv_axisCoordSign_chamberProj_last_coordTorus {t : ℤ} (ht1 : 1 < t) {k : ℕ}
    (ha : (a : ℤ) = (2 * k + 2) * t) (x : PlaneCylinder S × SignedPerm (Fin 3))
    (hx : x ∈ stdChamberBlock (planeHeight hS) axisNormal 1
      (planeHeight hS (axisStep (S := S) t) + 1)) :
    ((fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          ((2 * k + 1 : ℕ) • axisStep (S := S) t) x).1)⁻¹ =
      planeSeamGauge hS (2 * t) x.1 := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective x.1
  have hh : planeHeight hS x.1 = 2 * y 0 := by
    rw [← hy]
    exact planeHeight_axis_mk hS y
  have hk : 2 * 1 < 2 * planeHeight hS x.1 + leadSign (x.2⁻¹ • axisNormal) ∧
      2 * planeHeight hS x.1 + leadSign (x.2⁻¹ • axisNormal) <
        2 * (planeHeight hS (axisStep (S := S) t) + 1) := hx
  rw [planeHeight_axisStep] at hk
  have hy0 : 1 ≤ y 0 ∧ y 0 ≤ t := by
    rcases leadSign_inv_smul_eq_one_or axisNormal_dvd_two x.2 with h | h <;> rw [h] at hk <;>
      omega
  have hc : (chamberProj (planeProj (le_of_isSection
      (isSection_coordTorus_of_isSection_diagTorus hSec)))
      ((2 * k + 1 : ℕ) • axisStep (S := S) t) x).1 =
        QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])
          (y + (((2 * k + 1 : ℕ) : ℤ) * t) • Pi.single 0 1) := by
    change planeProj _ (x.1 + _) = _
    have e : (y : PlaneCylinder S) = planeCylinderHom S y := rfl
    rw [← hy, nsmul_axisStep, axisStep, e, ← map_add, planeProj_planeCylinderHom]
    rfl
  have ht0 : 0 < t := by omega
  rw [hc]
  dsimp only
  rw [QuotientAddGroup.mk'_apply, axisCoord_mk]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  unfold planeSeamGauge
  by_cases h : y 0 = t
  · have hz : (((y 0 + ((2 * k + 1 : ℕ) : ℤ) * t : ℤ)) : ZMod a) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h, ha]
      exact ⟨1, by push_cast; ring⟩
    rw [hz, ite_eq_left rfl, ite_eq_left (by omega), inv_neg, inv_one]
  · have hz : (((y 0 + ((2 * k + 1 : ℕ) : ℤ) * t : ℤ)) : ZMod a) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ha]
      rintro ⟨q, hq⟩
      have hlt : y 0 + ((2 * k + 1 : ℕ) : ℤ) * t < (2 * k + 2) * t := by
        have := lt_of_le_of_ne hy0.2 h
        push_cast
        nlinarith
      have hpos : 0 < y 0 + ((2 * k + 1 : ℕ) : ℤ) * t := by
        have : 0 < ((2 * k + 1 : ℕ) : ℤ) * t := by positivity
        linarith
      rw [hq] at hlt hpos
      have hat : (0 : ℤ) < (2 * k + 2) * t := by positivity
      rcases lt_or_ge q 1 with hq1 | hq1
      · have : q ≤ 0 := by omega
        nlinarith
      · nlinarith
    rw [ite_eq_right hz, ite_eq_right (by omega), inv_one]

include hSec in
/-- **The sign of the sites `x₁ ≡ 0` of `C(a, 4a, c)` is trivial on the link slabs below the
last** (`a = (2k + 2) t`, `j < 2k + 1`): the standard link block placed at `j t e₁` has its sites
at `1 ≤ x₁ ≤ (j + 1) t < a`. -/
theorem inv_axisCoordSign_chamberProj_coordTorus_of_lt {t : ℤ} (ht1 : 1 < t) {k : ℕ}
    (ha : (a : ℤ) = (2 * k + 2) * t) {j : ℕ} (hj : j < 2 * k + 1)
    (x : PlaneCylinder S × SignedPerm (Fin 3))
    (hx : x ∈ stdChamberBlock (planeHeight hS) axisNormal 1
      (planeHeight hS (axisStep (S := S) t) + 1)) :
    ((fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (j • axisStep (S := S) t) x).1)⁻¹ = 1 := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective x.1
  have hh : planeHeight hS x.1 = 2 * y 0 := by
    rw [← hy]
    exact planeHeight_axis_mk hS y
  have hk : 2 * 1 < 2 * planeHeight hS x.1 + leadSign (x.2⁻¹ • axisNormal) ∧
      2 * planeHeight hS x.1 + leadSign (x.2⁻¹ • axisNormal) <
        2 * (planeHeight hS (axisStep (S := S) t) + 1) := hx
  rw [planeHeight_axisStep] at hk
  have hy0 : 1 ≤ y 0 ∧ y 0 ≤ t := by
    rcases leadSign_inv_smul_eq_one_or axisNormal_dvd_two x.2 with h | h <;> rw [h] at hk <;>
      omega
  have hc : (chamberProj (planeProj (le_of_isSection
      (isSection_coordTorus_of_isSection_diagTorus hSec)))
      (j • axisStep (S := S) t) x).1 =
        QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])
          (y + ((j : ℤ) * t) • Pi.single 0 1) := by
    change planeProj _ (x.1 + _) = _
    have e : (y : PlaneCylinder S) = planeCylinderHom S y := rfl
    rw [← hy, nsmul_axisStep, axisStep, e, ← map_add, planeProj_planeCylinderHom]
    rfl
  have ht0 : 0 < t := by omega
  rw [hc]
  dsimp only
  rw [QuotientAddGroup.mk'_apply, axisCoord_mk]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have hz : (((y 0 + (j : ℤ) * t : ℤ)) : ZMod a) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ha]
    rintro ⟨q, hq⟩
    have hj' : (j : ℤ) + 1 ≤ 2 * k + 1 := by exact_mod_cast hj
    have hlt : y 0 + (j : ℤ) * t < (2 * k + 2) * t := by nlinarith
    have hpos : 0 < y 0 + (j : ℤ) * t := by
      have : 0 ≤ (j : ℤ) * t := by positivity
      linarith
    rw [hq] at hlt hpos
    have hat : (0 : ℤ) < (2 * k + 2) * t := by positivity
    rcases lt_or_ge q 1 with hq1 | hq1
    · have : q ≤ 0 := by omega
      nlinarith
    · nlinarith
  rw [ite_eq_right hz, inv_one]

/-- **The seam gauge of `x₁` moves the coordinate seam of `C(a, 4a, c)` one link up**: the
antiperiodic background `τ_C` (seams of the steps `-1 → 0` of `x₁ mod a`, `x₂ mod 4a`,
`x₃ mod c`) times the link field of the sign `-1` of the sites `x₁ ≡ 0` is its translate
`τ_{-e₁}^* τ_C` (the seam of `x₁` on the steps `0 → 1`, the cut links of the link plane
`x₁ = ½`; `pullbackLinkField_translate_axisCoordSeam_eq`). -/
theorem mul_gaugeLinkField_axisCoordSign_eq_pullbackLinkField_coordTorus [NeZero a] [NeZero c] :
    axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
        axisCoordSeam 0 (coordTorus_dvd_zero a c) *
        gaugeLinkField (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
          (fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1) =
      pullbackLinkField (p := QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        (p' := QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (-Pi.single 0 1)))
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) := by
  rw [pullbackLinkField_mul, pullbackLinkField_mul,
    pullbackLinkField_translate_axisCoordSeam_eq (coordTorus_dvd_one a c),
    pullbackLinkField_translate_axisCoordSeam_eq (coordTorus_dvd_two a c),
    pullbackLinkField_translate_axisCoordSeam_eq (coordTorus_dvd_zero a c)]
  have h12 : ∀ {M : ℕ} [NeZero M] (f : (Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(a : ℤ), 4 * a, c] → ZMod M),
      (fun x ↦ if M ≤ (f x).val + (((0 : ℤ) : ZMod M)).val then (-1 : Circle) else 1) = 1 :=
    fun f ↦ funext fun x ↦ by
      rw [Int.cast_zero, ZMod.val_zero, add_zero, ite_eq_right (not_le.2 (f x).val_lt)]
      rfl
  have hu1 : ((-Pi.single 0 1 : Fin 3 → ℤ) 1 : ℤ) = 0 := by simp
  have hu2 : ((-Pi.single 0 1 : Fin 3 → ℤ) 2 : ℤ) = 0 := by simp
  have hu0 : ((-Pi.single 0 1 : Fin 3 → ℤ) 0 : ℤ) = -1 := by simp
  have h0 : (fun x ↦ if a ≤ (axisCoord 0 (coordTorus_dvd_zero a c) x).val +
      ((((-Pi.single 0 1 : Fin 3 → ℤ) 0 : ℤ)) : ZMod a).val then (-1 : Circle) else 1) =
      fun x ↦ -(if axisCoord 0 (coordTorus_dvd_zero a c) x = 0 then (-1 : Circle) else 1) := by
    funext x
    rw [hu0]
    by_cases hz : axisCoord 0 (coordTorus_dvd_zero a c) x = 0
    · rw [hz, ZMod.val_zero, zero_add, ite_eq_right (not_le.2 (ZMod.val_lt _)), ite_eq_left rfl,
        neg_neg]
    · rw [ite_eq_right hz]
      have ha1 : 1 < a := by
        by_contra h
        have : a = 1 := by have := NeZero.pos a; omega
        subst this
        exact hz (Subsingleton.elim _ _)
      have : Fact (1 < a) := ⟨ha1⟩
      have hv : (((-1 : ℤ)) : ZMod a).val = a - 1 := by
        rw [Int.cast_neg, Int.cast_one, ZMod.val_neg_of_ne_zero, ZMod.val_one]
      have hz1 : 1 ≤ (axisCoord 0 (coordTorus_dvd_zero a c) x).val := by
        rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]
        exact hz
      rw [hv, ite_eq_left (by omega)]
  have hneg : gaugeLinkField (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
      (fun x ↦ -(if axisCoord 0 (coordTorus_dvd_zero a c) x = 0 then (-1 : Circle) else 1)) =
      gaugeLinkField (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        (fun x ↦ if axisCoord 0 (coordTorus_dvd_zero a c) x = 0 then (-1 : Circle) else 1) := by
    funext b
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    rw [gaugeLinkField_linkEquiv, gaugeLinkField_linkEquiv, inv_neg, neg_mul_neg]
  rw [hu1, hu2, h12, h12, h0, hneg, gaugeLinkField_one]
  simp only [mul_one, mul_assoc]

include hSec in
/-- **The factors of the fold of a link layer insertion read on `C(a, 4a, c)`** (the dictionary of
the arrays of [QED3, eq:slab-chessboard-coordinate], QED3.tex 31a47c5 L2081, at the walls
`x₁ = j t + ½`): if `f`, read at `l t e₁` on `C(a, 4a, c)` and placed there, is `∏_j ι F_j`, then
the factor `m` of its fold (`axisLinkFoldIns` with the reflection `Θ_J`, `J = γ_{e₁}`; gauged by
`planeSeamGauge (2t)` on the last slab), placed at `m t e₁`, is `∏_j ι (τ_{(m - l) t e₁} F_j)` for
`m` even and `∏_j ι (Θ_g F_j)` (`g` the cover reflection in `x₁ = (t + 1 + l t + m t)/2`) for `m`
odd, transformed by the gauge `-1` of the sites `x₁ ≡ 0 mod a` (`gaugeAut`; it acts on the last
slab only, `inv_axisCoordSign_chamberProj_coordTorus_of_lt`)
(`map_extendByZero_readSlab_coordTorus_axisLink_translate`,
`map_extendByZero_slabReflectIns_readSlab_coordTorus_axisLink`,
`coe_gaugeAut_apply_of_extendByZero`, `inv_axisCoordSign_chamberProj_last_coordTorus`). -/
theorem map_extendByZero_axisLinkFoldIns_coordTorus
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {k : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (l : Fin (2 * k + 2)) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (F j)
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod)
    (m : Fin (2 * k + 2))
    (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (Fin 3) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)) :
    ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
      chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
            y.1.2)))
      ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
          (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
          (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
          (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
            (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
            (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
            (axisLinkHeight_oH hS)) f m D)
        else axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
            (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
            (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
            (axisLinkHeight_oH hS)) f m)
        (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((m : ℕ) • axisStep t) 1
            (planeHeight hS (axisStep (S := S) t) + 1) (A, z))) =
      (gaugeAut (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
          (fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
        (if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
            (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j)) u,
            quotRead_mem_even (obsTranslate_mem_admissible (hF j) _) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
          else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
            (obsReflect (mirrorReflection (Pi.single 0 1)
                (dotProduct_single_self_dvd_two 0) (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
              (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
            quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1) :
        ExteriorAlgebra ℂ _) := by
  classical
  -- the factor `m` without the seam gauge is the layer product moved to the slab `m`
  have hX : ((if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
      (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j)) u,
      quotRead_mem_even (obsTranslate_mem_admissible (hF j) _) _ u⟩ :
        ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
      else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
        (obsReflect (mirrorReflection (Pi.single 0 1)
            (dotProduct_single_self_dvd_two 0) (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
          (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
        quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
          ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))
      ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1) :
        ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
              y.1.2)))
        (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
            (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
            (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
            (axisLinkHeight_oH hS)) f m
          (readSlab (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec)))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((m : ℕ) • axisStep t) 1
              (planeHeight hS (axisStep (S := S) t) + 1) (A, z))) := by
    by_cases he : Even (m : ℕ)
    · rw [axisLinkFoldIns_of_even hS hfin r _ he,
        map_extendByZero_readSlab_coordTorus_axisLink_translate hSec hS hfin hr ht1 ha l m hF hf
          A z]
      simp only [he, ↓reduceIte, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
    · rw [axisLinkFoldIns_of_not_even hS hfin r _ he,
        map_extendByZero_slabReflectIns_readSlab_coordTorus_axisLink hSec hS hfin hr ht1 ha hγ hγγ
          l m hF hf A z]
      simp only [he, ↓reduceIte, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
  rw [coe_gaugeAut_apply_of_extendByZero
    (injective_chamberProj_coordTorus_axisLink hSec hS ht1 ha m) _ hX]
  refine congrArg _ ?_
  by_cases hm : m = Fin.last (2 * k + 1)
  · subst hm
    rw [ite_eq_left rfl]
    refine congrArg (fun φ ↦ ExteriorAlgebra.map φ _) ?_
    refine Eq.symm ((diagSubst_eq_pairMap_of_mul_self fun y ↦ ?_).trans ?_)
    · split_ifs <;> simp
    · have e (y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1)) :
          (((fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
            (chamberProj (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (((Fin.last (2 * k + 1) : Fin (2 * k + 2)) : ℕ) • axisStep (S := S) t) y.1.1).1)⁻¹ :
                Circle) = planeSeamGauge hS (2 * t) y.1.1.1 := by
        rw [Fin.val_last]
        exact inv_axisCoordSign_chamberProj_last_coordTorus hSec hS ht1 ha y.1.1 y.2
      congr 1 <;> congr 1 <;> first | exact Subsingleton.elim _ _ |
        exact funext fun y ↦ congrArg (fun w : Circle ↦ (w : ℂ)) (e y)
  · rw [ite_eq_right hm]
    have hlt : (m : ℕ) < 2 * k + 1 := by
      have h1 := m.isLt
      have h2 : (m : ℕ) ≠ 2 * k + 1 := fun h ↦ hm (Fin.ext (by rw [h, Fin.val_last]))
      omega
    have h1 : diagSubst (fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
          ((fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
            (chamberProj (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              ((m : ℕ) • axisStep (S := S) t) y.1.1).1)⁻¹) = LinearMap.id := by
      have hd : (fun y : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
            ((fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec)))
                ((m : ℕ) • axisStep (S := S) t) y.1.1).1)⁻¹) = fun _ ↦ 1 :=
        funext fun y ↦ inv_axisCoordSign_chamberProj_coordTorus_of_lt hSec hS ht1 ha hlt y.1.1 y.2
      rw [hd, diagSubst_eq_pairMap_of_mul_self fun y ↦ mul_one 1]
      simp only [Circle.coe_one, Matrix.diagonal_one, pairMap_one_one]
    rw [h1, ExteriorAlgebra.map_id, AlgHom.id_apply]

include hSec in
/-- **The partition function of the fold of a link layer insertion on `C(a, 4a, c)` is that of
the array of its moved layers on the translated background** (the right side of the fold Hölder
inequality between link planes, `exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli`,
read through the dictionary of [QED3, eq:slab-chessboard-coordinate], QED3.tex 31a47c5 L2081): if
`f`, read at `l t e₁` on `C(a, 4a, c)`, is `∏_j ι F_j`, and `Ψ` places the fold of `f` on the
slabs (`axisLinkFoldIns`, `Θ_J` at `J = γ_{e₁}`, the seam gauge `planeSeamGauge (2t)` on the last
slab), then `Z_{τ_C}[Ψ] = Z_{τ_{-e₁}^* τ_C}[∏_m X_m]`, `X_m = ∏_j ι (τ_{(m - l) t e₁} F_j)` for
`m` even and `∏_j ι (Θ_g F_j)` (`g` the cover reflection in `x₁ = (t + 1 + l t + m t)/2`) for `m`
odd (`map_extendByZero_axisLinkFoldIns_coordTorus`, `chamberFunctional_gaugeAut`,
`mul_gaugeLinkField_axisCoordSign_eq_pullbackLinkField_coordTorus`). -/
theorem chamberFunctional_axisLinkFold_eq_translate_coordTorus [NeZero a] [NeZero c]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {k : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (l : Fin (2 * k + 2)) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (F j)
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod)
    {Ψ : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
        SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) (1 + 1)),
      Ψ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
                  y.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
                (axisLinkHeight_oH hS)) f m D)
            else axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
                (axisLinkHeight_oH hS)) f m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((m : ℕ) • axisStep t) 1
                (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod) :
    chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ
        w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) r Ψ =
      chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ
        w ρ M (pullbackLinkField
          (p := QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
          (p' := QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
          (LatticeIsometry.translate _ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c]) (-Pi.single 0 1)))
          (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
            axisCoordSeam 0 (coordTorus_dvd_zero a c))) r
        (fun q ↦ ((∏ m : Fin (2 * k + 2),
          (if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
            (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j)) u,
            quotRead_mem_even (obsTranslate_mem_admissible (hF j) _) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
          else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
            (obsReflect (mirrorReflection (Pi.single 0 1)
                (dotProduct_single_self_dvd_two 0) (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
              (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
            quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))) q : ExteriorAlgebra ℂ _)) := by
  have hΨ' : Ψ = fun q ↦ (gaugeAut (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
      (fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
      (∏ m : Fin (2 * k + 2), (if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
            (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j)) u,
            quotRead_mem_even (obsTranslate_mem_admissible (hF j) _) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
          else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
            (obsReflect (mirrorReflection (Pi.single 0 1)
                (dotProduct_single_self_dvd_two 0) (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
              (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
            quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))) q : ExteriorAlgebra ℂ _) := by
    funext q
    induction q using QuotientAddGroup.induction_on with
    | H p =>
      obtain ⟨A, z⟩ := p
      refine (hΨ A z).trans ?_
      rw [map_prod, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
      exact congrArg List.prod (List.ofFn_inj.2 (funext fun m ↦
        map_extendByZero_axisLinkFoldIns_coordTorus hSec hS hfin hr ht1 ha hγ hγγ l hF hf m A z))
  rw [hΨ', ← chamberFunctional_gaugeAut,
    mul_gaugeLinkField_axisCoordSign_eq_pullbackLinkField_coordTorus]

include hSec in
/-- **The folds between link planes are observables of `C(a, 4a, c)`** (the witness of the
hypothesis `hΨ` of `exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli` and
`chamberFunctional_axisLinkFold_eq_translate_coordTorus`): the formula placing the fold of a link
layer insertion `f` on the slabs, read on representatives, is a function of the configurations of
`C(a, 4a, c)` — the gauge transformation by the sign of the sites `x₁ ≡ 0` of the array of the
moved layers (`map_extendByZero_axisLinkFoldIns_coordTorus`). -/
theorem exists_axisLinkFold_coordTorus
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {k : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (l : Fin (2 * k + 2)) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))) =
        (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r (F j)
          ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod) :
    ∃ Ψ : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
        SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
      ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) (1 + 1)),
      Ψ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
                  y.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
                (axisLinkHeight_oH hS)) f m D)
            else axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisLinkHeight_oH hS)
                (axisLinkHeight_oH hS)) f m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((m : ℕ) • axisStep t) 1
                (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod := by
  classical
  refine ⟨fun q ↦ (gaugeAut (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
      (fun y ↦ if axisCoord 0 (coordTorus_dvd_zero a c) y = 0 then (-1 : Circle) else 1)
      (∏ m : Fin (2 * k + 2),
            (if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
              (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
              (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j)) u,
              quotRead_mem_even (obsTranslate_mem_admissible (hF j) _) _ u⟩ :
                ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                  (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
            else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
              (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
              (obsReflect (mirrorReflection (Pi.single 0 1)
                  (dotProduct_single_self_dvd_two 0) (t + 1 + (l : ℤ) * t + (m : ℤ) * t))
                (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
              quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
                ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                  (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))) q : ExteriorAlgebra ℂ _),
    fun A z ↦ ?_⟩
  refine Eq.trans ?_ (congrArg List.prod (List.ofFn_inj.2 (funext fun m ↦
    map_extendByZero_axisLinkFoldIns_coordTorus hSec hS hfin hr ht1 ha hγ hγγ l hF hf m A z))).symm
  dsimp only
  rw [map_prod, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]

end LinkLayerRead

end AbelianGauge
