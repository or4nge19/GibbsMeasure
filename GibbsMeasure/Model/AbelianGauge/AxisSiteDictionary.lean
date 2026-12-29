/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisLinkDictionary

/-!
# The folds between site planes of `x₁` read on `C(a, 4a, c)`

The fold Hölder inequality between site planes of `x₁`
(`exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli`) bounds `Z_{D(a, 2a, c)}` by the
partition functions of `C(a, 4a, c)` of the folds `Ψ_l` of the layer insertions `F_l`: `F_l` on
the even slabs `m`, its reflection `Θ (F_l ∘ μ)` on the odd ones. This file reads those factors on
`C(a, 4a, c) = ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)` as products of the source's evaluations of
cover observables, the dictionary of [QED3] QED3.tex 31a47c5 L2025–2030 (copies `G^{[κ']}`) and
L2081 (the arrays of the retained layers), at the site walls `x₁ = j t` (the counterpart of
`AxisLinkDictionary` at the link walls `x₁ = j t + ½`):

* `map_extendByZero_readSlab_coordTorus_axis_translate`: a layer insertion reading `∏_j ι F_j` at
  the slab `l` reads `∏_j ι (τ_{(m - l) t e₁} F_j)` at the slab `m`
  (`map_extendByZero_readSlab_add_of_eq_prod`);
* `map_extendByZero_slabReflectIns_readSlab_coordTorus_axis`: its reflection `Θ (F_l ∘ μ)` at the
  slab `m` reads `∏_j ι (Θ_g F_j)`, `g` the cover reflection in `x₁ = (t + l t + m t)/2` and
  `J = γ_{e₁}` (`coe_reflectAut_apply_of_readSlab`, `coe_reflectAut_prod_quotRead`);
* the seam gauge `planeSeamGauge (2t)` of the last slab fixes the fold insertions of a layer
  insertion with fields in the open slab, for every spin matrix of the reflection
  (`map_pairMap_planeSeamGauge_axisFoldIns_slabReflectIns`, AxisSlabInsertion);
* `map_extendByZero_axisFoldIns_coordTorus`: the factor `m` of the fold `Ψ_l` is the moved layer
  product;
* `exists_axisFold_coordTorus`, `chamberFunctional_axisFold_eq_coordTorus`: the fold is an
  observable of `C(a, 4a, c)` and `Z_{τ_C}[Ψ_l] = Z_{τ_C}[∏_m X_m]` on the seam background itself
  (no seam moves: the site walls of `x₁` are the planes of the seams).

These are steps of the proof of [QED3, eq:slab-chessboard-coordinate] at the integer offsets of
`x₁` with arbitrary offsets of `x₂, x₃` (`AxisSiteChessboard`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L2015–2154.
-/

@[expose] public section

open Module CubicalCochain CubicalCell Set ExteriorAlgebra

namespace AbelianGauge

section SiteLayerRead

open AffineSignedPerm LatticeGauge

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hSec in
/-- **A layer insertion read on `C(a, 4a, c)` at a translated slab** (the translation half of the
dictionary of the folds between site planes; the translations of the copies `G^{[κ']}`,
QED3.tex 31a47c5 L2025–2030): if `f`, read at `l t e₁` on `C(a, 4a, c)` and placed there, is
`∏_j ι F_j`, then `f` read at `m t e₁` and placed there is `∏_j ι (τ_{(m - l) t e₁} F_j)`
(`map_extendByZero_readSlab_add_of_eq_prod`, `injective_chamberProj_coordTorus_axis`). -/
theorem map_extendByZero_readSlab_coordTorus_axis_translate
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {N₀ : ℕ} (ha : (a : ℤ) = (2 * N₀ + 2) * t)
    (l : Fin (2 * N₀ + 2)) (m : ℕ) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0
          (planeHeight hS (axisStep (S := S) t) + 0)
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
      chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep (S := S) t) + 0) ↦
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec))) (m • axisStep t) y.1.1, y.1.2)))
      (f (readSlab (planeProj (le_of_isSection
        (isSection_coordTorus_of_isSection_diagTorus hSec)))
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (m • axisStep t) 0
        (planeHeight hS (axisStep (S := S) t) + 0)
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
    (P := fun y ↦ y.1 ∈ stdChamberBlock (planeHeight hS) axisNormal 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (injective_chamberProj_coordTorus_axis hSec hS ht1 ha l) hf A z

include hSec in
/-- **The reflection of a layer insertion read on `C(a, 4a, c)`** (the reflection half of the
dictionary of the folds between site planes; the reflections `Θ` of the copies `G^{[κ']}`,
QED3.tex 31a47c5 L2025–2030, `eq:reg-grassmann-reflection` L1136–1141): if `f`, read at `l t e₁`
on `C(a, 4a, c)` and placed there, is `∏_j ι F_j`, then the reflected insertion `Θ_J (f ∘ μ)`
(`slabReflectIns` at `J = γ_{e₁}`, `μ = axisSlabMirror`) of the slab at `m t e₁`, placed there, is
`∏_j ι (Θ_g F_j)`, `g` the cover reflection in `x₁ = (t + l t + m t)/2` (`mirrorReflection`;
`coe_reflectAut_apply_of_readSlab` with the torus reflection `x₁ ↦ t + l t + m t - x₁`,
`planeProj_axisSlabRefl_add`, `coe_reflectAut_eq_quotRead_obsReflect`). -/
theorem map_extendByZero_slabReflectIns_readSlab_coordTorus_axis
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {N₀ : ℕ} (ha : (a : ℤ) = (2 * N₀ + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (l : Fin (2 * N₀ + 2)) (m : ℕ) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0
          (planeHeight hS (axisStep (S := S) t) + 0)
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
      chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep (S := S) t) + 0) ↦
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec))) (m • axisStep t) y.1.1, y.1.2)))
      (slabReflectIns axisNormal_dvd_two (signedPerm_axisSlabRefl hS t)
        (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2) (spinMatrix γ (unitNormal axisNormal))
        (axisStep_add_eq hS) (axisStep_add_eq hS)
        (f (axisSlabMirror hS hfin r (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (m • axisStep t) 0
          (planeHeight hS (axisStep (S := S) t) + 0)
          (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
            (Fin 3) (1 + 1) → ℤ)))))) =
      (List.ofFn fun j ↦ quotRead (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
        (obsReflect (mirrorReflection (Pi.single 0 1)
            (dotProduct_single_self_dvd_two 0) (t + (l : ℤ) * t + (m : ℤ) * t))
          (spinMatrix γ (unitNormal axisNormal)) (F j))
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)).prod := by
  classical
  have hSec' := isSection_coordTorus_of_isSection_diagTorus hSec
  have hSΛ := le_of_isSection hSec'
  have hneg := map_axisNeg_frameLattice_coordFrame (0 : Fin 3) ![(a : ℤ), 4 * a, c]
  -- the placement of the standard block at `l t e₁` is injective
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
      simpa using h) 0 l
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
          chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦
            (chamberProj (planeProj hSΛ) (axisStep ((l : ℕ) * t)) y.1.1, y.1.2)))
          (f (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
            (axisStep ((l : ℕ) * t)) 0 (planeHeight hS (axisStep (S := S) t) + 0)
            (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
              (Fin 3) (1 + 1) → ℤ)))) := fun A z ↦ by
    rw [← nsmul_axisStep, hf A z]
    simp only [G, Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
  -- the torus reflection `x₁ ↦ t + l t + m t - x₁` and the cover reflection covering it
  let θ' := (LatticeReflection.axisSite 0 hneg).translate
    ((((t + (l : ℤ) * t + (m : ℤ) * t) • Pi.single 0 1 : Fin 3 → ℤ)) :
      (Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
    fun x ↦ LatticeReflection.axisSite_toFun_add_zsmul_single 0 hneg x _
  have key := coe_reflectAut_apply_of_readSlab (θ := axisSlabRefl hS t) (θ' := θ')
    (v := axisStep ((l : ℕ) * t)) (v' := axisStep ((m : ℤ) * t))
    (axisSlabRefl_dirs_eq hS hneg _) (axisSlabRefl_sign_eq hS hneg _)
    (fun x ↦ planeProj_axisSlabRefl_add hS hSΛ hneg ((l : ℕ) * t) ((m : ℤ) * t) x)
    axisNormal_dvd_two (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS)
    (Fin 2 ⊕ Fin 2) r hγ hγγ (fun i ↦ planeProj_planeCylinderHom hSΛ _) (axisStep_add_eq hS)
    ((add_comm _ _).trans (axisStep_add_eq hS)) (axisStep_add_eq hS) (axisStep_add_eq hS) hq hG
    A z
  rw [nsmul_axisStep]
  refine key.symm.trans ?_
  exact coe_reflectAut_prod_quotRead
    (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) θ'
    (mk'_mirrorReflection_single_smul 0 hneg (t + (l : ℤ) * t + (m : ℤ) * t))
    (by rw [mirrorReflection_single_eq_ofIsometry]; rfl) hr
    axisNormal_dvd_two hγ hγγ hF ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1)

include hSec in
/-- **The factors of the fold of a layer insertion read on `C(a, 4a, c)`** (the dictionary of the
arrays of [QED3, eq:slab-chessboard-coordinate], QED3.tex 31a47c5 L2081, at the walls
`x₁ = j t`): if `f`, with fields at heights in `(0, 2t)`, read at `l t e₁` on `C(a, 4a, c)` and
placed there, is `∏_j ι F_j`, then the factor `m` of its fold (`axisFoldIns` with the reflection
`Θ_J`, `J = γ_{e₁}`; gauged by `planeSeamGauge (2t)` on the last slab, which fixes it,
`map_pairMap_planeSeamGauge_axisFoldIns_slabReflectIns`), placed at `m t e₁`, is
`∏_j ι (τ_{(m - l) t e₁} F_j)` for `m` even and `∏_j ι (Θ_g F_j)` (`g` the cover reflection in
`x₁ = (t + l t + m t)/2`) for `m` odd (`map_extendByZero_readSlab_coordTorus_axis_translate`,
`map_extendByZero_slabReflectIns_readSlab_coordTorus_axis`). -/
theorem map_extendByZero_axisFoldIns_coordTorus
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {k : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (l : Fin (2 * k + 2)) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hfS : ∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) |
        0 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < 2 * t})
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0
          (planeHeight hS (axisStep (S := S) t) + 0)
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
      chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
        (planeHeight hS (axisStep (S := S) t) + 0) ↦
        (chamberProj (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
            y.1.2)))
      ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
          (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
          (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
          (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
            (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
            (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS) (axisStep_add_eq hS))
            f m D)
        else axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
            (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
            (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS) (axisStep_add_eq hS))
            f m)
        (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((m : ℕ) • axisStep t) 0
            (planeHeight hS (axisStep (S := S) t) + 0) (A, z))) =
      ((if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
          (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j)) u,
          quotRead_mem_even (obsTranslate_mem_admissible (hF j) _) _ u⟩ :
            ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
              (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
        else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
          (obsReflect (mirrorReflection (Pi.single 0 1)
              (dotProduct_single_self_dvd_two 0) (t + (l : ℤ) * t + (m : ℤ) * t))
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
            (dotProduct_single_self_dvd_two 0) (t + (l : ℤ) * t + (m : ℤ) * t))
          (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
        quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
          ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))
      ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) r 1) :
        ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
              y.1.2)))
        (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
            (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
            (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS) (axisStep_add_eq hS)) f m
          (readSlab (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec)))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((m : ℕ) • axisStep t) 0
              (planeHeight hS (axisStep (S := S) t) + 0) (A, z))) := by
    unfold axisFoldIns
    split_ifs with he
    · rw [map_extendByZero_readSlab_coordTorus_axis_translate hSec hS hfin hr ht1 ha l m hF hf A z]
      simp only [Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
    · beta_reduce
      rw [map_extendByZero_slabReflectIns_readSlab_coordTorus_axis hSec hS hfin hr ht1 ha hγ hγγ
        l m hF hf A z]
      simp only [Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
  rw [hX]
  refine congrArg _ ?_
  by_cases hm : m = Fin.last (2 * k + 1)
  · rw [ite_eq_left hm]
    exact map_pairMap_planeSeamGauge_axisFoldIns_slabReflectIns hS hfin r _ hfS (m : ℕ) _
  · rw [ite_eq_right hm]

include hSec in
/-- **The partition function of the fold of a layer insertion on `C(a, 4a, c)` is that of the
array of its moved layers** (the right side of the fold Hölder inequality between site planes,
`exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli`, read through the dictionary of
[QED3, eq:slab-chessboard-coordinate], QED3.tex 31a47c5 L2081): if `f`, with fields at heights in
`(0, 2t)`, read at `l t e₁` on `C(a, 4a, c)`, is `∏_j ι F_j`, and `Ψ` places the fold of `f` on
the slabs (`axisFoldIns`, `Θ_J` at `J = γ_{e₁}`, the seam gauge `planeSeamGauge (2t)` on the last
slab), then `Z_{τ_C}[Ψ] = Z_{τ_C}[∏_m X_m]`, `X_m = ∏_j ι (τ_{(m - l) t e₁} F_j)` for `m` even
and `∏_j ι (Θ_g F_j)` (`g` the cover reflection in `x₁ = (t + l t + m t)/2`) for `m` odd
(`map_extendByZero_axisFoldIns_coordTorus`). -/
theorem chamberFunctional_axisFold_eq_coordTorus [NeZero a] [NeZero c]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {k : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (l : Fin (2 * k + 2)) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hfS : ∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) |
        0 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < 2 * t})
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0
          (planeHeight hS (axisStep (S := S) t) + 0)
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
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
                  y.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS) (axisStep_add_eq hS))
                f m D)
            else axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS) (axisStep_add_eq hS))
                f m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((m : ℕ) • axisStep t) 0
                (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod) :
    chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ
        w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) r Ψ =
      chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) γ
        w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) r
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
                (dotProduct_single_self_dvd_two 0) (t + (l : ℤ) * t + (m : ℤ) * t))
              (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
            quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
              ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))) q : ExteriorAlgebra ℂ _)) := by
  refine congrArg (chamberFunctional _ γ w ρ M _ r) (funext fun q ↦ ?_)
  induction q using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    refine (hΨ A z).trans ?_
    rw [Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]
    exact congrArg List.prod (List.ofFn_inj.2 (funext fun m ↦
      map_extendByZero_axisFoldIns_coordTorus hSec hS hfin hr ht1 ha hγ hγγ l hF hfS hf m A z))

include hSec in
/-- **The folds between site planes are observables of `C(a, 4a, c)`** (the witness of the
hypothesis `hΨ` of `exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli` and
`chamberFunctional_axisFold_eq_coordTorus`): the formula placing the fold of a layer insertion
`f` with fields in the open slab on the slabs, read on representatives, is a function of the
configurations of `C(a, 4a, c)` — the array of the moved layers
(`map_extendByZero_axisFoldIns_coordTorus`). -/
theorem exists_axisFold_coordTorus
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {t : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0))]
    {r : ℝ} (hr : r ≠ 0) (ht1 : 1 < t) {k : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (l : Fin (2 * k + 2)) {k' : ℕ} {U : Fin k' → Set (Fin 3 → ℝ)}
    {F : Fin k' → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ j, F j ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥ (U j))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hfS : ∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) |
        0 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < 2 * t})
    (hf : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) (1 + 1)),
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun y :
        chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
          (chamberProj (planeProj (le_of_isSection
            (isSection_coordTorus_of_isSection_diagTorus hSec))) ((l : ℕ) • axisStep t) y.1.1,
            y.1.2)))
        (f (readSlab (planeProj (le_of_isSection
          (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0
          (planeHeight hS (axisStep (S := S) t) + 0)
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
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) y.1.1,
                  y.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (Matrix.diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS) (axisStep_add_eq hS))
                f m D)
            else axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix γ (unitNormal axisNormal)) (axisStep_add_eq hS) (axisStep_add_eq hS))
                f m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((m : ℕ) • axisStep t) 0
                (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod := by
  classical
  refine ⟨fun q ↦ ((∏ m : Fin (2 * k + 2),
      (if Even (m : ℕ) then ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
        (obsTranslate (Pi.single 0 (((m : ℤ) - l) * t)) (F j)) u,
        quotRead_mem_even (obsTranslate_mem_admissible (hF j) _) _ u⟩ :
          ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r)
      else ∏ j, (fun u ↦ ⟨quotRead (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r
        (obsReflect (mirrorReflection (Pi.single 0 1)
            (dotProduct_single_self_dvd_two 0) (t + (l : ℤ) * t + (m : ℤ) * t))
          (spinMatrix γ (unitNormal axisNormal)) (F j)) u,
        quotRead_mem_even (obsReflect_mem_admissible (hF j) _ _) _ u⟩ :
          ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) r))) q : ExteriorAlgebra ℂ _),
    fun A z ↦ ?_⟩
  refine Eq.trans ?_ (congrArg List.prod (List.ofFn_inj.2 (funext fun m ↦
    map_extendByZero_axisFoldIns_coordTorus hSec hS hfin hr ht1 ha hγ hγγ l hF hfS hf m A
      z))).symm
  dsimp only
  rw [Finset.prod_apply, coe_prod_univ_eq_prod_ofFn]

end SiteLayerRead

end AbelianGauge
