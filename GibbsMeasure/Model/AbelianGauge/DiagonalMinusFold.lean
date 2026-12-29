/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalDualFold
public import GibbsMeasure.Model.AbelianGauge.AxisDualTwist

/-!
# The reflection of a two-class chain in an `ℓ₋` mirror

On the cylinder `ℤ³ ⧸ S` of a cross-section along the diagonal normal `m = e₁ - e₂` (the mirror
family `ℓ₋`, `h = x₁ - x₂`) every level is a diagonal mirror through sites; its cut cells are the
plaquettes and cubes in the directions `e₁, e₂` at the sites of the level.

* **The cells of a level** (`planeHeight_single_diagMinus`, `heightMin_diagMinus`,
  `heightMax_diagMinus`, `of_mem_cutCells_diagMinus`).
* **The reflection in `ℓ₋`** (`planeRefl_diagMinus_dirs_sign`): it exchanges `e₁` and `e₂` with the
  sign `1` and fixes `e₃`; it carries a cell cut by the level `o` to its translate by `-o m` with
  orientation `-1` (`cellMap_planeRefl_diagMinus_of_mem_cutCells`), and by the reflection in the
  plane `a` to its translate by `(a - o) m` (`cellMap_planeSlabRefl_diagMinus_of_mem_cutCells`).
  It reverses no link, so the reversal indicator of a window vanishes
  (`reversalIndicator_diagMinus`).
* **The photon side of a two-class chain** (classes `twoClass`, offsets `0`, `ε`,
  `twoClassOfs`; steps `s₁ - s₀ = b m`, `s₂ - s₁ = (b + ε) m`; the reflection in the plane
  `b + ε`): `collarCells_zero_three_diagMinus`, `cellMap_diagMinusChain_of_mem_collarCells`,
  `cellMap_diagMinusChain_cellTranslate_of_mem_collarCells`,
  `cellMap_diagMinusChain_of_mem_cutCells`,
  `upperGram_eq_lowerGram_diagMinusChain` (the shared level `ε`),
  `lowerGram_eq_upperGram_diagMinusChain` (the closing level `0`). Design remark: the second
  class places the shared level at the offset `ε`, which covers `n/2 = 2b + ε` odd.
* **The fermion side** (`symSlabFock_diagMinus`, `symSlabFock_diagMinus_mul_fockParity`,
  `chainSymFock_diagMinusChain_one`): the two levels at the offsets `0` and `ε`
  (`symSlabFock_reflectLinkField_of_levels`), the closing parity carried by the seam gauge from
  the height `2b + 2ε - 1` on.
* **The reflection rule** (`transferOp_dualKernel_diagMinusChain_one`, [LP1]
  `eq:slab-operator-rules` across an `ℓ₋` mirror): the instance of
  `transferOp_dualKernel_one_eq_adjoint`.
* **The twisted reflection rule** (`symSlabFock_diagMinus_shear_apply`,
  `exists_transferOp_dualKernel_diagMinusChain_shear`): with the closing step sheared,
  `s₂ - s₁ = (b + ε) m + d` (`d` of height `0`; for `C(n)`, whose closing vector `n e₁` is
  `(n/2) m + (n/2) e₊`), and the background `τ' · dG` on the second window, the second slab
  operator is `U 𝔖₀⋆` with `U` unitary (the instance of `exists_transferOp_dualKernel_shear`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `eq:slab-three-untwistings` (the operation `C(n) → D'(n/2, n, n)` along `ℓ₋`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

variable {S : AddSubgroup (Fin 3 → ℤ)}

/-! ### The cells of a cylinder along `ℓ₋` -/

section Minus

variable (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

theorem diagMinusNormal_dotProduct_self : diagMinusNormal ⬝ᵥ diagMinusNormal = 2 := by
  rw [diagMinusNormal_dotProduct]
  rfl

theorem planeHeight_single_diagMinus (i : Fin 3) :
    planeHeight hS (planeCylinderHom S (Pi.single i 1)) = diagMinusNormal i := by
  rw [planeHeight_planeCylinderHom, diagMinusNormal_dotProduct_self, dotProduct_single, mul_one,
    show (2 : ℤ) / 2 = 1 from rfl, one_mul]

theorem heightMin_diagMinus {n : ℕ} (c : CubicalCell (PlaneCylinder S) (Fin 3) n) :
    c.heightMin (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site - if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 := by
  rw [CubicalCell.heightMin]
  simp only [planeHeight_single_diagMinus hS]
  have hm : ∀ x : Fin 3, min 0 (diagMinusNormal x) = -if x = 1 then 1 else 0 := fun x ↦ by
    fin_cases x <;> rfl
  simp only [hm, Finset.sum_neg_distrib, Finset.sum_ite_eq', sub_eq_add_neg]

theorem heightMax_diagMinus {n : ℕ} (c : CubicalCell (PlaneCylinder S) (Fin 3) n) :
    c.heightMax (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site + if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 := by
  rw [CubicalCell.heightMax]
  simp only [planeHeight_single_diagMinus hS]
  have hm : ∀ x : Fin 3, max 0 (diagMinusNormal x) = if x = 0 then 1 else 0 := fun x ↦ by
    fin_cases x <;> rfl
  simp only [hm, Finset.sum_ite_eq']

/-- **The cells cut by a level `o` of `ℓ₋`** lie in the directions `e₁`, `e₂` and sit at the
height `o`. -/
theorem of_mem_cutCells_diagMinus {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {o : ℤ}
    {n : ℕ} {σ : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o n) :
    (0 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) ∧ (1 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) ∧
      planeHeight hS σ.site = o := by
  obtain ⟨-, h1, h2⟩ := mem_cutCells.1 hσ
  rw [heightMin_diagMinus hS] at h1
  rw [heightMax_diagMinus hS] at h2
  by_cases h0 : (0 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) <;>
    by_cases h1' : (1 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) <;>
    simp only [h0, h1', ↓reduceIte] at h1 h2
  · exact ⟨h0, h1', by omega⟩
  all_goals omega

/-- **The reflection in `ℓ₋` exchanges `e₁` and `e₂` with the sign `1`** and fixes `e₃`. -/
theorem planeRefl_diagMinus_dirs_sign (i : Fin 3) :
    (planeRefl diagMinusNormal_dvd_two hS).dirs i = Equiv.swap 0 1 i ∧
      (planeRefl diagMinusNormal_dvd_two hS).sign i = 1 := by
  refine LatticeReflection.dirs_sign_of_signedPerm_smul_single _ ?_
  rw [signedPerm_planeRefl, SignedPerm.reflection_smul (R := ℤ)]
  funext k
  fin_cases i <;> fin_cases k <;> rfl

theorem planeCylinderHom_diagMinusNormal :
    planeCylinderHom S diagMinusNormal =
      planeCylinderHom S (Pi.single 0 1) - planeCylinderHom S (Pi.single 1 1) := by
  rw [← map_sub]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem planeRefl_diagMinus_dirs :
    (planeRefl diagMinusNormal_dvd_two hS).dirs = Equiv.swap 0 1 :=
  Equiv.ext fun i ↦ (planeRefl_diagMinus_dirs_sign hS i).1

theorem planeRefl_diagMinus_sign :
    (planeRefl diagMinusNormal_dvd_two hS).sign = fun _ ↦ 1 :=
  funext fun i ↦ (planeRefl_diagMinus_dirs_sign hS i).2

/-- **The orientation of the reflection in `ℓ₋`**: `-1` on the cells with both directions `e₁`,
`e₂`. -/
theorem cellSign_planeRefl_diagMinus_of_mem {n : ℕ}
    {c : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (h0 : (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3))) (h1 : (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3))) :
    cellSign (planeRefl diagMinusNormal_dvd_two hS) c = -1 := by
  change orientation (R := ℤ) (planeRefl diagMinusNormal_dvd_two hS).dirs
    (planeRefl diagMinusNormal_dvd_two hS).sign (c.dirs : Finset (Fin 3)) = -1
  rw [orientation_eq_prod_mul, planeRefl_diagMinus_dirs, orientation_swap_of_mem (by decide) h0 h1,
    planeRefl_diagMinus_sign]
  simp

/-- **The cells cut by a level `o` of `ℓ₋` are carried by the reflection in the plane `0` to their
translates by `-o m`, with orientation `-1`.** -/
theorem cellMap_planeRefl_diagMinus_of_mem_cutCells
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {o : ℤ} {n : ℕ}
    {σ : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o n) :
    (planeRefl diagMinusNormal_dvd_two hS).cellMap σ =
        cellTranslate (-(o • planeCylinderHom S diagMinusNormal)) σ ∧
      cellSign (planeRefl diagMinusNormal_dvd_two hS) σ = -1 := by
  obtain ⟨h0, h1, hs⟩ := of_mem_cutCells_diagMinus hS hσ
  refine ⟨CubicalCell.ext ?_ (Subtype.ext (Finset.ext fun i ↦ ?_)),
    cellSign_planeRefl_diagMinus_of_mem hS h0 h1⟩
  · have hf : ((σ.dirs : Finset (Fin 3)).filter fun i ↦
        (planeRefl diagMinusNormal_dvd_two hS).sign i = -1) = ∅ := by
      ext i
      rw [Finset.mem_filter, planeRefl_diagMinus_sign]
      simp
    rw [LatticeReflection.cellMap_site, hf, Finset.sum_empty, sub_zero, planeRefl_toFun_eq_sub,
      hs, cellTranslate_site, sub_eq_add_neg]
  · rw [LatticeReflection.coe_cellMap_dirs, Finset.mem_map_equiv, LatticeReflection.dirs_symm_apply,
      planeRefl_diagMinus_dirs, cellTranslate_dirs]
    fin_cases i <;> simp [h0, h1, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide)]

/-- **The cells cut by a level `o` of `ℓ₋` under the reflection in the plane `a`**: carried to
their translates by `(a - o) m`, with orientation `-1`. -/
theorem cellMap_planeSlabRefl_diagMinus_of_mem_cutCells
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} (a : ℤ) {o : ℤ} {n : ℕ}
    {σ : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o n) :
    (planeSlabRefl diagMinusNormal_dvd_two hS a).cellMap σ =
        cellTranslate ((a - o) • planeCylinderHom S diagMinusNormal) σ ∧
      cellSign (planeSlabRefl diagMinusNormal_dvd_two hS a) σ = -1 :=
  ⟨cellMap_planeSlabRefl_of_cellMap_planeRefl diagMinusNormal_dvd_two hS a
    (cellMap_planeRefl_diagMinus_of_mem_cutCells hS hσ).1,
    (cellMap_planeRefl_diagMinus_of_mem_cutCells hS hσ).2⟩

/-- **The reflections in the `ℓ₋` planes reverse no link**: the reversal indicator of every window
vanishes on the links. -/
theorem reversalIndicator_diagMinus {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    (a δ o H : ℤ) :
    reversalIndicator hfin (planeSlabRefl diagMinusNormal_dvd_two hS a) δ o H 1 = 0 := by
  funext c
  unfold reversalIndicator
  split_ifs with hc
  · exfalso
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
    have hc' := hc.2
    change orientation (R := ℤ) (planeRefl diagMinusNormal_dvd_two hS).dirs
      (planeRefl diagMinusNormal_dvd_two hS).sign {ν} = -1 at hc'
    rw [AffineSignedPerm.orientation_singleton, planeRefl_diagMinus_sign] at hc'
    simp at hc'
  · rfl

end Minus


/-! ### The two slabs of a two-class chain along `ℓ₋` -/

section MinusChain

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {ε b : ℤ}
  {s : Fin (0 + 2 + 1) → PlaneCylinder S}

omit [DecidableEq (PlaneCylinder S)] in
/-- **No cube lies in an `ℓ₋` level**: the cells in a level have their directions in the mirror,
which contains only `e₃`. -/
theorem collarCells_zero_three_diagMinus (o : ℤ) :
    collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o 3 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have h0 := (of_mem_collarCells_zero diagMinusNormal_dvd_two hS hc).2 0 (by
    have hcard : (c.dirs : Finset (Fin 3)).card = 3 := Set.powersetCard.card_eq c.dirs
    rw [Finset.eq_univ_of_card _ hcard]
    exact Finset.mem_univ _)
  exact absurd h0 (by decide)

omit [DecidableEq (PlaneCylinder S)] in
/-- **The cells in the level `0` are carried to the closing level of the second slab** by the
reflection in the plane `b + ε` (to their translates by `v' = (b + ε) m`), with orientation
`1`. -/
theorem cellMap_diagMinusChain_of_mem_collarCells {v' : PlaneCylinder S}
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal) (k : ℕ)
    (c : CubicalCell (PlaneCylinder S) (Fin 3) k)
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 k) :
    (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).cellMap c = cellTranslate v' c ∧
      cellSign (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) c = 1 := by
  have h := cellMap_planeSlabRefl_of_mem_collarCells diagMinusNormal_dvd_two hS (b + ε) hc
  rwa [sub_zero, ← hv'] at h

omit [DecidableEq (PlaneCylinder S)] in
/-- **The cells in the shared level `ε`, read from the first slab, are carried to themselves** by
the reflection in the plane `b + ε` (the step `v = b m` of the first slab, e.g. `v = s₁ - s₀`),
with orientation `1`. -/
theorem cellMap_diagMinusChain_cellTranslate_of_mem_collarCells {v : PlaneCylinder S}
    (hv : v = b • planeCylinderHom S diagMinusNormal) (k : ℕ)
    (c : CubicalCell (PlaneCylinder S) (Fin 3) k)
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε k) :
    (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).cellMap (cellTranslate v c) = c ∧
      cellSign (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) c = 1 := by
  have h := cellMap_planeSlabRefl_of_mem_collarCells diagMinusNormal_dvd_two hS (b + ε) hc
  refine ⟨?_, h.2⟩
  rw [hv, cellMap_planeSlabRefl_cellTranslate, h.1, show b + ε - ε = b by ring,
    cellTranslate_neg_cellTranslate]

omit [DecidableEq (PlaneCylinder S)] in
/-- **The cut cells of a level `o`, read through `v = (a - o) m`, are carried back to themselves**
by the reflection in the plane `a`, with orientation `-1`. -/
theorem cellMap_diagMinusChain_of_mem_cutCells {a o : ℤ} {v : PlaneCylinder S}
    (hv : v = (a - o) • planeCylinderHom S diagMinusNormal) (k : ℕ)
    (σ : CubicalCell (PlaneCylinder S) (Fin 3) k)
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o k) :
    (planeSlabRefl diagMinusNormal_dvd_two hS a).cellMap (cellTranslate v σ) = σ ∧
      cellSign (planeSlabRefl diagMinusNormal_dvd_two hS a) (cellTranslate v σ) = -1 := by
  have h := cellMap_planeSlabRefl_diagMinus_of_mem_cutCells hS a hσ
  refine ⟨?_, h.2⟩
  rw [hv, cellMap_planeSlabRefl_cellTranslate, h.1, cellTranslate_neg_cellTranslate]

/-- **The Gram vectors of the shared `ℓ₋` level `ε` are exchanged by the reflection** in the plane
`b + ε`: the Gram vector of the second slab at its lower level is that of the reflected variables
at the upper level of the first slab (the step `v = b m` of the first slab, e.g. `v = s₁ - s₀`). -/
theorem upperGram_eq_lowerGram_diagMinusChain {v : PlaneCylinder S}
    (hv : v = b • planeCylinderHom S diagMinusNormal) {H' : ℤ}
    (hoH : 0 + H' = 2 * (b + ε)) (hHo : planeHeight hS v + ε + ε = 2 * (b + ε))
    (c : cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin ε 1 → ℤ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 ε H')
    (η : GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin ε 1) :
    upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r c D η =
      lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r v ε c
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D) η :=
  upperGram_eq_lowerGram_slabMirrorVar _ r _ hoH hHo
    (fun n σ hσ ↦ cellMap_diagMinusChain_of_mem_cutCells hS
      (by rw [hv, show b + ε - ε = b by ring]) n σ hσ)
    (fun σ _ ↦ by rw [reversalIndicator_diagMinus, map_zero]; rfl) c D η

/-- **The Gram vectors of the closing `ℓ₋` level `0` are exchanged by the reflection** in the
plane `b + ε`: the Gram vector of the second slab at its upper level, read through
`v = (b + ε) m`, is that of the reflected variables at the lower level of the first slab. -/
theorem lowerGram_eq_upperGram_diagMinusChain {v : PlaneCylinder S}
    (hv : v = (b + ε) • planeCylinderHom S diagMinusNormal) {H H' : ℤ}
    (hH' : H' = planeHeight hS v + 0) (hoH : 0 + H' = 2 * (b + ε)) (hHo : H + ε = 2 * (b + ε))
    (c : cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 → ℤ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 ε H')
    (η : GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1) :
    lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r v 0 c D η =
      upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r c
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (H := H) hoH hHo D)
        η := by
  subst hH'
  have h := upperGram_eq_lowerGram_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (v := v) (o := ε)
    ((add_comm ε H).trans hHo) (by omega)
    (fun n σ hσ ↦ cellMap_diagMinusChain_of_mem_cutCells hS
      (by rw [hv, sub_zero]) n σ hσ)
    (fun σ _ ↦ by rw [reversalIndicator_diagMinus, map_zero]; rfl) c
    (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D) η
  rw [h, slabMirrorVar_slabMirrorVar]

end MinusChain


/-! ### The slab Fock matrices of a two-class chain along `ℓ₋` -/

section MinusFock

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **[LP1] `eq:slab-matrix-adjoint` between the two levels of a chain along `ℓ₋`**: the slab from
the level `0` to `H = h v + ε` (`v = b m`) with the background `τ'` on its window and the slab
from `ε` to `H' = h v'` (`v' = (b + ε) m`) with `τ'` on its window, reflected into one another in
the plane `b + ε`, have adjoint symmetric slab Fock matrices `β 𝔑[x] α` (`α = √|c|`,
`β = -j_σ √|c|`, `c` the crossing coefficients of each level in the eigenframe of the normal) at
the reflected variables, for a Grassmann insertion `x` of the first slab and its reflection
`x' = Θ x` (`slabReflectIns`, the spin signs of the normal) in the second
(`symSlabFock_reflectLinkField_of_levels`; `x = x' = 1` is the case of the insertion `1`). -/
theorem symSlabFock_diagMinus (hr : r ≠ 0) {ε b : ℤ} {v v' : PlaneCylinder S}
    (hv : v = b • planeCylinderHom S diagMinusNormal)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    {H H' : ℤ} (hH : H = planeHeight hS v + ε) (hgap : 0 < H) (hH' : H' = planeHeight hS v' + 0)
    (hgap' : ε < H') (hoH : 0 + H' = 2 * (b + ε)) (hHo : H + ε = 2 * (b + ε))
    (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u c = τ' c)
    (hu' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε H' 1,
      u' c = τ' c)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 ε H')
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ
      Fin 2 → ℂ))
    (x' : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε H' ×ₗ
      Fin 2 → ℂ))
    (hx : x' = slabReflectIns diagMinusNormal_dvd_two
      (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
      (diagonal (normalSign diagMinusNormal)) hoH ((add_comm ε H).trans hHo) x) :
    fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2 ↦
          -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
          diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u' D) ε H') x' v' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
            (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) =
      (fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
          diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u
              (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)) 0 H) x
          v hH hgap *
        fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
            (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  subst hv hv'
  have hΘv : ∀ (k : ℤ) (x : PlaneCylinder S),
      (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun
          (x + k • planeCylinderHom S diagMinusNormal) =
        (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun x -
          k • planeCylinderHom S diagMinusNormal := fun k x ↦ by
    rw [planeSlabRefl, LatticeReflection.translate_toFun, LatticeReflection.translate_toFun,
      planeRefl_add_zsmul_normal]
    abel
  have hfix : ∀ x, planeHeight hS x = 0 → (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun
      x - (b + ε) • planeCylinderHom S diagMinusNormal = x := fun x hx ↦ by
    rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_toFun_eq_sub, hx, zero_smul,
      sub_zero, add_sub_cancel_right]
  have hfix' : ∀ x, planeHeight hS x = ε → (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun
      x - b • planeCylinderHom S diagMinusNormal = x := fun x hx ↦ by
    rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_toFun_eq_sub, hx, add_zsmul]
    abel
  have hε : ∃ x, planeHeight hS x = ε := ⟨ε • planeCylinderHom S (Pi.single 0 1), by
    rw [map_zsmul, planeHeight_single_diagMinus, smul_eq_mul]
    simp [diagMinusNormal]⟩
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u' D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D) fun c hc ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' c (mem_slabWindowCells_of_mem_heightWindow le_rfl hc)]]
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)) fun c hc ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu c (mem_slabWindowCells_of_mem_heightWindow le_rfl hc)]]
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r τ' D)
    (u' := reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      (slabLinkField (planeCylinderHom S) hfin 0 r τ'
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)))
      fun c hc ↦ slabLinkField_slabMirrorVar hS hfin r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hr τ' hτ' hoH hHo D
        (mem_slabWindowCells_of_mem_heightWindow le_rfl hc)]
  have key := symSlabFock_reflectLinkField_of_levels diagMinusNormal_dvd_two
    (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
    (isHermitian_normalGamma diagMinusNormal) (normalGamma_mul_add diagMinusNormal)
    (spinMatrix_normalGamma diagMinusNormal) w ρ M (normalSign_eq_one_or diagMinusNormal_dvd_two)
    (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH ((add_comm ε H).trans hHo)
    (hΘv b) (hΘv (b + ε)) ⟨0, map_zero _⟩ hε hfix hfix' hH hgap hH' hgap'
    (slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    x x' hx
  exact key


/-- **[LP1] `eq:slab-matrix-adjoint` between the two levels of a chain along `ℓ₋` with the closing
parity**: as `symSlabFock_diagMinus`, with `τ' · dg` on the window of the second slab, `g` the seam
gauge from the height `H' - 1` on (`b ≥ 2`, `ε ≥ 0`), which carries the antiperiodic closing
across the upper crossing sites at the heights `H' - 1`, `H'`: with the closing parity on the
second slab, its symmetric slab Fock matrix is the adjoint of that of the first. -/
theorem symSlabFock_diagMinus_mul_fockParity (hr : r ≠ 0) {ε b : ℤ} (hε : 0 ≤ ε) (hb : 2 ≤ b)
    {v v' : PlaneCylinder S} (hv : v = b • planeCylinderHom S diagMinusNormal)
    (hv' : v' = (b + ε) • planeCylinderHom S diagMinusNormal)
    {H H' : ℤ} (hH : H = planeHeight hS v + ε) (hgap : 0 < H) (hH' : H' = planeHeight hS v' + 0)
    (hgap' : ε < H') (hoH : 0 + H' = 2 * (b + ε)) (hHo : H + ε = 2 * (b + ε))
    (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u c = τ' c)
    (hu' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε H' 1,
      u' c = (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H' - 1))) c)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 ε H') :
    fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2 ↦
          -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
          diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u' D) ε H') 1 v' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
            (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) * fockParity =
      (fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
          diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u
              (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)) 0 H) 1
          v hH hgap *
        fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
            (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  have hH'2 : H' = 2 * (b + ε) := by omega
  -- the seam gauge moves the closing parity onto the upper level
  have hlow : ∀ z : keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (2 * ε + 1),
      planeSeamGauge hS (H' - 1) z.1.1.1 = 1 := fun z ↦ by
    have hk := two_mul_planeHeight_of_chamberKey hS diagMinusNormal_dvd_two z.1.1
    rw [z.2] at hk
    unfold planeSeamGauge
    split_ifs with hc
    · exact absurd hc (by omega)
    · rfl
  have hhigh : ∀ z : keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (2 * 0 - 1),
      planeSeamGauge hS (H' - 1) (z.1.1.1 + v') = -1 := fun z ↦ by
    have hk := two_mul_planeHeight_of_chamberKey hS diagMinusNormal_dvd_two z.1.1
    rw [z.2] at hk
    unfold planeSeamGauge
    split_ifs with hc
    · rfl
    · exfalso
      apply hc
      rw [map_add, hv', map_zsmul, planeHeight_normal diagMinusNormal_dvd_two hS, smul_eq_mul]
      omega
  have hP : (fockParity : Matrix (Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) _ ℂ) * (fockWeight (fun q : chainMode (planeHeight hS)
        diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦ (√‖slabCross (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
            fockParity) =
      fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
        (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
          (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) := by
    rw [← fockWeight_neg_one, fockWeight_mul, fockWeight_mul]
    congr 1
    funext q
    simp
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u' D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H' - 1))) fun c hc ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' c (mem_slabWindowCells_of_mem_heightWindow le_rfl hc), Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabFock_mul_gaugeLinkField_eq_mul_fockParity (normalGamma diagMinusNormal) w ρ M _ hH'
      hgap' _ (planeSeamGauge_eq_one_or hS _) hlow hhigh 1 1
      (map_one _).symm]
  simp only [Matrix.mul_assoc, hP]
  have key := symSlabFock_diagMinus hS hfin r w ρ M hr hv hv' hH hgap hH' hgap' hoH hHo τ' u τ'
    hτ' hu (fun _ _ ↦ rfl) D 1 1 (slabReflectIns_one ..).symm
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at key
  exact key

end MinusFock


/-! ### The reflection rule of the two-class chain along `ℓ₋` -/

section MinusRule

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)]
  {T : Type*} [AddCommGroup T] (π : PlaneCylinder S →+ T) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin 3) 1 → Circle)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {ε b : ℤ} {s : Fin (0 + 2 + 1) → PlaneCylinder S}

/-- **The symmetric slab transfer matrices of the two slabs of a two-class chain along `ℓ₋` are
adjoint** ([LP1] `eq:slab-matrix-adjoint`, the closing parity on the second slab): for steps
`s₁ - s₀ = b m`, `s₂ - s₁ = (b + ε) m` (`b ≥ 2`, `ε ≥ 0`) and the levels at the offsets `0`, `ε`,
`0`, the background `τ'` on the window of the first slab and `τ' · dg` on that of the second (`g`
the seam gauge from the height `2b + 2ε - 1` on), `τ'` invariant under the reflection in the plane
`b + ε`. -/
theorem chainSymFock_diagMinusChain_one (hr : r ≠ 0) (hε : 0 ≤ ε) (hb : 2 ≤ b)
    (hs1 : s 1 - s 0 = b • planeCylinderHom S diagMinusNormal)
    (hs2 : s 2 - s 1 = (b + ε) • planeCylinderHom S diagMinusNormal)
    (hgap : ∀ l : Fin (0 + 2), planeHeight hS (s l.castSucc) +
      twoClassOfs ε (twoClass l.castSucc) + 2 <
        planeHeight hS (s l.succ) + twoClassOfs ε (twoClass l.succ))
    (hoH : twoClassOfs ε (twoClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      twoClassOfs ε (twoClass 2)) = 2 * (b + ε))
    (hHo : chainHeight (h := planeHeight hS) s 0 + twoClassOfs ε (twoClass 1) +
      twoClassOfs ε (twoClass 1) = 2 * (b + ε))
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + ε) 1, readLinkField π (s 0) τ c = τ' c)
    (hu' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ c =
        (τ' * gaugeLinkField (planeCylinderHom S)
          (planeSeamGauge hS (chainHeight (h := planeHeight hS) s 1 + 0 - 1))) c)
    (D : ChainSlabVar (planeCylinderHom S) (twoClassOfs ε) hfin 0 s twoClass 1) :
    chainSymFock (planeHeight hS) diagMinusNormal (planeCylinderHom S) π hfin 0 r
        (normalGamma diagMinusNormal) w ρ M τ (planeRoot hS w ρ M (twoClassOfs ε))
        (planeSign hS w ρ M (twoClassOfs ε)) (q := twoClass) rfl hgap 1 D 1 =
      (chainSymFock (planeHeight hS) diagMinusNormal (planeCylinderHom S) π hfin 0 r
        (normalGamma diagMinusNormal) w ρ M τ (planeRoot hS w ρ M (twoClassOfs ε))
        (planeSign hS w ρ M (twoClassOfs ε)) (q := twoClass) rfl hgap 0
        (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D) 1)ᴴ := by
  unfold chainSymFock
  rw [conjTranspose_sigmaBlock]
  refine congrArg (Matrix.sigmaBlock _ _) ?_
  have h1 : (1 : Fin (0 + 2)) = Fin.last (0 + 1) := rfl
  have h0 : ¬(0 : Fin (0 + 2)) = Fin.last (0 + 1) := by decide
  rw [ite_eq_left h1, ite_eq_right h0, Matrix.mul_one]
  exact symSlabFock_diagMinus_mul_fockParity hS hfin r w ρ M hr hε hb hs1 hs2 rfl
    (lt_chainHeight_add_of_gap (twoClassOfs ε) hgap 0)
    (chainHeight_add_eq (twoClassOfs ε) (q := twoClass) rfl 1)
    (lt_chainHeight_add_of_gap (twoClassOfs ε) hgap 1) hoH hHo τ' _ _ hτ' hu hu' D

/-- **The reflection rule of the slab operators of a two-class chain along `ℓ₋`** ([LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`, the case of the two slabs of a chain along `e₁ - e₂`
with steps `b m`, `(b + ε) m` and the levels at the offsets `0`, `ε`; the instance of
`transferOp_dualKernel_one_eq_adjoint`): the slab operator of the second slab on the dual mirror
spaces, with the reflected insertion, is the adjoint of that of the first, for the background
`τ'` on the window of the first slab and `τ' · dg` on that of the second (`g` the seam gauge from
the height `2b + 2ε - 1` on), `τ'` invariant under the reflection in the plane `b + ε`, and
insertions dominated by the slab Gaussian. -/
theorem transferOp_dualKernel_diagMinusChain_one (hr : 0 < r) (hε : 0 ≤ ε) (hb : 2 ≤ b)
    (hs1 : s 1 - s 0 = b • planeCylinderHom S diagMinusNormal)
    (hs2 : s 2 - s 1 = (b + ε) • planeCylinderHom S diagMinusNormal)
    (hgap : ∀ l : Fin (0 + 2), planeHeight hS (s l.castSucc) +
      twoClassOfs ε (twoClass l.castSucc) + 2 <
        planeHeight hS (s l.succ) + twoClassOfs ε (twoClass l.succ))
    (hoH : twoClassOfs ε (twoClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      twoClassOfs ε (twoClass 2)) = 2 * (b + ε))
    (hHo : chainHeight (h := planeHeight hS) s 0 + twoClassOfs ε (twoClass 1) +
      twoClassOfs ε (twoClass 1) = 2 * (b + ε))
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + ε) 1, readLinkField π (s 0) τ c = τ' c)
    (hu' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ c =
        (τ' * gaugeLinkField (planeCylinderHom S)
          (planeSeamGauge hS (chainHeight (h := planeHeight hS) s 1 + 0 - 1))) c)
    {Y : (l : Fin (0 + 2)) →
      ChainSlabVar (planeCylinderHom S) (twoClassOfs ε) hfin 0 s twoClass l → ℝ}
    (hYm : ∀ l, Measurable (Y l))
    (hY : ∀ D, Y 1 D = Y 0 (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY0 : ∀ D, |Y 0 D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (s 1 - s 0) ε D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) ε D)
    [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))] :
    transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
        (boxReal r 0) Measure.count (twoClassOfs ε (twoClass (Fin.castSucc 1)))
        (chainHeight (h := planeHeight hS) s 1 + twoClassOfs ε (twoClass (Fin.succ 1))))
      (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε)))
      (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs ε))
        (twoClass (Fin.castSucc 1)) (twoClass (finRotate (0 + 2) 1).castSucc)
        (dualKernel (planeHeight hS) diagMinusNormal (planeCylinderHom S) π hfin r
          (twoClassOfs ε) (normalGamma diagMinusNormal) w ρ M τ
          (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
          (q := twoClass) rfl hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 1)) =
      ContinuousLinearMap.adjoint (transferOp (interiorMeasure
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (twoClassOfs ε (twoClass (Fin.castSucc 0)))
          (chainHeight (h := planeHeight hS) s 0 + twoClassOfs ε (twoClass (Fin.succ 0))))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε)))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs ε))
          (twoClass (Fin.castSucc 0)) (twoClass (finRotate (0 + 2) 0).castSucc)
          (dualKernel (planeHeight hS) diagMinusNormal (planeCylinderHom S) π hfin r
            (twoClassOfs ε) (normalGamma diagMinusNormal) w ρ M τ
            (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
            (q := twoClass) rfl hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 0))) :=
  transferOp_dualKernel_one_eq_adjoint (planeCylinderHom S) π hfin r (twoClassOfs ε)
    (normalGamma diagMinusNormal) w ρ M τ (planeRoot hS w ρ M (twoClassOfs ε))
    (planeSign hS w ρ M (twoClassOfs ε)) (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo rfl hgap hr
    (fun k c hc ↦ cellMap_diagMinusChain_of_mem_collarCells hS hs2 k c hc)
    (fun k c hc ↦ cellMap_diagMinusChain_cellTranslate_of_mem_collarCells hS hs1 k c hc)
    (collarCells_zero_three_diagMinus hS 0) (collarCells_zero_three_diagMinus hS ε)
    (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (fun D ↦ chainSymFock_algebraMap_eq_conjTranspose (hY D)
      (chainSymFock_diagMinusChain_one hS hfin π r w ρ M τ hr.ne' hε hb hs1 hs2 hgap hoH hHo τ'
        hτ' hu hu' D))
    (fun c D η ↦ upperGram_eq_lowerGram_diagMinusChain hS r hs1 hoH hHo c D η)
    (fun c D η ↦ lowerGram_eq_upperGram_diagMinusChain hS r hs2 rfl hoH hHo c D η)
    (fun l S ↦ ExteriorAlgebra.measurable_repr_algebraMap
      (Complex.measurable_ofReal.comp (hYm l)) S) hκ hCY
    (fun D S ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY0 D) S)

end MinusRule


/-! ### The sheared closing slab of a two-class chain along `ℓ₋` -/

section MinusShear

open scoped ComplexConjugate

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **The sheared closing slab of a two-class chain along `ℓ₋`**: the slab from the level `ε` to
the level `0` along `v'' = (b + ε) m + d` (`d` of height `0`) in the background `τ' · dG` on its
window (`G = ±1`, `G = 1` up to the height `ε + 1`), with the closing parity, has the entries of
the adjoint of the symmetric slab Fock matrix of the first slab (`v = b m`, background `τ'`) at the
reflected variables in the plane `b + ε`, the upper modes translated by `d`, with the mode signs
and the weights `-G` of the upper modes (`AffineSignedPerm.symSlabFock_shear_apply` from
`symSlabFock_diagMinus`). -/
theorem symSlabFock_diagMinus_shear_apply (hr : r ≠ 0) {ε b : ℤ} {d : PlaneCylinder S}
    (hd : planeHeight hS d = 0) {v v'' : PlaneCylinder S}
    (hv : v = b • planeCylinderHom S diagMinusNormal)
    (hv'' : v'' = (b + ε) • planeCylinderHom S diagMinusNormal + d)
    {H H' : ℤ} (hH : H = planeHeight hS v + ε) (hgap : 0 < H) (hH' : H' = planeHeight hS v'' + 0)
    (hgap' : ε < H') (hoH : 0 + H' = 2 * (b + ε)) (hHo : H + ε = 2 * (b + ε))
    (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u c = τ' c)
    {G : PlaneCylinder S → Circle} (hG : ∀ x, G x = 1 ∨ G x = -1)
    (hlow : ∀ x, planeHeight hS x ≤ ε + 1 → G x = 1)
    (hu' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε H' 1,
      u' c = (τ' * gaugeLinkField (planeCylinderHom S) G) c)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 ε H')
    (K : Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2))
    (K' : Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) :
    (fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2 ↦
          -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
          diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u' D) ε H') 1 v'' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
            (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) * fockParity :
        Matrix (Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2))
          (Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) ℂ)
        K K' =
      ((relabelSign ℂ (chainModeTranslate (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) hd 0)
          K' : ℤ) : ℂ) * (∏ q ∈ K', -((G ((ofLex (ofLex q).1).1.1.1.1 + v'') : Circle) : ℂ)) *
        conj ((fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ
            Fin 2 ↦ -normalSign diagMinusNormal (ofLex (ofLex q).1).2.1.2 *
              (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
                (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
          slabFock (planeHeight hS) diagMinusNormal (slabBlockMatrix (planeHeight hS)
            diagMinusNormal (planeCylinderHom S) (normalGamma diagMinusNormal) w ρ M
              (slabLinkField (planeCylinderHom S) hfin 0 r u
                (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                  (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D)) 0 H) 1
            v hH hgap *
          fockWeight (fun q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ
            Fin 2 ↦ (√‖slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
              (normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) :
          Matrix (Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2))
            (Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) ε ×ₗ Fin 2)) ℂ)
          (K'.map (modeRelabel (chainModeTranslate (planeHeight hS) diagMinusNormal
            (Fin 2 ⊕ Fin 2) hd 0)).toEmbedding) K) := by
  subst hv''
  have hHv : H' = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + 0 := by
    rw [hH', map_add, hd, add_zero]
  have hlow' : ∀ z : keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (2 * ε + 1),
      G z.1.1.1 = 1 := fun z ↦ hlow _ (by
        have hk := two_mul_planeHeight_of_chamberKey hS diagMinusNormal_dvd_two z.1.1
        rw [z.2] at hk
        omega)
  rw [slabBlockMatrix_congr (normalGamma diagMinusNormal) w ρ M diagMinusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u' D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D *
      gaugeLinkField (planeCylinderHom S) G) fun c hc ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' c (mem_slabWindowCells_of_mem_heightWindow le_rfl hc), Pi.mul_apply]
      exact mul_right_comm _ _ _]
  exact symSlabFock_shear_apply (normalGamma diagMinusNormal) w ρ M hd hH hgap hH' hHv hgap' _ _
    hG hlow' _ _ _ _
    (fun q ↦ by
      rw [slabCross_level_modeRelabel hd diagMinusNormal_dvd_two
        (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
        (signedPerm_planeRefl diagMinusNormal_dvd_two hS) ⟨0, map_zero _⟩
        (planeRefl_of_planeHeight_eq_zero diagMinusNormal_dvd_two hS)
        (spinMatrix_normalGamma diagMinusNormal) w ρ M (fun _ ↦ 1) 0 q])
    (symSlabFock_diagMinus hS hfin r w ρ M hr hv rfl hH hgap hHv hgap' hoH hHo τ' u τ' hτ' hu
      (fun _ _ ↦ rfl) D 1 1 (slabReflectIns_one ..).symm) K K'

end MinusShear

section MinusShearRule

open scoped ComplexConjugate

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)]
  {T : Type*} [AddCommGroup T] (π : PlaneCylinder S →+ T) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin 3) 1 → Circle)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {ε b : ℤ} {s : Fin (0 + 2 + 1) → PlaneCylinder S} {d : PlaneCylinder S}
  (hd : planeHeight hS d = 0)

include hd in
/-- **The twisted reflection rule of a two-class chain along `ℓ₋`** ([LP1]
`eq:slab-operator-rules`, the reflection in the plane `b + ε` composed with the translation by
`d`; the instance of `exists_transferOp_dualKernel_shear`): for steps `s₁ - s₀ = b m`,
`s₂ - s₁ = (b + ε) m + d` (`d` of height `0`) and the levels at the offsets `0`,
`ε`, `0`, the background `τ'` on the window of the first slab and `τ' · dG` on that of the second
(`G = ±1`, `G = 1` up to the height `ε + 1`), `τ'` invariant under the reflection, the slab
operator of the second slab on the dual mirror spaces is `U 𝔖₀⋆`, `𝔖₀` that of the first and
`U` unitary. The level `0` of `ℓ₋` cuts no link, so the charges of its Fock states are trivial and
its Gram variables are exchanged through the translation by `d` (`lowerGram_add_step`). -/
theorem exists_transferOp_dualKernel_diagMinusChain_shear (hr : 0 < r)
    (hs1 : s 1 - s 0 = b • planeCylinderHom S diagMinusNormal)
    (hs2 : s 2 - s 1 = (b + ε) • planeCylinderHom S diagMinusNormal + d)
    (hgap : ∀ l : Fin (0 + 2), planeHeight hS (s l.castSucc) +
      twoClassOfs ε (twoClass l.castSucc) + 2 <
        planeHeight hS (s l.succ) + twoClassOfs ε (twoClass l.succ))
    (hoH : twoClassOfs ε (twoClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      twoClassOfs ε (twoClass 2)) = 2 * (b + ε))
    (hHo : chainHeight (h := planeHeight hS) s 0 + twoClassOfs ε (twoClass 1) +
      twoClassOfs ε (twoClass 1) = 2 * (b + ε))
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + ε) 1, readLinkField π (s 0) τ c = τ' c)
    {G : PlaneCylinder S → Circle} (hG : ∀ x, G x = 1 ∨ G x = -1)
    (hlow : ∀ x, planeHeight hS x ≤ ε + 1 → G x = 1)
    (hu' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ c =
        (τ' * gaugeLinkField (planeCylinderHom S) G) c)
    {Y : (l : Fin (0 + 2)) →
      ChainSlabVar (planeCylinderHom S) (twoClassOfs ε) hfin 0 s twoClass l → ℝ}
    (hYm : ∀ l, Measurable (Y l))
    (hY : ∀ D, Y 1 D = Y 0 (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY0 : ∀ D, |Y 0 D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (s 1 - s 0) ε D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) ε D)
    [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))] :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
        (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
          (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
          (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
            (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))))),
      transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
          (boxReal r 0) Measure.count (twoClassOfs ε (twoClass (Fin.castSucc 1)))
          (chainHeight (h := planeHeight hS) s 1 + twoClassOfs ε (twoClass (Fin.succ 1))))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε)))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs ε))
          (twoClass (Fin.castSucc 1)) (twoClass (finRotate (0 + 2) 1).castSucc)
          (dualKernel (planeHeight hS) diagMinusNormal (planeCylinderHom S) π hfin r
            (twoClassOfs ε) (normalGamma diagMinusNormal) w ρ M τ
            (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
            (q := twoClass) rfl hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 1)) =
        U ∘L ContinuousLinearMap.adjoint (transferOp (interiorMeasure
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
            (twoClassOfs ε (twoClass (Fin.castSucc 0)))
            (chainHeight (h := planeHeight hS) s 0 + twoClassOfs ε (twoClass (Fin.succ 0))))
          (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε)))
          (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs ε))
            (twoClass (Fin.castSucc 0)) (twoClass (finRotate (0 + 2) 0).castSucc)
            (dualKernel (planeHeight hS) diagMinusNormal (planeCylinderHom S) π hfin r
              (twoClassOfs ε) (normalGamma diagMinusNormal) w ρ M τ
              (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
              (q := twoClass) rfl hgap (fun _ ↦ 1 / 4)
                (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 0))) := by
  have hgap0 := lt_chainHeight_add_of_gap (twoClassOfs ε) hgap 0
  have hE : IsEmpty (cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1) :=
    ⟨fun σ ↦ by
      have h := of_mem_cutCells_diagMinus hS σ.2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (Set.powersetCard.card_eq σ.1.dirs)
      have h0 := h.1
      have h1 := h.2.1
      rw [hi, Finset.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)⟩
  have hH' : chainHeight (h := planeHeight hS) s 1 + twoClassOfs ε (twoClass 2) =
      planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + 0 := by
    change planeHeight hS (s 2 - s 1) + 0 = _
    rw [hs2, map_add, hd, add_zero]
  refine exists_transferOp_dualKernel_shear (planeCylinderHom S) π hfin r (twoClassOfs ε) hd
    (normalGamma diagMinusNormal) w ρ M τ (planeRoot hS w ρ M (twoClassOfs ε))
    (planeSign hS w ρ M (twoClassOfs ε)) (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo rfl hgap hr hs2
    (fun k c hc ↦ cellMap_diagMinusChain_of_mem_collarCells hS rfl k c hc)
    (fun k c hc ↦ cellMap_diagMinusChain_cellTranslate_of_mem_collarCells hS hs1 k c hc)
    (collarCells_zero_three_diagMinus hS 0) (collarCells_zero_three_diagMinus hS ε)
    (fun c ↦ Equiv.finsetCongr (modeRelabel (chainModeTranslate (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) hd (twoClassOfs ε c))))
    (fun x ↦ ((relabelSign ℂ (chainModeTranslate (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
      hd (twoClassOfs ε x.1)) x.2 : ℤ) : ℂ) *
        ∏ q ∈ x.2, -((G ((ofLex (ofLex q).1).1.1.1.1 + (s 2 - s 1)) : Circle) : ℂ))
    (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (fun D K K' ↦ chainSymFock_algebraMap_apply_eq_mul_conj (hY D) ?_)
    (fun c D η ↦ upperGram_eq_lowerGram_diagMinusChain hS r hs1 hoH hHo c D η)
    (fun D K' η ↦ ?_) (fun x ↦ ?_) (fun l S ↦ ExteriorAlgebra.measurable_repr_algebraMap
      (Complex.measurable_ofReal.comp (hYm l)) S) hκ hCY
    (fun D S ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY0 D) S)
  · refine (Matrix.sigmaBlock_apply_mk (Φ := fun c : Fin 2 ↦ Finset (chainMode (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))
        (twoClass (Fin.castSucc 1)) (twoClass (finRotate (0 + 2) 1).castSucc) _ K
        K').trans ?_
    refine (symSlabFock_diagMinus_shear_apply hS hfin r w ρ M hr.ne' hd hs1 hs2 rfl hgap0
      (chainHeight_add_eq (twoClassOfs ε) (q := twoClass) rfl 1)
      (lt_chainHeight_add_of_gap (twoClassOfs ε) hgap 1) hoH hHo τ' _ _ hτ' hu hG hlow hu' D K
        K').trans ?_
    refine congrArg (fun z ↦ ((relabelSign ℂ (chainModeTranslate (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) hd 0) K' : ℤ) : ℂ) * (∏ q ∈ K', -((G ((ofLex (ofLex q).1).1.1.1.1 +
        (s 2 - s 1)) : Circle) : ℂ)) * conj z) ?_
    exact (congrFun (congrFun (Matrix.mul_one _) _) K).symm.trans
      (Matrix.sigmaBlock_apply_mk (Φ := fun c : Fin 2 ↦ Finset (chainMode (planeHeight hS)
        diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))
          (twoClass (Fin.castSucc 0)) (twoClass (finRotate (0 + 2) 0).castSucc) _ _
          K).symm
  · rw [hs2, lowerGram_add_step hd]
    refine (lowerGram_eq_upperGram_diagMinusChain hS r rfl hH' hoH hHo _ D _).trans ?_
    congr 1
    exact funext fun σ ↦ hE.elim σ
  · rw [norm_mul, norm_prod]
    rcases Int.units_eq_one_or (relabelSign ℂ (chainModeTranslate (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) hd (twoClassOfs ε x.1)) x.2) with h | h <;> simp [h]

end MinusShearRule

end AbelianGauge
