/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualChainReflection
public import GibbsMeasure.Model.AbelianGauge.AxisFold

/-!
# The reflection of a coordinate chain in a link plane

On the cylinder `ℤ³ / S` of a cross-section along `e₁` the heights are even, so the odd levels
are link planes. For odd `a = 2 t - 1` the chain of the two slabs `[0, a]` (from the site plane `0`
to the link plane `a`, step `(t - 1) e₁` and offsets `0`, `1`) and `[a, 2 a]` (from the link plane
to the site plane `2 a`, step `t e₁`) is folded by the reflection `x₁ ↦ t - x₁` of the cylinder
read between the base points of the two slabs (`axisSlabRefl t`, `h (θ x) = 2 t - h x`).

* **The cells of the levels** (`site_of_mem_cutCells_one`, `cutCells_zero_eq_empty`,
  `collarCells_zero_one_eq_empty`): the cells cut by the link level `1` start at the height `0`
  along `e₁`, no cell is cut by a site level, and no cell lies in a link level.
* **The reflection at the link level** (`cellMap_axisSlabRefl_of_mem_cutCells`,
  `cellSign_face_axisSlabRefl_of_mem_window`, `axisSlabRefl_add_single_zero`): the cut cells of
  the link level read from the lower slab are carried to those read from the upper slab with
  orientation `-1`, their faces in the window of the lower slab have orientation `1`, and the
  photon sites below the link plane, moved by `e₁`, go to the sites of the lower slab.
* **The slab Fock matrices** (`symSlabFock_axisLink`, `symSlabFock_axisLink_mul_fockParity`,
  `chainSymFock_axisLink_one`):
  with the background `τ'` on the window of the first slab and `τ' · dg` on that of the second
  (`g = -1` above the height `2 t`, the seam of the closing), the seam gauge moves the closing
  parity onto the upper site level, where it cancels, and the symmetric slab Fock matrix of the
  second slab is the adjoint of that of the first at the reflected variables
  (`AffineSignedPerm.symSlabFock_reflectLinkField_translate_link`).
* **The photon side** (`upperGram_eq_lowerGram_axisLink`, `lowerGram_eq_upperGram_zero`): the
  Gram vectors of the link level are exchanged (its cut cells are fixed with orientation `-1`),
  those of the site level are trivial (no cell is cut by it); the cells of the site level are
  carried to those of the closing site level, and the link level holds no cell.
* **The reflection rule** (`transferOp_dualKernel_axisLink_one`, [LP1] `eq:slab-operator-rules`
  across a link plane, the instance of `AbelianGauge.transferOp_dualKernel_one_eq_adjoint`): the
  slab operator of the second slab on the dual mirror spaces, with the reflected insertion, is the
  adjoint of that of the first.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-operator-rules`), §4.3 (`prop:slab-fold-holder`), §8 (the link planes of
  `D(a, 2a, c)` for odd `a`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra

namespace AbelianGauge

/-! ### The cells of the site and link levels -/

section LinkCells

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}

include hS in
/-- **The cells cut by the link level `1`** start at the height `0` and have the direction
`e₁`. -/
theorem site_of_mem_cutCells_one {n : ℕ} {c : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hc : c ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 n) :
    planeHeight hS c.site = 0 ∧ (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) := by
  have hc' := (mem_cutCells.1 hc).2
  rw [heightMin_plane_axis, heightMax_plane_axis] at hc'
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS c.site
  by_cases h0 : (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3))
  · simp only [h0, ↓reduceIte] at hc'
    exact ⟨by omega, h0⟩
  · simp only [h0, ↓reduceIte] at hc'
    omega

include hS in
/-- **No cell is cut by the site level `0`.** -/
theorem cutCells_zero_eq_empty (n : ℕ) :
    cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 n = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have hc' := (mem_cutCells.1 hc).2
  rw [heightMin_plane_axis, heightMax_plane_axis] at hc'
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS c.site
  split_ifs at hc' <;> omega

include hS in
/-- **No cell lies in the link level `1`**: the collar of half-width `0` of the level is empty. -/
theorem collarCells_zero_one_eq_empty (n : ℕ) :
    collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 n = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have hc' := (mem_collarCells hfin).1 hc
  have h1 := hc'.1
  have h2 := hc'.2
  rw [heightMin_plane_axis] at h1
  rw [heightMax_plane_axis] at h2
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS c.site
  split_ifs at h2 <;> omega

/-- **The orientation of the slab reflection** reverses exactly the cells along `e₁`. -/
theorem cellSign_axisSlabRefl (t : ℤ) {n : ℕ} (c : CubicalCell (PlaneCylinder S) (Fin 3) n) :
    cellSign (axisSlabRefl hS t) c =
      if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then -1 else 1 := by
  have hS0 := apply_zero_eq_zero_of_axisNormal hS
  change cellSign (planeRefl axisNormal_dvd_two hS) c = _
  rw [planeRefl_axisNormal_eq_axisSite hS (map_axisNeg_zero_eq hS0)]
  change orientation (R := ℤ) (LatticeReflection.axisSite (Γ := S) 0
      (map_axisNeg_zero_eq hS0)).dirs (LatticeReflection.axisSite (Γ := S) 0
        (map_axisNeg_zero_eq hS0)).sign (c.dirs : Finset (Fin 3)) = _
  rw [LatticeReflection.axisSite_orientation]

theorem axisStep_eq_add_single (t : ℤ) :
    axisStep (S := S) t = axisStep (t - 1) + planeCylinderHom S (Pi.single 0 1) := by
  rw [axisStep, axisStep, ← map_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

include hS in
/-- **The cut cells of the link level are exchanged by the reflection**: read from the lower
slab (translated by `(t - 1) e₁`) they go to themselves read from the upper slab, with
orientation `-1`. -/
theorem cellMap_axisSlabRefl_of_mem_cutCells (t : ℤ) {n : ℕ}
    {σ : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 n) :
    (axisSlabRefl hS t).cellMap (cellTranslate (axisStep (t - 1)) σ) = σ ∧
      cellSign (axisSlabRefl hS t) (cellTranslate (axisStep (t - 1)) σ) = -1 := by
  have hS0 := apply_zero_eq_zero_of_axisNormal hS
  obtain ⟨h0, hd⟩ := site_of_mem_cutCells_one hS hσ
  refine ⟨?_, ?_⟩
  · have hcm : (planeRefl axisNormal_dvd_two hS).cellMap (cellTranslate (axisStep (t - 1)) σ) =
        ⟨axisRefl 0 (map_axisNeg_zero_eq hS0) (σ.site + axisStep (t - 1)) -
          ((Pi.single 0 1 : Fin 3 → ℤ) : PlaneCylinder S), σ.dirs⟩ := by
      rw [planeRefl_axisNormal_eq_axisSite hS (map_axisNeg_zero_eq hS0)]
      change (LatticeReflection.axisSite (Γ := S) 0 (map_axisNeg_zero_eq hS0)).cellMap _ = _
      rw [LatticeReflection.axisSite_cellMap]
      simp only [cellTranslate_dirs, hd, ↓reduceIte, cellTranslate_site]
    rw [axisSlabRefl, LatticeReflection.translate_cellMap, hcm]
    refine CubicalCell.ext ?_ rfl
    have h1 := planeRefl_axisNormal_add_axis hS σ.site (t - 1)
    have h2 := planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS σ.site h0
    rw [planeRefl_axisNormal_eq_axisSite hS (map_axisNeg_zero_eq hS0)] at h1 h2
    change axisRefl 0 (map_axisNeg_zero_eq hS0) (σ.site + axisStep (t - 1)) -
        ((Pi.single 0 1 : Fin 3 → ℤ) : PlaneCylinder S) + axisStep t = σ.site
    change axisRefl 0 (map_axisNeg_zero_eq hS0) (σ.site + axisStep (t - 1)) =
      axisRefl 0 (map_axisNeg_zero_eq hS0) σ.site - axisStep (t - 1) at h1
    change axisRefl 0 (map_axisNeg_zero_eq hS0) σ.site = σ.site at h2
    rw [h1, h2, axisStep_eq_add_single t]
    change σ.site - axisStep (t - 1) - planeCylinderHom S (Pi.single 0 1) +
      (axisStep (t - 1) + planeCylinderHom S (Pi.single 0 1)) = σ.site
    abel
  · rw [cellSign_axisSlabRefl hS t, cellTranslate_dirs, ite_eq_left hd]

include hS in
/-- **The faces of a cut cell of the link level in the window of the lower slab** (from any lower
level `o`) lie in the plane below it: they have orientation `1`. -/
theorem cellSign_face_axisSlabRefl_of_mem_window (t : ℤ) {n : ℕ} {o : ℤ}
    {σ : CubicalCell (PlaneCylinder S) (Fin 3) (n + 1)}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (n + 1))
    (j : ((cellTranslate (axisStep (t - 1)) σ).dirs : Finset (Fin 3))) (b : Bool)
    (hw : (cellTranslate (axisStep (t - 1)) σ).face (fun i ↦ planeCylinderHom S (Pi.single i 1))
        j b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o
          (planeHeight hS (axisStep (S := S) (t - 1)) + 1) n) :
    cellSign (axisSlabRefl hS t) ((cellTranslate (axisStep (t - 1)) σ).face
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) j b) = 1 := by
  obtain ⟨h0, -⟩ := site_of_mem_cutCells_one hS hσ
  rw [cellSign_axisSlabRefl hS t, ite_eq_right]
  intro hd
  have hw' := ((mem_windowCells hfin).1 hw).2
  rw [heightMax_plane_axis, ite_eq_left hd, face_site, cellTranslate_site] at hw'
  have hj : planeHeight hS (planeCylinderHom S (Pi.single (j : Fin 3) 1)) ≥ 0 := by
    rw [planeHeight_single_axis]
    split_ifs <;> omega
  split_ifs at hw' <;> simp only [map_add, h0] at hw' <;> omega

include hS in
/-- **The photon sites below the link plane, moved by `e₁`**, are carried by the reflection to
the same sites moved by `(t - 1) e₁`: the hypothesis `hθl` of
`AffineSignedPerm.symSlabFock_reflectLinkField_translate_link`. -/
theorem axisSlabRefl_add_single_zero (t : ℤ) (x : PlaneCylinder S) (hx : planeHeight hS x = 0) :
    (axisSlabRefl hS t).toFun (x + planeCylinderHom S axisNormal) = x + axisStep (t - 1) := by
  have hn : planeCylinderHom S axisNormal = planeCylinderHom S ((1 : ℤ) • Pi.single 0 1) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [axisSlabRefl, LatticeReflection.translate_toFun, hn, planeRefl_axisNormal_add_axis hS x 1,
    planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS x hx, axisStep_eq_add_single t, one_smul]
  abel

end LinkCells

/-! ### The slab Fock matrices across the link plane -/

section LinkFock

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]

omit [DecidableEq (PlaneCylinder S)]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] in
/-- **The chamber sites of key `3` sit at photon sites of height `2`**: the heights of the
cylinder along `e₁` are even. -/
theorem planeHeight_eq_two_of_chamberKey {z : PlaneCylinder S × SignedPerm (Fin 3)}
    (hz : chamberKey (planeHeight hS) axisNormal z = 3) : planeHeight hS z.1 = 2 := by
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS z.1
  rcases leadSign_inv_smul_eq_one_or axisNormal_dvd_two z.2 with hs | hs <;>
    simp only [chamberKey, hs, hy] at hz <;> omega

/-- **[LP1] `eq:slab-matrix-adjoint` across the link plane of a coordinate chain**, in the
background `τ'` on both windows. -/
theorem symSlabFock_axisLink (hr : r ≠ 0) {t : ℤ} {v v' : PlaneCylinder S}
    (hv : v = axisStep (t - 1)) (hv' : v' = axisStep t) {H H' : ℤ}
    (hH : H = planeHeight hS v + 1) (hgap : 0 < H) (hH' : H' = planeHeight hS v' + 0)
    (hgap' : 1 < H') (hoH : 0 + H' = 2 * t) (hHo : H + 1 = 2 * t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1 H') :
    fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2 ↦
          -frameSign (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS) axisNormal
            (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 0 r τ' D)
          1 H') 1 v' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
            (fun _ ↦ 1) 0 q‖ : ℂ)) =
      (fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -frameSign (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS) axisNormal
            (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 0 r τ'
            (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
          0 H) 1 v hH hgap *
        fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
            (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  subst hv hv'
  rw [slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r τ' D)
    (u' := reflectLinkField (axisSlabRefl hS t) (slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D)))
      fun b hb ↦ slabLinkField_slabMirrorVar hS hfin r (planeHeight_axisSlabRefl hS) hr τ'
        hτ' hoH hHo D (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]
  refine symSlabFock_reflectLinkField_translate_link axisNormal_dvd_two
    (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
    (signedPerm_planeRefl axisNormal_dvd_two hS)
    (planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS) isHermitian_frameGamma
    frameGamma_mul_add spinMatrix_pauliFrame_axisNormal w ρ M
    pauli_two_diag_eq_one_or (v := axisStep (t - 1)) (fun x ↦ planeRefl_axisNormal_add_axis hS x t)
    (a' := 1) (H := H) (H' := H') (fun x ↦ ?_) (fun x hx ↦ axisSlabRefl_add_single_zero hS t x
      (by omega)) hH hgap hH' hgap' (by rw [hH, planeHeight_axisStep, planeHeight_axisStep]; ring)
    (slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
  obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS x
  omega

/-- **[LP1] `eq:slab-matrix-adjoint` across the link plane of a coordinate chain**: the slab from
the site level `0` to the link level `1` above `H = h v + 1` (`v = (t - 1) e₁`, background `τ'`
on its window) and the slab from the link level to the site level above `H' = h v'`
(`v' = t e₁`, background `τ' · dg` on its window, `g = -1` above the height `2 t`), reflected
into one another by `x ↦ θ x + t e₁`: with the closing parity on the second slab, its symmetric
slab Fock matrix `β 𝔑 α` (`α = √|c|`, `β = -j √|c|`) is the adjoint of that of the reflected
variables. -/
theorem symSlabFock_axisLink_mul_fockParity (hr : r ≠ 0) {t : ℤ} (ht : 2 ≤ t)
    {v v' : PlaneCylinder S} (hv : v = axisStep (t - 1)) (hv' : v' = axisStep t) {H H' : ℤ}
    (hH : H = planeHeight hS v + 1) (hgap : 0 < H) (hH' : H' = planeHeight hS v' + 0)
    (hgap' : 1 < H') (hoH : 0 + H' = 2 * t) (hHo : H + 1 = 2 * t)
    (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 H' 1,
      u' b = (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) b)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1 H') :
    fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2 ↦
          -frameSign (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS) axisNormal
            (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 0 r u' D)
          1 H') 1 v' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
            (fun _ ↦ 1) 0 q‖ : ℂ)) * fockParity =
      (fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -frameSign (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS) axisNormal
            (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 0 r u
            (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
          0 H) 1 v hH hgap *
        fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
            (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  subst hv hv'
  have hstep : planeHeight hS (axisStep (S := S) t) = 2 * t := planeHeight_axisStep hS t
  -- the seam gauge moves the closing parity onto the upper level
  have hlow : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * 1 + 1),
      planeSeamGauge hS (2 * t) z.1.1.1 = 1 := fun z ↦ by
    have h0 := planeHeight_eq_two_of_chamberKey hS (z := z.1.1) (by rw [z.2]; rfl)
    rw [planeSeamGauge, h0]
    simp only [show ¬2 * t ≤ 2 by omega, ↓reduceIte]
  have hhigh : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * 0 - 1),
      planeSeamGauge hS (2 * t) (z.1.1.1 + axisStep t) = -1 := fun z ↦ by
    have h0 := planeHeight_eq_zero_of_chamberKey hS (z := z.1.1) (Or.inr (by rw [z.2]; rfl))
    rw [planeSeamGauge, map_add, h0, hstep]
    simp only [show 2 * t ≤ 0 + 2 * t by omega, ↓reduceIte]
  have hP : (fockParity : Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      ×ₗ Fin 2)) _ ℂ) * (fockWeight (fun q : chainMode (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦ (√‖slabCross (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) * fockParity) =
      fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
        (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
          (fun _ ↦ 1) 0 q‖ : ℂ)) := by
    rw [← fockWeight_neg_one, fockWeight_mul, fockWeight_mul]
    congr 1
    funext q
    simp
  rw [slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u' D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb), Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabFock_mul_gaugeLinkField_eq_mul_fockParity frameGamma w ρ M (axisStep t) hH' hgap' _
      (planeSeamGauge_eq_one_or hS (2 * t)) hlow hhigh 1 1
      (map_one _).symm]
  simp only [Matrix.mul_assoc, hP]
  rw [slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u
      (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
      fun b hb ↦ by
        simp only [slabLinkField, slabLinkFieldOf,
          hu b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]]
  have key := symSlabFock_axisLink hS hfin r w ρ M hr rfl rfl hH hgap hH' hgap' hoH hHo τ'
    hτ' D
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at key
  exact key

end LinkFock

/-! ### The chain through a link plane -/

section LinkChain

open scoped ComplexConjugate

/-- **The classes of the levels of a chain of two slabs with two classes**: `0` the closing class,
`1` the class of the shared level (a chain from a site plane to a link plane and back along `e₁`,
a chain along `ℓ₋`). -/
abbrev twoClass : Fin (0 + 2 + 1) → Fin 2 := ![0, 1, 0]

/-- **The offsets `0` and `o` of the two classes** (`twoClass`): `o = 1` for the site and link
classes along `e₁`, `o = ε` along `ℓ₋`. -/
abbrev twoClassOfs (o : ℤ) : Fin 2 → ℤ := ![0, o]

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] {T : Type*} [AddCommGroup T] (π : PlaneCylinder S →+ T)
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin 3) 1 → Circle)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **The weights `√|c|` of the crossing modes of the classes**, `c` the crossing coefficients of
the level in the trivial field. -/
noncomputable abbrev axisLinkRoot (o : Fin 2)
    (q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 o) ×ₗ Fin 2) : ℂ :=
  (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ :
    ℂ)

/-- **The signed weights `-j_σ √|c|` of the crossing modes of the classes.** -/
noncomputable abbrev axisLinkSign (o : Fin 2)
    (q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 o) ×ₗ Fin 2) : ℂ :=
  -frameSign (ofLex (ofLex q).1).2.1.2 * axisLinkRoot hS w ρ M o q

/-- **The symmetric slab transfer matrices of the two slabs of a chain through a link plane are
adjoint** ([LP1] `eq:slab-matrix-adjoint` across a link level, the closing parity on the second
slab): for a chain site → link → site along `e₁` with steps `(t - 1) e₁` and `t e₁`, the background
`τ'` on the window of the first slab and `τ' · dg` on that of the second (`g = -1` above the
height `2 t`), `τ'` invariant under the reflection, the second symmetric slab transfer matrix is
the adjoint of the first at the reflected variables. -/
theorem chainSymFock_axisLink_one (hr : r ≠ 0) {t : ℤ} (ht : 2 ≤ t)
    {s : Fin (0 + 2 + 1) → PlaneCylinder S} (hs1 : s 1 - s 0 = axisStep (t - 1))
    (hs2 : s 2 - s 1 = axisStep t)
    (hgap : ∀ j : Fin (0 + 2), planeHeight hS (s j.castSucc) + twoClassOfs 1 (twoClass
      j.castSucc) + 2 < planeHeight hS (s j.succ) + twoClassOfs 1 (twoClass j.succ))
    (hoH : twoClassOfs 1 (twoClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      twoClassOfs 1 (twoClass 2)) = 2 * t)
    (hHo : chainHeight (h := planeHeight hS) s 0 + twoClassOfs 1 (twoClass 1) +
      twoClassOfs 1 (twoClass 1) = 2 * t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + 1) 1, readLinkField π (s 0) τ b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) b)
    (D : ChainSlabVar (planeCylinderHom S) (twoClassOfs 1) hfin 0 s twoClass 1) :
    chainSymFock (planeHeight hS) axisNormal (planeCylinderHom S) π hfin 0 r frameGamma w ρ M τ
        (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) (q := twoClass) rfl hgap 1 D 1 =
      (chainSymFock (planeHeight hS) axisNormal (planeCylinderHom S) π hfin 0 r frameGamma w ρ M τ
        (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) (q := twoClass) rfl hgap 0
        (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D) 1)ᴴ := by
  unfold chainSymFock
  rw [conjTranspose_sigmaBlock]
  refine congrArg (Matrix.sigmaBlock _ _) ?_
  have h1 : (1 : Fin (0 + 2)) = Fin.last (0 + 1) := rfl
  have h0 : ¬(0 : Fin (0 + 2)) = Fin.last (0 + 1) := by decide
  rw [ite_eq_left h1, ite_eq_right h0, Matrix.mul_one]
  have hgap0 := lt_chainHeight_add_of_gap (twoClassOfs 1) hgap 0
  exact symSlabFock_axisLink_mul_fockParity hS hfin r w ρ M hr ht hs1 hs2 rfl hgap0
    (chainHeight_add_eq (twoClassOfs 1) (q := twoClass) rfl 1)
    (lt_chainHeight_add_of_gap (twoClassOfs 1) hgap 1) hoH hHo τ' _ _ hτ' hu hu' D

end LinkChain

/-! ### The reflection rule of the dual slab operators -/

section LinkEntry

open scoped ComplexConjugate

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ)
  [DecidableEq (PlaneCylinder S)] {T : Type*} [AddCommGroup T] {t : ℤ}
  {s : Fin (0 + 2 + 1) → PlaneCylinder S}

/-- **The Gram vectors of the link level are exchanged by the reflection**: the Gram vector of
the second slab at its lower level is that of the reflected variables at the upper level of the
first slab, with the same charge (`upperGram_eq_lowerGram_slabMirrorVar`: the cut cells of the
link level are fixed with orientation `-1`). -/
theorem upperGram_eq_lowerGram_axisLink (hs1 : s 1 - s 0 = axisStep (t - 1))
    {H' : ℤ} (hoH : 0 + H' = 2 * t) (hHo : planeHeight hS (s 1 - s 0) + 1 + 1 = 2 * t)
    (c : cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 → ℤ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1 H')
    (η : GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1) :
    upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r c D η =
      lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r (s 1 - s 0) 1 c
        (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D) η :=
  upperGram_eq_lowerGram_slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
    hoH hHo (fun _ σ hσ ↦ by rw [hs1]; exact cellMap_axisSlabRefl_of_mem_cutCells hS t hσ)
    (fun σ hσ ↦ coboundary_reversalIndicator_eq_zero (axisSlabRefl hS t) fun j b hw ↦ by
      rw [hs1] at hw ⊢
      exact cellSign_face_axisSlabRefl_of_mem_window hS t hσ j b hw) c D η

/-- **The Gram vectors of a site level are trivial**: no cell is cut by the level, so the Gram
vector of the slab below it equals that of the slab above it, for any charges and Gram
variables. -/
theorem lowerGram_eq_upperGram_zero (v : PlaneCylinder S) {o H H' : ℤ}
    (c c' : cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 → ℤ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (D' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 0 H')
    (η η' : GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1) :
    lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r v 0 c D η =
      upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r c' D' η' := by
  have he : ∀ n, IsEmpty (cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 n) :=
    fun n ↦ Finset.isEmpty_coe_sort.2 (cutCells_zero_eq_empty hS n)
  unfold upperGram lowerGram
  congr 1 <;> funext σ <;> exact (he _).elim σ

variable (π : PlaneCylinder S →+ T) (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin 3) 1 → Circle)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **The reflection rule of the slab operators across a link plane** ([LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`, the case of the two slabs of a chain site → link →
site along `e₁`; the instance of `transferOp_dualKernel_one_eq_adjoint`): the slab operator of the
second slab on the dual mirror spaces, with the reflected insertion, is the adjoint of the slab
operator of the first, for the background `τ'` on the window of the first slab and `τ' · dg` on
that of the second and insertions dominated by the slab Gaussian. The cells of the site level are
carried to those of the closing site level and the link level holds no cell
(`cellMap_axisSlabRefl_of_mem_collarCells`, `collarCells_zero_one_eq_empty`), the symmetric slab
transfer matrices are adjoint (`chainSymFock_axisLink_one`), the Gram vectors of the link level are
exchanged (`upperGram_eq_lowerGram_axisLink`) and those of the site level are trivial
(`lowerGram_eq_upperGram_zero`). -/
theorem transferOp_dualKernel_axisLink_one (hr : 0 < r) (ht : 2 ≤ t)
    (hs1 : s 1 - s 0 = axisStep (t - 1)) (hs2 : s 2 - s 1 = axisStep t)
    (hgap : ∀ j : Fin (0 + 2), planeHeight hS (s j.castSucc) + twoClassOfs 1 (twoClass
      j.castSucc) + 2 < planeHeight hS (s j.succ) + twoClassOfs 1 (twoClass j.succ))
    (hoH : twoClassOfs 1 (twoClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      twoClassOfs 1 (twoClass 2)) = 2 * t)
    (hHo : chainHeight (h := planeHeight hS) s 0 + twoClassOfs 1 (twoClass 1) +
      twoClassOfs 1 (twoClass 1) = 2 * t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + 1) 1, readLinkField π (s 0) τ b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) b)
    {Y : (l : Fin (0 + 2)) → ChainSlabVar (planeCylinderHom S) (twoClassOfs 1) hfin 0 s
      twoClass l → ℝ} (hYm : ∀ l, Measurable (Y l))
    (hY : ∀ D, Y 1 D = Y 0 (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
      hoH hHo D))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY0 : ∀ D, |Y 0 D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (s 1 - s 0) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) 1 D)
    [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs 1 c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2))] :
    transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
        (boxReal r 0) Measure.count (twoClassOfs 1 (twoClass (Fin.castSucc 1)))
        (chainHeight (h := planeHeight hS) s 1 + twoClassOfs 1 (twoClass (Fin.succ 1))))
      (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1)))
      (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs 1))
        (twoClass (Fin.castSucc 1)) (twoClass (finRotate (0 + 2) 1).castSucc)
        (dualKernel (planeHeight hS) axisNormal (planeCylinderHom S) π hfin r (twoClassOfs 1)
          frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) (q := twoClass) rfl
          hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 1)) =
      ContinuousLinearMap.adjoint (transferOp (interiorMeasure
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (twoClassOfs 1 (twoClass (Fin.castSucc 0)))
          (chainHeight (h := planeHeight hS) s 0 + twoClassOfs 1 (twoClass (Fin.succ 0))))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1)))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs 1))
          (twoClass (Fin.castSucc 0)) (twoClass (finRotate (0 + 2) 0).castSucc)
          (dualKernel (planeHeight hS) axisNormal (planeCylinderHom S) π hfin r (twoClassOfs 1)
            frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) (q := twoClass)
            rfl hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 0))) := by
  have hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs 1 (twoClass 0)) k, (axisSlabRefl hS t).cellMap c =
        cellTranslate (s 2 - s 1) c ∧ cellSign (axisSlabRefl hS t) c = 1 := fun k c hc ↦ by
    rw [hs2]
    exact cellMap_axisSlabRefl_of_mem_collarCells hS hfin (mem_collarCells_one_of_zero hc)
  have hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs 1 (twoClass 1)) k, (axisSlabRefl hS t).cellMap
        (cellTranslate (s 1 - s 0) c) = c ∧ cellSign (axisSlabRefl hS t) c = 1 :=
    fun k c hc ↦ absurd hc (by
      rw [show twoClassOfs 1 (twoClass 1) = 1 from rfl, collarCells_zero_one_eq_empty hS]
      exact Finset.notMem_empty c)
  have hcube : collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 3 = ∅ :=
    Finset.eq_empty_of_forall_notMem fun c hc ↦ by
      have hc1 := mem_collarCells_one_of_zero hc
      rw [collarCells_three_eq_empty hS hfin] at hc1
      exact Finset.notMem_empty c hc1
  exact transferOp_dualKernel_one_eq_adjoint (planeCylinderHom S) π hfin r (twoClassOfs 1)
    frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) (axisSlabRefl hS t)
    (planeHeight_axisSlabRefl hS) hoH hHo rfl hgap hr hcol hcol' hcube
    (collarCells_zero_one_eq_empty hS 3) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (fun D ↦ chainSymFock_algebraMap_eq_conjTranspose (hY D)
      (chainSymFock_axisLink_one hS hfin π r w ρ M τ hr.ne' ht hs1 hs2 hgap hoH hHo τ' hτ' hu hu'
        D))
    (fun c D η ↦ upperGram_eq_lowerGram_axisLink hS hfin r hs1 hoH hHo c D η)
    (fun c D η ↦ lowerGram_eq_upperGram_zero hS hfin r (s 2 - s 1) c c D _ η η)
    (fun l S ↦ ExteriorAlgebra.measurable_repr_algebraMap
      (Complex.measurable_ofReal.comp (hYm l)) S) hκ hCY
    (fun D S ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY0 D) S)

end LinkEntry

end AbelianGauge
