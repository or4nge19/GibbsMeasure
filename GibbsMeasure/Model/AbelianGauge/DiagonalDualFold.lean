/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.PlaneReflection
public import GibbsMeasure.Model.AbelianGauge.DualChainReflection
public import GibbsMeasure.Model.AbelianGauge.PlaneChainFold
public import GibbsMeasure.Model.AbelianGauge.PlaneChain
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Orientation

/-!
# The reflection of a diagonal chain in a diagonal mirror

On the cylinder `ℤ³ ⧸ S` of a cross-section along the diagonal normal `m = e₁ + e₂` (the mirror
family `ℓ₊`, `h = x₁ + x₂`) every level is a diagonal mirror through sites: no link is cut by it,
and its cut cells are the plaquettes and cubes in the directions `e₁, e₂`.

* **The cells of a level** (`planeHeight_single_diagPlus`, `heightMin_diagPlus`,
  `heightMax_diagPlus`, `of_mem_cutCells_diagPlus`): a cell cut by the level `o` contains the
  directions `e₁`, `e₂` and starts at the height `o - 1`.
* **The reflection in `ℓ₊`** (`planeRefl_diagPlus_dirs_sign`): it exchanges `e₁` and `e₂` with the
  sign `-1` and fixes `e₃`; it carries a cell cut by the level `o` to its translate by `-o m` with
  orientation `-1` (`cellMap_planeRefl_diagPlus_of_mem_cutCells`), and by the reflection in the
  plane `a` to its translate by `(a - o) m` (`cellMap_planeSlabRefl_diagPlus_of_mem_cutCells`).
* **The reversal indicator is closed at the cut plaquettes**
  (`coboundary_reversalIndicator_diagPlus`): the two lower faces of a cut plaquette are reversed
  and enter its coboundary with opposite signs, the hypothesis of
  `CubicalCochain.cutLower_slabMirrorVar_fst` at an `ℓ₊` level.
* **The photon side of a slab of step** `v = j m` (`s₁ - s₀ = s₂ - s₁ = j m` in a chain;
  `collarCells_zero_three_diagPlus`,
  `cellMap_diagPlusChain_of_mem_collarCells`, `cellMap_diagPlusChain_of_mem_cutCells`,
  `upperGram_eq_lowerGram_diagPlusChain`, `lowerGram_eq_upperGram_diagPlusChain`): the reflection
  in the plane `j` exchanges the cells and the Gram vectors of the two levels.
* **The spin frame of a normal** (`normalFrame`, `normalGamma`, `spinMatrix_normalGamma`,
  `photonFermionWeight_normalFrame`): the Pauli triple in the eigenframe of `σ · m̂`, in which the
  doubled spin matrix of the normal is `diag(± 1)`, with the same photon–fermion weight.
* **The fermion side** (`symSlabFock_diagPlus`, with an insertion and its reflection
  `slabReflectIns` in the plane `j`; `planeSeamGauge`, `symSlabFock_diagPlus_mul_fockParity`,
  `chainSymFock_diagPlusChain_one`): the crossing sites of the upper level of a slab of height `H`
  sit at the heights `H - 1`, `H`, so the seam gauge from `H - 1` on moves the closing parity onto
  them, where it cancels; the symmetric slab transfer matrices of the two slabs are adjoint.
* **The reflection rule** (`transferOp_dualKernel_diagPlusChain_one`, [LP1]
  `eq:slab-operator-rules` across an `ℓ₊` mirror): the instance of
  `transferOp_dualKernel_one_eq_adjoint`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `eq:slab-three-untwistings` (the operation `D'(n/2, n, n) → D(n/2, n, n)` along `ℓ₊`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

variable {S : AddSubgroup (Fin 3 → ℤ)}

/-! ### The cells of a cylinder along `ℓ₊` -/

section Plus

variable (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)

theorem diagPlusNormal_dotProduct_self : diagPlusNormal ⬝ᵥ diagPlusNormal = 2 := by
  rw [diagPlusNormal_dotProduct]
  rfl

theorem planeHeight_single_diagPlus (i : Fin 3) :
    planeHeight hS (planeCylinderHom S (Pi.single i 1)) = if i = 2 then 0 else 1 := by
  rw [planeHeight_planeCylinderHom, diagPlusNormal_dotProduct_self, dotProduct_single, mul_one]
  fin_cases i <;> rfl

theorem heightMin_diagPlus {n : ℕ} (c : CubicalCell (PlaneCylinder S) (Fin 3) n) :
    c.heightMin (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site := by
  rw [CubicalCell.heightMin]
  simp only [planeHeight_single_diagPlus hS]
  rw [Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp, add_zero]

theorem heightMax_diagPlus {n : ℕ} (c : CubicalCell (PlaneCylinder S) (Fin 3) n) :
    c.heightMax (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site + ((if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) +
        if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) := by
  rw [CubicalCell.heightMax]
  simp only [planeHeight_single_diagPlus hS]
  congr 1
  have hm : ∀ x : Fin 3, max 0 (if x = 2 then (0 : ℤ) else 1) =
      (if x = 0 then 1 else 0) + if x = 1 then 1 else 0 := fun x ↦ by
    fin_cases x <;> rfl
  simp only [hm, Finset.sum_add_distrib, Finset.sum_ite_eq']

/-- **The cells cut by a level `o` of `ℓ₊`** lie in the directions `e₁`, `e₂` and start at the
height `o - 1`. -/
theorem of_mem_cutCells_diagPlus {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {o : ℤ}
    {n : ℕ} {σ : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o n) :
    (0 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) ∧ (1 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) ∧
      planeHeight hS σ.site = o - 1 := by
  obtain ⟨-, h1, h2⟩ := mem_cutCells.1 hσ
  rw [heightMin_diagPlus] at h1
  rw [heightMax_diagPlus] at h2
  by_cases h0 : (0 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) <;>
    by_cases h1' : (1 : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) <;>
    simp only [h0, h1', ↓reduceIte] at h2
  · exact ⟨h0, h1', by omega⟩
  all_goals omega

/-- **The reflection in `ℓ₊` exchanges `e₁` and `e₂` with the sign `-1`** and fixes `e₃`. -/
theorem planeRefl_diagPlus_dirs_sign (i : Fin 3) :
    (planeRefl diagPlusNormal_dvd_two hS).dirs i = Equiv.swap 0 1 i ∧
      (planeRefl diagPlusNormal_dvd_two hS).sign i = if i = 2 then 1 else -1 := by
  refine LatticeReflection.dirs_sign_of_signedPerm_smul_single _ ?_
  rw [signedPerm_planeRefl, SignedPerm.reflection_smul (R := ℤ)]
  funext k
  fin_cases i <;> fin_cases k <;> rfl

theorem planeCylinderHom_diagPlusNormal :
    planeCylinderHom S diagPlusNormal =
      planeCylinderHom S (Pi.single 0 1) + planeCylinderHom S (Pi.single 1 1) := by
  rw [← map_add]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem planeRefl_diagPlus_dirs :
    (planeRefl diagPlusNormal_dvd_two hS).dirs = Equiv.swap 0 1 :=
  Equiv.ext fun i ↦ (planeRefl_diagPlus_dirs_sign hS i).1

theorem planeRefl_diagPlus_sign :
    (planeRefl diagPlusNormal_dvd_two hS).sign = fun i ↦ if i = 2 then 1 else -1 :=
  funext fun i ↦ (planeRefl_diagPlus_dirs_sign hS i).2

/-- **The orientation of the reflection in `ℓ₊`**: `-1` on the cells with both directions `e₁`,
`e₂`. -/
theorem cellSign_planeRefl_diagPlus_of_mem {n : ℕ} {c : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (h0 : (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3))) (h1 : (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3))) :
    cellSign (planeRefl diagPlusNormal_dvd_two hS) c = -1 := by
  change orientation (R := ℤ) (planeRefl diagPlusNormal_dvd_two hS).dirs
    (planeRefl diagPlusNormal_dvd_two hS).sign (c.dirs : Finset (Fin 3)) = -1
  rw [orientation_eq_prod_mul, planeRefl_diagPlus_dirs, orientation_swap_of_mem (by decide) h0 h1,
    planeRefl_diagPlus_sign]
  rw [← Finset.prod_ite_mem_eq, Fin.prod_univ_three]
  by_cases h2 : (2 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) <;> simp [h0, h1, h2]

/-- **The cells cut by a level `o` of `ℓ₊` are carried by the reflection in the plane `0` to their
translates by `-o m`, with orientation `-1`.** -/
theorem cellMap_planeRefl_diagPlus_of_mem_cutCells
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {o : ℤ} {n : ℕ}
    {σ : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o n) :
    (planeRefl diagPlusNormal_dvd_two hS).cellMap σ =
        cellTranslate (-(o • planeCylinderHom S diagPlusNormal)) σ ∧
      cellSign (planeRefl diagPlusNormal_dvd_two hS) σ = -1 := by
  obtain ⟨h0, h1, hs⟩ := of_mem_cutCells_diagPlus hS hσ
  refine ⟨CubicalCell.ext ?_ (Subtype.ext (Finset.ext fun i ↦ ?_)),
    cellSign_planeRefl_diagPlus_of_mem hS h0 h1⟩
  · have hf : ((σ.dirs : Finset (Fin 3)).filter fun i ↦
        (planeRefl diagPlusNormal_dvd_two hS).sign i = -1) = {0, 1} := by
      ext i
      rw [Finset.mem_filter, planeRefl_diagPlus_sign]
      fin_cases i <;> simp [h0, h1]
    rw [LatticeReflection.cellMap_site, hf, Finset.sum_pair (by decide), planeRefl_diagPlus_dirs,
      planeRefl_toFun_eq_sub, hs, cellTranslate_site, planeCylinderHom_diagPlusNormal]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, sub_smul, one_smul, smul_add]
    rw [zsmul_add]
    abel
  · rw [LatticeReflection.coe_cellMap_dirs, Finset.mem_map_equiv, LatticeReflection.dirs_symm_apply,
      planeRefl_diagPlus_dirs, cellTranslate_dirs]
    fin_cases i <;> simp [h0, h1, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide)]

/-- **The cells cut by a level `o` of `ℓ₊` under the reflection in the plane `a`**: carried to
their translates by `(a - o) m`, with orientation `-1`. -/
theorem cellMap_planeSlabRefl_diagPlus_of_mem_cutCells
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} (a : ℤ) {o : ℤ} {n : ℕ}
    {σ : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o n) :
    (planeSlabRefl diagPlusNormal_dvd_two hS a).cellMap σ =
        cellTranslate ((a - o) • planeCylinderHom S diagPlusNormal) σ ∧
      cellSign (planeSlabRefl diagPlusNormal_dvd_two hS a) σ = -1 :=
  ⟨cellMap_planeSlabRefl_of_cellMap_planeRefl diagPlusNormal_dvd_two hS a
    (cellMap_planeRefl_diagPlus_of_mem_cutCells hS hσ).1,
    (cellMap_planeRefl_diagPlus_of_mem_cutCells hS hσ).2⟩

/-- **The reversal indicator of a window below a level of `ℓ₊` is closed at its cut plaquettes**:
a cut plaquette `v + σ` has its two lower faces (along `e₁` and `e₂` at its lowest site, both
reversed) in the window and its two upper faces outside, and these enter its coboundary with
opposite signs. -/
theorem coboundary_reversalIndicator_diagPlus {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    (a : ℤ) {v : PlaneCylinder S} {o o' : ℤ} (hlow : o < planeHeight hS v + o')
    {σ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1)}
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin o' (1 + 1)) :
    coboundary (fun i ↦ planeCylinderHom S (Pi.single i 1)) 1
      (reversalIndicator hfin (planeSlabRefl diagPlusNormal_dvd_two hS a) 0 o
        (planeHeight hS v + o') 1) (cellTranslate v σ) = 0 := by
  obtain ⟨h0, h1, hs⟩ := of_mem_cutCells_diagPlus hS hσ
  have hd : (σ.dirs : Finset (Fin 3)) = {0, 1} := by
    refine (Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    · rw [Set.powersetCard.card_eq]
      decide
  have hsite : planeHeight hS (cellTranslate v σ).site = planeHeight hS v + o' - 1 := by
    rw [cellTranslate_site, map_add, hs]
    ring
  have hval : ∀ j : ((cellTranslate v σ).dirs : Finset (Fin 3)),
      reversalIndicator hfin (planeSlabRefl diagPlusNormal_dvd_two hS a) 0 o
          (planeHeight hS v + o') 1
          ((cellTranslate v σ).face (fun i ↦ planeCylinderHom S (Pi.single i 1)) j true) = 0 ∧
        reversalIndicator hfin (planeSlabRefl diagPlusNormal_dvd_two hS a) 0 o
          (planeHeight hS v + o') 1
          ((cellTranslate v σ).face (fun i ↦ planeCylinderHom S (Pi.single i 1)) j false) = 1 := by
    intro j
    have hj : (j : Fin 3) = 0 ∨ (j : Fin 3) = 1 := by
      have hjm : (j : Fin 3) ∈ (σ.dirs : Finset (Fin 3)) := j.2
      rw [hd] at hjm
      simpa using hjm
    have key : ∀ j₀ : Fin 3, j₀ = 0 ∨ j₀ = 1 →
        (σ.dirs : Finset (Fin 3)).erase j₀ = if j₀ = 0 then {1} else {0} := by
      intro j₀ hj₀
      rw [hd]
      rcases hj₀ with rfl | rfl <;> decide
    have hdirs : ∀ b, (((cellTranslate v σ).face (fun i ↦ planeCylinderHom S (Pi.single i 1)) j
        b).dirs : Finset (Fin 3)) = if (j : Fin 3) = 0 then {1} else {0} := fun b ↦ by
      rw [face_dirs]
      exact key _ hj
    have hstep : planeHeight hS (planeCylinderHom S (Pi.single (j : Fin 3) 1)) = 1 := by
      rw [planeHeight_single_diagPlus]
      rcases hj with hj | hj <;> rw [hj] <;> rfl
    refine ⟨?_, ?_⟩
    · simp only [reversalIndicator]
      split_ifs with hw
      · exfalso
        have hw' := ((mem_windowCells hfin).1 hw.1).2
        rw [heightMax_diagPlus, hdirs, face_site] at hw'
        simp only [↓reduceIte, map_add, hsite, hstep] at hw'
        rcases hj with hj | hj <;> simp [hj] at hw'
      · rfl
    · simp only [reversalIndicator]
      split_ifs with hw
      · rfl
      · exfalso
        refine hw ⟨(mem_windowCells hfin).2 ⟨?_, ?_⟩, ?_⟩
        · rw [heightMin_diagPlus, face_site]
          simp only [Bool.false_eq_true, ↓reduceIte, hsite]
          omega
        · rw [heightMax_diagPlus, hdirs, face_site]
          simp only [Bool.false_eq_true, ↓reduceIte, hsite]
          rcases hj with hj | hj <;> simp [hj]
        · change orientation (R := ℤ) (planeRefl diagPlusNormal_dvd_two hS).dirs
            (planeRefl diagPlusNormal_dvd_two hS).sign _ = -1
          rw [hdirs]
          rcases hj with hj | hj
          · rw [hj, show (if (0 : Fin 3) = 0 then ({1} : Finset (Fin 3)) else {0}) = {1} from rfl,
              AffineSignedPerm.orientation_singleton, planeRefl_diagPlus_sign]
            decide
          · rw [hj, show (if (1 : Fin 3) = 0 then ({1} : Finset (Fin 3)) else {0}) = {0} from rfl,
              AffineSignedPerm.orientation_singleton, planeRefl_diagPlus_sign]
            decide
  rw [coboundary_eq_sum_faces]
  simp only [fun j ↦ (hval j).1, fun j ↦ (hval j).2, zero_sub, mul_neg, mul_one]
  rw [Finset.sum_coe_sort (s := ((cellTranslate v σ).dirs : Finset (Fin 3)))
    (f := fun j ↦ -(-1 : ℝ) ^ #{i ∈ ((cellTranslate v σ).dirs : Finset (Fin 3)) | i < j}),
    cellTranslate_dirs, hd, Finset.sum_pair (by decide)]
  simp [Finset.filter_insert, Finset.filter_singleton]

end Plus

/-! ### The two slabs of a chain along `ℓ₊` -/

section PlusChain

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {j : ℤ}

omit [DecidableEq (PlaneCylinder S)] in
/-- **No cube lies in an `ℓ₊` level**: the cells in a level have their directions in the mirror,
which contains only `e₃`. -/
theorem collarCells_zero_three_diagPlus (o : ℤ) :
    collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o 3 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
  have h0 := (of_mem_collarCells_zero diagPlusNormal_dvd_two hS hc).2 0 (by
    have hcard : (c.dirs : Finset (Fin 3)).card = 3 := Set.powersetCard.card_eq c.dirs
    rw [Finset.eq_univ_of_card _ hcard]
    exact Finset.mem_univ _)
  exact absurd h0 (by decide)

omit [DecidableEq (PlaneCylinder S)] in
/-- **The cells in the lower level are carried to the upper level of the slab above** by the
reflection in the plane `j`, the slab above of step `v = j m` (`s₂ - s₁` in a chain), with
orientation `1`. -/
theorem cellMap_diagPlusChain_of_mem_collarCells {v : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal) (k : ℕ)
    (c : CubicalCell (PlaneCylinder S) (Fin 3) k)
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 k) :
    (planeSlabRefl diagPlusNormal_dvd_two hS j).cellMap c = cellTranslate v c ∧
      cellSign (planeSlabRefl diagPlusNormal_dvd_two hS j) c = 1 := by
  have h := cellMap_planeSlabRefl_of_mem_collarCells diagPlusNormal_dvd_two hS j hc
  rwa [sub_zero, ← hv] at h

omit [DecidableEq (PlaneCylinder S)] in
/-- **The cells in the upper level, read from the slab below, are carried to themselves** by the
reflection in the plane `j`, the slab below of step `v = j m` (`s₁ - s₀` in a chain), with
orientation `1`. -/
theorem cellMap_diagPlusChain_cellTranslate_of_mem_collarCells {v : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal) (k : ℕ)
    (c : CubicalCell (PlaneCylinder S) (Fin 3) k)
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 k) :
    (planeSlabRefl diagPlusNormal_dvd_two hS j).cellMap (cellTranslate v c) = c ∧
      cellSign (planeSlabRefl diagPlusNormal_dvd_two hS j) c = 1 := by
  have h := cellMap_planeSlabRefl_of_mem_collarCells diagPlusNormal_dvd_two hS j hc
  rw [sub_zero] at h
  refine ⟨?_, h.2⟩
  rw [hv, cellMap_planeSlabRefl_cellTranslate, h.1, cellTranslate_neg_cellTranslate]

omit [DecidableEq (PlaneCylinder S)] in
/-- **The cut cells of a level `0`, read through `v = j m`, are carried back to themselves** by the
reflection in the plane `j`, with orientation `-1`. -/
theorem cellMap_diagPlusChain_of_mem_cutCells {v : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal) (k : ℕ)
    (σ : CubicalCell (PlaneCylinder S) (Fin 3) k)
    (hσ : σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 k) :
    (planeSlabRefl diagPlusNormal_dvd_two hS j).cellMap (cellTranslate v σ) = σ ∧
      cellSign (planeSlabRefl diagPlusNormal_dvd_two hS j) (cellTranslate v σ) = -1 := by
  have h := cellMap_planeSlabRefl_diagPlus_of_mem_cutCells hS j hσ
  rw [sub_zero] at h
  refine ⟨?_, h.2⟩
  rw [hv, cellMap_planeSlabRefl_cellTranslate, h.1, cellTranslate_neg_cellTranslate]

/-- **The Gram vectors of the shared `ℓ₊` level are exchanged by the reflection** in the plane
`j`: the Gram vector of the slab above at its lower level is that of the reflected variables at
the upper level of the slab below, of step `v = j m` (`s₁ - s₀` in a chain, `j > 0`). -/
theorem upperGram_eq_lowerGram_diagPlusChain (hj : 0 < j) {v : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal) {H' : ℤ} (hoH : 0 + H' = 2 * j)
    (hHo : planeHeight hS v + 0 + 0 = 2 * j)
    (c : cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 → ℤ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 0 H')
    (η : GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1) :
    upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r c D η =
      lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r v 0 c
        (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
          (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D) η :=
  upperGram_eq_lowerGram_slabMirrorVar _ r _ hoH hHo
    (fun n σ hσ ↦ cellMap_diagPlusChain_of_mem_cutCells hS hv n σ hσ)
    (fun σ hσ ↦ coboundary_reversalIndicator_diagPlus hS j (by omega) hσ) c D η

/-- **The Gram vectors of the closing `ℓ₊` level are exchanged by the reflection** in the plane
`j`: the Gram vector of the slab above, of step `v = j m` (`s₂ - s₁` in a chain, `j > 0`), at its
upper level is that of the reflected variables at the lower level of the slab below. -/
theorem lowerGram_eq_upperGram_diagPlusChain (hj : 0 < j) {v : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal) {H : ℤ}
    (hoH : 0 + (planeHeight hS v + 0) = 2 * j) (hHo : H + 0 = 2 * j)
    (c : cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 → ℤ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 0
      (planeHeight hS v + 0))
    (η : GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1) :
    lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r v 0 c D η =
      upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r c
        (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
          (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (H := H) hoH hHo D) η := by
  have h := upperGram_eq_lowerGram_slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (v := v) (o := 0)
    ((add_comm 0 H).trans hHo) (by omega)
    (fun n σ hσ ↦ cellMap_diagPlusChain_of_mem_cutCells hS hv n σ hσ)
    (fun σ hσ ↦ coboundary_reversalIndicator_diagPlus hS j (by omega) hσ) c
    (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
      (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D) η
  rw [h, slabMirrorVar_slabMirrorVar]

end PlusChain

/-! ### The spin frame of a normal -/

section NormalFrame

variable (m : Fin 3 → ℤ)

/-- **The Pauli triple in the eigenframe of `σ · m̂`**: `V⋆ σ_μ V`, `V` the eigenvector frame of the
spin matrix of the unit normal (`AffineSignedPerm.spinFrame`). -/
noncomputable def normalFrame (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  star (spinFrame isHermitian_pauli (unitNormal m) : Matrix (Fin 2) (Fin 2) ℂ) * pauli μ *
    (spinFrame isHermitian_pauli (unitNormal m) : Matrix (Fin 2) (Fin 2) ℂ)

/-- **The doubled family `diag(σ', -σ')` in the eigenframe of the normal.** -/
noncomputable abbrev normalGamma : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fun μ ↦ fromBlocks (normalFrame m μ) 0 0 (-normalFrame m μ)

/-- **The signs of the doubled spin matrix of the normal in its eigenframe.** -/
noncomputable abbrev normalSign : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim (fun σ ↦ (spinFrameSign isHermitian_pauli (unitNormal m) σ : ℂ))
    fun σ ↦ -(spinFrameSign isHermitian_pauli (unitNormal m) σ : ℂ)

theorem isHermitian_normalGamma (μ : Fin 3) : (normalGamma m μ).IsHermitian :=
  IsHermitian.fromBlocks (isHermitian_conj isHermitian_pauli _ μ) (by simp)
    (isHermitian_conj isHermitian_pauli _ μ).neg

theorem normalGamma_mul_add (μ ν : Fin 3) :
    normalGamma m μ * normalGamma m ν + normalGamma m ν * normalGamma m μ =
      if μ = ν then 2 else 0 :=
  fromBlocks_neg_anticomm (clifford_conj pauli_mul_add_pauli_mul _) μ ν

/-- **The doubled spin matrix of the normal is diagonal in its eigenframe.** -/
theorem spinMatrix_normalGamma :
    spinMatrix (normalGamma m) (unitNormal m) = diagonal (normalSign m) :=
  spinMatrix_fromBlocks_neg_eq_diagonal (spinMatrix_spinFrame isHermitian_pauli (unitNormal m))

/-- **The signs are `± 1`** for `m ⬝ m ∣ 2`. -/
theorem normalSign_eq_one_or {m : Fin 3 → ℤ} (hm : m ⬝ᵥ m ∣ 2) (σ : Fin 2 ⊕ Fin 2) :
    normalSign m σ = 1 ∨ normalSign m σ = -1 := by
  have h := spinFrameSign_eq_one_or isHermitian_pauli pauli_mul_add_pauli_mul
    (unitNormal_dotProduct_self hm)
  rcases σ with σ | σ <;> rcases h σ with h' | h' <;> simp [normalSign, h']

/-- **The photon–fermion weight in the eigenframe of a normal** is the photon–fermion weight
(`photonFermionWeight_conj`). -/
theorem photonFermionWeight_normalFrame {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin 3) 1 → Circle)
    {r : ℝ} (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p (normalFrame m) w ρ M τ c = photonFermionWeight p pauli w ρ M τ c :=
  photonFermionWeight_conj p pauli _ w ρ M τ c

/-- **The diagonal signs are the Pauli spin matrix of the normal in the doubled eigenframe**:
`diag(j) = (V ⊕ V)⋆ γ_{m̂} (V ⊕ V)`, `γ_μ = diag(σ_μ, -σ_μ)`, `V` the frame of `σ · m̂`
(`spinMatrix_normalGamma`, `AffineSignedPerm.spinMatrix_conj`). -/
theorem diagonal_normalSign_eq :
    diagonal (normalSign m) =
      star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal m)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal m) *
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal m)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [← spinMatrix_normalGamma, ← spinMatrix_conj]
  exact congrArg (spinMatrix · (unitNormal m))
    (funext fun μ ↦ (star_unitaryDouble_mul_fromBlocks_mul _ (pauli μ)).symm)

open scoped Kronecker in
/-- **The functional in the eigenframe of a normal is the functional in the Pauli frame** after
the rotation `ℓ_{V ⊕ V}` of the spinor generators, `V` the frame of `σ · m̂` (the instance of
`chamberFunctional_unitaryDouble`): `Z_{normalGamma m}[ℓ_{V ⊕ V} G] = Z_{diag(σ, -σ)}[G]`. -/
theorem chamberFunctional_normalGamma {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin 3) 1 → Circle)
    (r : ℝ) (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p (normalGamma m) w ρ M τ r
        (fun c ↦ ExteriorAlgebra.map (pairMap
          ((1 : Matrix (X × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            (unitaryDouble (spinFrame isHermitian_pauli (unitNormal m)) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))ᵀ
          ((1 : Matrix (X × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal m)) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))) (G c)) =
      chamberFunctional p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r G :=
  chamberFunctional_unitaryDouble p pauli _ w ρ M τ r G

end NormalFrame

/-! ### The seam gauge of a closing level -/

section Seam

variable {S : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℤ} (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)

/-- **The photon site of a chamber site of key `k`** has the doubled height `k ± 1`. -/
theorem two_mul_planeHeight_of_chamberKey (hm : m ⬝ᵥ m ∣ 2)
    (z : PlaneCylinder S × SignedPerm (Fin 3)) :
    2 * planeHeight hS z.1 = chamberKey (planeHeight hS) m z - 1 ∨
      2 * planeHeight hS z.1 = chamberKey (planeHeight hS) m z + 1 := by
  rcases leadSign_inv_smul_eq_one_or hm z.2 with hs | hs <;>
    simp only [chamberKey, hs] <;> omega

variable [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)

/-- **The weights `√|c|` of the crossing modes of a level of sites** along the normal `m` for the
classes of levels with the offsets `ofs`, `c` the crossing coefficients of the level in the
trivial field, in the eigenframe of the normal. -/
noncomputable abbrev planeRoot {O : Type*} (ofs : O → ℤ) (o : O)
    (q : chainMode (planeHeight hS) m (Fin 2 ⊕ Fin 2) (ofs o) ×ₗ Fin 2) : ℂ :=
  (√‖slabCross (planeHeight hS) m (planeCylinderHom S) (normalGamma m) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)

/-- **The signed weights `-j_σ √|c|` of the crossing modes of a level of sites.** -/
noncomputable abbrev planeSign {O : Type*} (ofs : O → ℤ) (o : O)
    (q : chainMode (planeHeight hS) m (Fin 2 ⊕ Fin 2) (ofs o) ×ₗ Fin 2) : ℂ :=
  -normalSign m (ofLex (ofLex q).1).2.1.2 * planeRoot hS w ρ M ofs o q

end Seam

/-! ### The slab Fock matrices of the chain along `ℓ₊` -/

section PlusFock

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **[LP1] `eq:slab-matrix-adjoint` across an `ℓ₊` level**: the slabs from the level `0` to
`H = h v` (`v = j m`) with the background `τ'` on their windows, reflected into one another in
the plane `j`, have adjoint symmetric slab Fock matrices `β 𝔑 α` (`α = √|c|`, `β = -j_σ √|c|`,
`c` the crossing coefficients of a level in the eigenframe of the normal) at the reflected
variables, with an insertion `x` of the first slab and its reflection `x' = Θ x` in the plane `j`
(`slabReflectIns`, spin signs `-j_σ` of the normal in its eigenframe) on the second. -/
theorem symSlabFock_diagPlus (hr : r ≠ 0) {j : ℤ} {v v' : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hv' : v' = j • planeCylinderHom S diagPlusNormal)
    {H H' : ℤ} (hH : H = planeHeight hS v + 0) (hgap : 0 < H) (hH' : H' = planeHeight hS v' + 0)
    (hgap' : 0 < H') (hoH : 0 + H' = 2 * j) (hHo : H + 0 = 2 * j)
    (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H' 1,
      u' b = τ' b)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 0 H')
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ
      Fin 2 → ℂ))
    (x' : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 H' ×ₗ
      Fin 2 → ℂ))
    (hx : x' = slabReflectIns diagPlusNormal_dvd_two
      (signedPerm_planeSlabRefl diagPlusNormal_dvd_two hS j)
      (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) (Fin 2 ⊕ Fin 2)
      (diagonal (normalSign diagPlusNormal)) hoH ((add_comm 0 H).trans hHo) x) :
    fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -normalSign diagPlusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagPlusNormal (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagPlusNormal (slabBlockMatrix (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u' D) 0 H') x' v' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagPlusNormal (planeCylinderHom S)
            (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) =
      (fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -normalSign diagPlusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagPlusNormal (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagPlusNormal (slabBlockMatrix (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u
              (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D)) 0 H) x v hH
          hgap *
        fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagPlusNormal (planeCylinderHom S)
            (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  subst hv hv'
  have hHH : H' = H := by rw [hH, hH']
  subst hHH
  rw [slabBlockMatrix_congr (normalGamma diagPlusNormal) w ρ M diagPlusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u' D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]]
  rw [slabBlockMatrix_congr (normalGamma diagPlusNormal) w ρ M diagPlusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u
      (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
        (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D))
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
        (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D)) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]]
  rw [slabBlockMatrix_congr (normalGamma diagPlusNormal) w ρ M diagPlusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r τ' D)
    (u' := reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j)
      (slabLinkField (planeCylinderHom S) hfin 0 r τ'
        (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
          (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D)))
      fun b hb ↦ slabLinkField_slabMirrorVar hS hfin r
        (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hr τ' hτ' hoH hHo D
        (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]
  have key := symSlabFock_reflectLinkField_translate diagPlusNormal_dvd_two
    (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
    (signedPerm_planeRefl diagPlusNormal_dvd_two hS) ⟨0, map_zero _⟩
    (planeRefl_of_planeHeight_eq_zero diagPlusNormal_dvd_two hS)
    (isHermitian_normalGamma diagPlusNormal) (normalGamma_mul_add diagPlusNormal)
    (spinMatrix_normalGamma diagPlusNormal) w ρ M (normalSign_eq_one_or diagPlusNormal_dvd_two)
    (v := j • planeCylinderHom S diagPlusNormal)
    (fun x ↦ planeRefl_add_zsmul_normal diagPlusNormal_dvd_two hS x j) hH' hgap'
    (slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
        (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D))
    x x' (hx.trans (slabReflectIns_congr _ _ _ _ _ _ _ _ _ x))
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at key
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact key

/-- **[LP1] `eq:slab-matrix-adjoint` across an `ℓ₊` level with the closing parity**: the slab from
the level `0` to `H = h v` (`v = j m`) with the background `τ'` on its window and the slab with
`τ' · dg` on its window (`g` the seam gauge from the height `H - 1` on, which carries the
antiperiodic closing across the upper crossing sites at the heights `H - 1`, `H`), reflected into
one another in the plane `j`: with the closing parity on the second slab, its symmetric slab Fock
matrix `β 𝔑 α` (`α = √|c|`, `β = -j_σ √|c|`, `c` the crossing coefficients of a level in the
eigenframe of the normal) is the adjoint of that of the first at the reflected variables. -/
theorem symSlabFock_diagPlus_mul_fockParity (hr : r ≠ 0) {j : ℤ} {v v' : PlaneCylinder S}
    (hv : v = j • planeCylinderHom S diagPlusNormal)
    (hv' : v' = j • planeCylinderHom S diagPlusNormal)
    {H H' : ℤ} (hH : H = planeHeight hS v + 0) (hgap : 0 < H) (hH' : H' = planeHeight hS v' + 0)
    (hgap' : 0 < H') (h3 : 3 ≤ H) (hoH : 0 + H' = 2 * j) (hHo : H + 0 = 2 * j)
    (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H' 1,
      u' b = (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H' - 1))) b)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 0 H') :
    fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -normalSign diagPlusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagPlusNormal (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagPlusNormal (slabBlockMatrix (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u' D) 0 H') 1 v' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagPlusNormal (planeCylinderHom S)
            (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) * fockParity =
      (fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          -normalSign diagPlusNormal (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
            diagPlusNormal (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0
              q‖ : ℂ)) *
        slabFock (planeHeight hS) diagPlusNormal (slabBlockMatrix (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M
            (slabLinkField (planeCylinderHom S) hfin 0 r u
              (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
                (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D)) 0 H) 1 v hH
          hgap *
        fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) diagPlusNormal (planeCylinderHom S)
            (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  subst hv hv'
  have hHH : H' = H := by rw [hH, hH']
  subst hHH
  -- the seam gauge moves the closing parity onto the upper level
  have hlow : ∀ z : keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (2 * 0 + 1),
      planeSeamGauge hS (H' - 1) z.1.1.1 = 1 := fun z ↦ by
    have hk := two_mul_planeHeight_of_chamberKey hS diagPlusNormal_dvd_two z.1.1
    rw [z.2] at hk
    unfold planeSeamGauge
    split_ifs with hc
    · exact absurd hc (by omega)
    · rfl
  have hhigh : ∀ z : keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) (2 * 0 - 1),
      planeSeamGauge hS (H' - 1)
        (z.1.1.1 + j • planeCylinderHom S diagPlusNormal) = -1 := fun z ↦ by
    have hk := two_mul_planeHeight_of_chamberKey hS diagPlusNormal_dvd_two z.1.1
    rw [z.2] at hk
    unfold planeSeamGauge
    split_ifs with hc
    · rfl
    · exfalso
      apply hc
      rw [map_add, map_zsmul, planeHeight_normal diagPlusNormal_dvd_two hS, smul_eq_mul]
      omega
  have hP : (fockParity : Matrix (Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) _ ℂ) * (fockWeight (fun q : chainMode (planeHeight hS)
        diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦ (√‖slabCross (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
            fockParity) =
      fockWeight (fun q : chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
        (√‖slabCross (planeHeight hS) diagPlusNormal (planeCylinderHom S)
          (normalGamma diagPlusNormal) w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) := by
    rw [← fockWeight_neg_one, fockWeight_mul, fockWeight_mul]
    congr 1
    funext q
    simp
  rw [slabBlockMatrix_congr (normalGamma diagPlusNormal) w ρ M diagPlusNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u' D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H' - 1))) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb), Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabFock_mul_gaugeLinkField_eq_mul_fockParity (normalGamma diagPlusNormal) w ρ M _ hH'
      hgap' _ (planeSeamGauge_eq_one_or hS _) hlow hhigh 1 1
      (map_one _).symm]
  simp only [Matrix.mul_assoc, hP]
  have key := symSlabFock_diagPlus hS hfin r w ρ M hr rfl rfl hH hgap hH' hgap' hoH hHo τ' u τ'
    hτ' hu (fun _ _ ↦ rfl) D 1 1 (slabReflectIns_one ..).symm
  rw [Matrix.mul_assoc, Matrix.mul_assoc] at key
  exact key

end PlusFock

/-! ### The reflection rule of the chain along `ℓ₊` -/

section PlusRule

/-- **The single class of the levels of a diagonal chain.** -/
abbrev diagClass : Fin (0 + 2 + 1) → Unit := fun _ ↦ ()

/-- **The offset `0` of the levels of a diagonal chain**: every level is a mirror through sites. -/
abbrev diagOfs : Unit → ℤ := fun _ ↦ 0

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)]
  {T : Type*} [AddCommGroup T] (π : PlaneCylinder S →+ T) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin 3) 1 → Circle)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]
  {j : ℤ} {s : Fin (0 + 2 + 1) → PlaneCylinder S}

/-- **The symmetric slab transfer matrices of the two slabs of a chain along `ℓ₊` are adjoint**
([LP1] `eq:slab-matrix-adjoint` across an `ℓ₊` level, the closing parity on the second slab): for
steps `s₁ - s₀ = s₂ - s₁ = j m`, `j ≥ 2`, the background `τ'` on the window of the first slab and
`τ' · dg` on that of the second (`g` the seam gauge from the height `2j - 1` on), `τ'` invariant
under the reflection in the plane `j`. -/
theorem chainSymFock_diagPlusChain_one (hr : r ≠ 0) (hj : 2 ≤ j)
    (hs1 : s 1 - s 0 = j • planeCylinderHom S diagPlusNormal)
    (hs2 : s 2 - s 1 = j • planeCylinderHom S diagPlusNormal)
    (hgap : ∀ l : Fin (0 + 2), planeHeight hS (s l.castSucc) + diagOfs (diagClass l.castSucc) + 2 <
      planeHeight hS (s l.succ) + diagOfs (diagClass l.succ))
    (hoH : diagOfs (diagClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      diagOfs (diagClass 2)) = 2 * j)
    (hHo : chainHeight (h := planeHeight hS) s 0 + diagOfs (diagClass 1) +
      diagOfs (diagClass 1) = 2 * j)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + 0) 1, readLinkField π (s 0) τ b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S)
          (planeSeamGauge hS (chainHeight (h := planeHeight hS) s 1 + 0 - 1))) b)
    (D : ChainSlabVar (planeCylinderHom S) diagOfs hfin 0 s diagClass 1) :
    chainSymFock (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin 0 r
        (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
          (planeSign hS w ρ M diagOfs)
        (q := diagClass) rfl hgap 1 D 1 =
      (chainSymFock (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin 0 r
        (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
          (planeSign hS w ρ M diagOfs)
        (q := diagClass) rfl hgap 0
        (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
          (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D) 1)ᴴ := by
  unfold chainSymFock
  rw [conjTranspose_sigmaBlock]
  refine congrArg (Matrix.sigmaBlock _ _) ?_
  have h1 : (1 : Fin (0 + 2)) = Fin.last (0 + 1) := rfl
  have h0 : ¬(0 : Fin (0 + 2)) = Fin.last (0 + 1) := by decide
  rw [ite_eq_left h1, ite_eq_right h0, Matrix.mul_one]
  have hH0 : planeHeight hS (s 1 - s 0) = 2 * j := by
    rw [hs1, map_zsmul, planeHeight_normal diagPlusNormal_dvd_two hS, smul_eq_mul, mul_comm]
  exact symSlabFock_diagPlus_mul_fockParity hS hfin r w ρ M hr hs1 hs2 rfl
    (lt_chainHeight_add_of_gap diagOfs hgap 0) (chainHeight_add_eq diagOfs (q := diagClass) rfl 1)
    (lt_chainHeight_add_of_gap diagOfs hgap 1) (by omega)
    hoH hHo τ' _ _ hτ' hu hu' D

/-- **The reflection rule of the slab operators of a chain along `ℓ₊`** ([LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`, the case of the two slabs of a chain along `e₁ + e₂`
with steps `j m`; the instance of `transferOp_dualKernel_one_eq_adjoint`): the slab operator of the
second slab on the dual mirror spaces, with the reflected insertion, is the adjoint of that of the
first, for the background `τ'` on the window of the first slab and `τ' · dg` on that of the second
(`g` the seam gauge from the height `2j - 1` on), `τ'` invariant under the reflection in the plane
`j`, and insertions dominated by the slab Gaussian. -/
theorem transferOp_dualKernel_diagPlusChain_one (hr : 0 < r) (hj : 2 ≤ j)
    (hs1 : s 1 - s 0 = j • planeCylinderHom S diagPlusNormal)
    (hs2 : s 2 - s 1 = j • planeCylinderHom S diagPlusNormal)
    (hgap : ∀ l : Fin (0 + 2), planeHeight hS (s l.castSucc) + diagOfs (diagClass l.castSucc) + 2 <
      planeHeight hS (s l.succ) + diagOfs (diagClass l.succ))
    (hoH : diagOfs (diagClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      diagOfs (diagClass 2)) = 2 * j)
    (hHo : chainHeight (h := planeHeight hS) s 0 + diagOfs (diagClass 1) +
      diagOfs (diagClass 1) = 2 * j)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + 0) 1, readLinkField π (s 0) τ b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S)
          (planeSeamGauge hS (chainHeight (h := planeHeight hS) s 1 + 0 - 1))) b)
    {Y : (l : Fin (0 + 2)) → ChainSlabVar (planeCylinderHom S) diagOfs hfin 0 s diagClass l → ℝ}
    (hYm : ∀ l, Measurable (Y l))
    (hY : ∀ D, Y 1 D = Y 0 (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
      (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY0 : ∀ D, |Y 0 D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (s 1 - s 0) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) 0 D)
    [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))] :
    transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
        (boxReal r 0) Measure.count (diagOfs (diagClass (Fin.castSucc 1)))
        (chainHeight (h := planeHeight hS) s 1 + diagOfs (diagClass (Fin.succ 1))))
      (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs))
      (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin diagOfs)
        (diagClass (Fin.castSucc 1)) (diagClass (finRotate (0 + 2) 1).castSucc)
        (dualKernel (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin r diagOfs
          (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
            (planeSign hS w ρ M diagOfs)
          (q := diagClass) rfl hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 1)) =
      ContinuousLinearMap.adjoint (transferOp (interiorMeasure
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
          (diagOfs (diagClass (Fin.castSucc 0)))
          (chainHeight (h := planeHeight hS) s 0 + diagOfs (diagClass (Fin.succ 0))))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin diagOfs)
          (diagClass (Fin.castSucc 0)) (diagClass (finRotate (0 + 2) 0).castSucc)
          (dualKernel (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin r diagOfs
            (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
            (planeSign hS w ρ M diagOfs) (q := diagClass) rfl hgap (fun _ ↦ 1 / 4)
              (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 0))) :=
  transferOp_dualKernel_one_eq_adjoint (planeCylinderHom S) π hfin r diagOfs
    (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs)
    (planeSlabRefl diagPlusNormal_dvd_two hS j)
    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo rfl hgap hr
    (fun k c hc ↦ cellMap_diagPlusChain_of_mem_collarCells hS hs2 k c hc)
    (fun k c hc ↦ cellMap_diagPlusChain_cellTranslate_of_mem_collarCells hS hs1 k c hc)
    (collarCells_zero_three_diagPlus hS 0) (collarCells_zero_three_diagPlus hS 0)
    (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (fun D ↦ chainSymFock_algebraMap_eq_conjTranspose (hY D)
      (chainSymFock_diagPlusChain_one hS hfin π r w ρ M τ hr.ne' hj hs1 hs2 hgap hoH hHo τ' hτ'
        hu hu' D))
    (fun c D η ↦ upperGram_eq_lowerGram_diagPlusChain hS r (by omega) hs1 hoH hHo c D η)
    (fun c D η ↦ lowerGram_eq_upperGram_diagPlusChain hS r (by omega) hs2 hoH hHo c D η)
    (fun l S ↦ ExteriorAlgebra.measurable_repr_algebraMap
      (Complex.measurable_ofReal.comp (hYm l)) S) hκ hCY
    (fun D S ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY0 D) S)

open scoped ComplexConjugate in
/-- **The symmetric slab transfer matrices of a periodic chain along `ℓ₊`** ([LP1]
`eq:slab-matrix-adjoint` together with the closing parity `U_f^{(1+χ(g))/2}` of
`eq:slab-trace`, closing character `χ(g) = +1`): with the background `τ'` on the
windows of both slabs (no closing seam), the closing parity stays on the second slab, so its
entries are the conjugate entries of the first at the reflected variables times the parity
`(-1)^{|K'|}` of the Fock state of the closing level (the hypothesis `hF` of
`exists_transferOp_dualKernel_one_eq_comp_adjoint`). -/
theorem chainSymFock_diagPlusChain_one_apply (hr : r ≠ 0)
    (hs1 : s 1 - s 0 = j • planeCylinderHom S diagPlusNormal)
    (hs2 : s 2 - s 1 = j • planeCylinderHom S diagPlusNormal)
    (hgap : ∀ l : Fin (0 + 2), planeHeight hS (s l.castSucc) + diagOfs (diagClass l.castSucc) + 2 <
      planeHeight hS (s l.succ) + diagOfs (diagClass l.succ))
    (hoH : diagOfs (diagClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      diagOfs (diagClass 2)) = 2 * j)
    (hHo : chainHeight (h := planeHeight hS) s 0 + diagOfs (diagClass 1) +
      diagOfs (diagClass 1) = 2 * j)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + 0) 1, readLinkField π (s 0) τ b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ b = τ' b)
    (D : ChainSlabVar (planeCylinderHom S) diagOfs hfin 0 s diagClass 1)
    (K : Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
      (diagOfs (diagClass 1)) ×ₗ Fin 2))
    (K' : Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
      (diagOfs (diagClass 0)) ×ₗ Fin 2)) :
    chainSymFock (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin 0 r
        (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
          (planeSign hS w ρ M diagOfs)
        (q := diagClass) rfl hgap 1 D 1 ⟨diagClass 1, K⟩ ⟨diagClass 0, K'⟩ =
      conj (chainSymFock (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin 0 r
        (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
          (planeSign hS w ρ M diagOfs)
        (q := diagClass) rfl hgap 0
        (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
          (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D) 1
        ⟨diagClass 0, K'⟩ ⟨diagClass 1, K⟩) * (-1) ^ K'.card := by
  have h1 : (1 : Fin (0 + 2)) = Fin.last (0 + 1) := rfl
  have h0 : ¬(0 : Fin (0 + 2)) = Fin.last (0 + 1) := by decide
  have hF := symSlabFock_diagPlus hS hfin r w ρ M hr hs1 hs2 rfl
    (lt_chainHeight_add_of_gap diagOfs hgap 0) (chainHeight_add_eq diagOfs (q := diagClass) rfl 1)
    (lt_chainHeight_add_of_gap diagOfs hgap 1) hoH hHo τ' _ _ hτ' hu hu' D 1 1
    (slabReflectIns_one ..).symm
  unfold chainSymFock
  rw [ite_eq_left h1, ite_eq_right h0, Matrix.mul_one, Matrix.sigmaBlock_apply_mk,
    Matrix.sigmaBlock_apply_mk]
  have key : ∀ (X : Matrix (Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ
      Fin 2)) (Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) ℂ)
      (I I' : Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)),
      (Xᴴ * (fockParity : Matrix (Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
        0 ×ₗ Fin 2)) _ ℂ)) I I' = conj (X I' I) * (-1) ^ I'.card := fun X I I' ↦ by
    rw [fockParity, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
  exact (congrFun (congrFun (congrArg (· * fockParity) hF) K) K').trans (key _ K K')

/-- **The parity rule of the slab operators of a periodic chain along `ℓ₊`** (the closing
character `+1`; the instance of `exists_transferOp_dualKernel_one_eq_comp_adjoint` with the sign
the closing parity): the slab operator of the second slab is `U 𝔖₀⋆`, `U` unitary, `𝔖₀` the slab
operator of the first, for the background `τ'` on the windows of both slabs, `τ'` invariant under
the reflection in the plane `j`, and insertions dominated by the slab Gaussian. -/
theorem exists_transferOp_dualKernel_diagPlusChain_one (hr : 0 < r) (hj : 2 ≤ j)
    (hs1 : s 1 - s 0 = j • planeCylinderHom S diagPlusNormal)
    (hs2 : s 2 - s 1 = j • planeCylinderHom S diagPlusNormal)
    (hgap : ∀ l : Fin (0 + 2), planeHeight hS (s l.castSucc) + diagOfs (diagClass l.castSucc) + 2 <
      planeHeight hS (s l.succ) + diagOfs (diagClass l.succ))
    (hoH : diagOfs (diagClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      diagOfs (diagClass 2)) = 2 * j)
    (hHo : chainHeight (h := planeHeight hS) s 0 + diagOfs (diagClass 1) +
      diagOfs (diagClass 1) = 2 * j)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + 0) 1, readLinkField π (s 0) τ b = τ' b)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ b = τ' b)
    {Y : (l : Fin (0 + 2)) → ChainSlabVar (planeCylinderHom S) diagOfs hfin 0 s diagClass l → ℝ}
    (hYm : ∀ l, Measurable (Y l))
    (hY : ∀ D, Y 1 D = Y 0 (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r
      (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo D))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY0 : ∀ D, |Y 0 D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (s 1 - s 0) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) 0 D)
    [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))] :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
        diagOfs)).prod
        (Measure.count : Measure (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
          (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs)).prod
          (Measure.count : Measure (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
            (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))))),
      transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
          (boxReal r 0) Measure.count (diagOfs (diagClass (Fin.castSucc 1)))
          (chainHeight (h := planeHeight hS) s 1 + diagOfs (diagClass (Fin.succ 1))))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin diagOfs)
          (diagClass (Fin.castSucc 1)) (diagClass (finRotate (0 + 2) 1).castSucc)
          (dualKernel (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin r diagOfs
            (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
              (planeSign hS w ρ M diagOfs)
            (q := diagClass) rfl hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 1)) =
        U ∘L ContinuousLinearMap.adjoint (transferOp (interiorMeasure
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
            (diagOfs (diagClass (Fin.castSucc 0)))
            (chainHeight (h := planeHeight hS) s 0 + diagOfs (diagClass (Fin.succ 0))))
          (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs))
          (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin diagOfs)
            (diagClass (Fin.castSucc 0)) (diagClass (finRotate (0 + 2) 0).castSucc)
            (dualKernel (planeHeight hS) diagPlusNormal (planeCylinderHom S) π hfin r diagOfs
              (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
              (planeSign hS w ρ M diagOfs) (q := diagClass) rfl hgap (fun _ ↦ 1 / 4)
                (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 0))) :=
  exists_transferOp_dualKernel_one_eq_comp_adjoint (planeCylinderHom S) π hfin r diagOfs
    (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs)
    (planeSlabRefl diagPlusNormal_dvd_two hS j)
    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo rfl hgap hr
    (fun k c hc ↦ cellMap_diagPlusChain_of_mem_collarCells hS hs2 k c hc)
    (fun k c hc ↦ cellMap_diagPlusChain_cellTranslate_of_mem_collarCells hS hs1 k c hc)
    (collarCells_zero_three_diagPlus hS 0) (collarCells_zero_three_diagPlus hS 0)
    (fun x ↦ (-1) ^ x.2.card) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (fun D K K' ↦ (chainSymFock_algebraMap_apply_eq_mul_conj (hY D)
      ((chainSymFock_diagPlusChain_one_apply hS hfin π r w ρ M τ hr.ne' hs1 hs2 hgap hoH hHo τ'
        hτ' hu hu' D K K').trans (mul_comm _ _))).trans (mul_comm _ _))
    (fun c D η ↦ upperGram_eq_lowerGram_diagPlusChain hS r (by omega) hs1 hoH hHo c D η)
    (fun c D η ↦ lowerGram_eq_upperGram_diagPlusChain hS r (by omega) hs2 hoH hHo c D η)
    (fun x ↦ by simp) (fun l S ↦ ExteriorAlgebra.measurable_repr_algebraMap
      (Complex.measurable_ofReal.comp (hYm l)) S) hκ hCY
    (fun D S ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY0 D) S)

end PlusRule

end AbelianGauge
