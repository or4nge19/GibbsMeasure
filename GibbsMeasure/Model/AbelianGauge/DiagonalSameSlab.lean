/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAxisThreeFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalDualHolder
public import GibbsMeasure.Model.AbelianGauge.ReplacementTorus

/-!
# SAME-SLAB for the second and third folds: the slab operators of the original and the replacement
tori are equal

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299: "the boundary spaces and the slab operator `𝔖[G_j]` depend on the cross-section and the
two endpoints, not on the torus used to close a chain of slabs". For the second and third folds of
`prop:fold-any-side` the original torus and its replacement tori share the cross-section, and the
backgrounds read on the common cylinder AGREE (no gauge, no change of offset): the slab operators
are the same operators on the same dual mirror space.

* Second fold `D'(m/2, n, n) → D(m/2, m, n)` along `ℓ₊` (L4505–4515; cross-section
  `Ξ₂ = ⟨(m/2) e₋, n e₃⟩`): `readLinkField_diagTorusBackground_eq_of_le` (the backgrounds
  `x₁ - x₂ mod 2a`, `x₃ mod c` of `D(a, b, c)` and `D(a, b', c)` read alike on a common cylinder),
  `readLinkField_diagTorusBackground_add_diagPlus` (they are invariant along `e₊`),
  `readLinkField_diagTorus_diagPlus_sameSlab` and `dualSlabOp_diagTorus_diagPlus_sameSlab`: the
  slab operator of the slab `l` of the chain `x₀ + l j e₊` of `D'(a, n, n)` IS the slab operator of
  the fold of `D(a, b', n)` at `x₀` (`b' = m`, `k₂(h + 2s)`), for every slab datum.
* Third fold `D(m/2, m, n) → D_m` along `x₃` (L4517–4523; cross-section `Ξ₃ = ⟨(m/2) e₋, m e₊⟩`),
  in the rotated presentation (`diagTorusRot`, `diagTorusRotSeam`):
  `planeSection_diagTorusRot_le` (the cross-section does not depend on the period `c`),
  `readLinkField_diagTorusRotSeam_eq_of_le`, `readLinkField_diagTorusRotSeam_add_single_zero`,
  `axisLinkSlabOp_diagTorusRot_sameSlab`: the slab operator of the slab at `x₀ + k e₁` of
  `rot D(a, b, c)` IS the fold operator of `rot D(a, b, c')` at `x₀`.
* Witnesses at the printed scale `h = 18`, `m = 72` and the odd side `n = 73`:
  `readLinkField_diagTorus_diagPlus_sameSlab_seventyThree` (`D'(36, 73, 73)`, `D(36, 72, 73)`),
  `readLinkField_diagTorusRotSeam_sameSlab_seventyThree` (`rot D(36, 72, 73)`, `rot D(36, 72, 72)`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §10 `prop:unequal-slabs`, `prop:fold-any-side`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra

namespace AbelianGauge

/-! ### The second fold: `D'(a, n, n)` and `D(a, b', n)` along `ℓ₊` -/

section Plus

variable {a b b' c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}

/-- **The backgrounds `x₁ - x₂ mod 2a` and `x₃ mod c` of `D(a, b, c)` and of `D(a, b', c)` read
alike on a common cylinder** (the seams do not see the period `b e₊`): for every cross-section `S`
contained in both tori, every base point and all exponents. -/
theorem readLinkField_diagTorusBackground_eq_of_le
    (h₁ : S ≤ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (h₂ : S ≤ diagTorus (a : ℤ) (b' : ℤ) (c : ℤ))
    (ea ec : ℤ) (x₀ : PlaneCylinder S) :
    readLinkField (planeProj h₁) x₀ (diagTorusBackground a b c ea 0 ec) =
      readLinkField (planeProj h₂) x₀ (diagTorusBackground a b' c ea 0 ec) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨z, hz⟩ : ∃ z, planeCylinderHom S z = x + x₀ := QuotientAddGroup.mk_surjective _
  rw [readLinkField_linkEquiv, readLinkField_linkEquiv, ← hz, planeProj_planeCylinderHom,
    planeProj_planeCylinderHom]
  simp only [diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, mul_one,
    diagCoordSeam_linkEquiv, axisCoordSeam_linkEquiv, diagCoord_mk, axisCoord_mk]

/-- **The background of `D(a, b, c)` without the seam of `x₁ + x₂` is invariant along `e₊`**
(`diagCoordSeam_linkEquiv_add`, `axisCoordSeam_linkEquiv_add`). -/
theorem readLinkField_diagTorusBackground_add_diagPlus
    (h₁ : S ≤ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (ea ec : ℤ) (x₀ : PlaneCylinder S) (j : ℤ) :
    readLinkField (planeProj h₁) (x₀ + j • planeCylinderHom S diagPlusNormal)
        (diagTorusBackground a b c ea 0 ec) =
      readLinkField (planeProj h₁) x₀ (diagTorusBackground a b c ea 0 ec) := by
  rw [← map_zsmul]
  refine readLinkField_add_planeCylinderHom h₁ (fun x ν ↦ ?_) x₀
  have h0 : (j • diagPlusNormal : Fin 3 → ℤ) 0 = (j • diagPlusNormal : Fin 3 → ℤ) 1 := by
    simp [diagPlusNormal]
  have h2 : (j • diagPlusNormal : Fin 3 → ℤ) 2 = 0 := by simp [diagPlusNormal]
  simp only [diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, mul_one]
  rw [diagCoordSeam_linkEquiv_add _ _ h0, axisCoordSeam_linkEquiv_add _ _ h2]

/-- **SAME-SLAB for the second fold, the reads** ([LP1] `prop:unequal-slabs` L4297–4299 for the
fold `D'(m/2, n, n) → D(m/2, m, n)` of `prop:fold-any-side`, L4505–4515): on a cross-section `S`
along `ℓ₊` common to `D'(a, n, n)` and `D(a, b', n)` (`isSection_diagTorus_diagPlus_anySide`), the
background of `D'(a, n, n)` read at the base point `x₀ + j e₊` of a slab of its chain is the
background `x₁ - x₂ mod 2a`, `x₃ mod n` of `D(a, b', n)` read at `x₀`, the read of its fold. -/
theorem readLinkField_diagTorus_diagPlus_sameSlab {n : ℕ}
    (h₁ : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (h₂ : S ≤ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))
    (ea ec : ℤ) (x₀ : PlaneCylinder S) (j : ℤ) :
    readLinkField (planeProj h₁) (x₀ + j • planeCylinderHom S diagPlusNormal)
        (diagTorusBackground a n n ea 0 ec) =
      readLinkField (planeProj h₂) x₀ (diagTorusBackground a b' n ea 0 ec) := by
  rw [readLinkField_diagTorusBackground_add_diagPlus h₁ ea ec x₀ j]
  exact readLinkField_diagTorusBackground_eq_of_le h₁ h₂ ea ec x₀

variable (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {Sp : Type*} [DecidableEq Sp] (γ : Fin 3 → Matrix Sp Sp ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal Sp k)]
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ)
  [MeasurableSpace (Σ c : O, Finset (chainMode (planeHeight hS) diagPlusNormal Sp (ofs c) ×ₗ
    Fin 2))]

/-- **SAME-SLAB for the second fold** ([LP1] `prop:unequal-slabs` L4297–4299, the fold
`D'(m/2, n, n) → D(m/2, b', n)`, L4505–4515): for every slab datum (classes, step, height, weights,
matrix `P`, split, insertion), the slab operator of the slab at `x₀ + j e₊` of `D'(a, n, n)` is the
slab operator at `x₀` of `D(a, b', n)` (`readLinkField_diagTorus_diagPlus_sameSlab`); in
particular their Schatten norms agree. -/
theorem dualSlabOp_diagTorus_diagPlus_sameSlab {n : ℕ}
    (h₁ : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (h₂ : S ≤ diagTorus (a : ℤ) (b' : ℤ) (n : ℤ))
    (ea ec : ℤ) (x₀ : PlaneCylinder S) (j : ℤ) (c c' : O) {H : ℤ} (v : PlaneCylinder S)
    (hH : H = planeHeight hS v + ofs c') (hgap : ofs c < H)
    [Fintype (chainBlockSite (planeHeight hS) diagPlusNormal Sp (ofs c) H)]
    (β : chainMode (planeHeight hS) diagPlusNormal Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode (planeHeight hS) diagPlusNormal Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode (planeHeight hS) diagPlusNormal Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) diagPlusNormal Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagPlusNormal Sp (ofs c) H ×ₗ Fin 2 →
        ℂ)) :
    dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v hH
        hgap (readLinkField (planeProj h₁) (x₀ + j • planeCylinderHom S diagPlusNormal)
          (diagTorusBackground a n n ea 0 ec)) β α P θ G =
      dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v
        hH hgap (readLinkField (planeProj h₂) x₀ (diagTorusBackground a b' n ea 0 ec)) β α P θ
        G := by
  rw [readLinkField_diagTorus_diagPlus_sameSlab h₁ h₂ ea ec x₀ j]

end Plus

/-! ### The third fold: `rot D(a, b, c)` and `rot D(a, b, c')` along `y₁ = x₃` -/

section Three

variable {a b c c' : ℕ}

/-- **The cross-section of `rot D(a, b, c)` along `y₁` does not depend on `c`**: it lies in every
`rot D(a, b, c')` (the cross-section `Ξ₃ = ⟨a e₋, b e₊⟩` of the third fold, L4517–4523). -/
theorem planeSection_diagTorusRot_le :
    planeSection (diagTorusRot a b c) axisNormal ≤ diagTorusRot a b c' := fun v hv ↦ by
  obtain ⟨hv, h0⟩ := mem_planeSection.1 hv
  have h0' : v 0 = 0 := (axisNormal_dotProduct v).symm.trans h0
  obtain ⟨d1, d2, -⟩ := mem_diagTorus.1 ((mem_diagTorusRot a b c).1 hv)
  refine (mem_diagTorusRot a b c').2 (mem_diagTorus.2 ⟨d1, d2, ?_⟩)
  simp [h0']

variable {S : AddSubgroup (Fin 3 → ℤ)}

/-- **The transverse seams of `rot D(a, b, c)` and of `rot D(a, b, c')` read alike on a common
cylinder** (they do not see the period `c`). -/
theorem readLinkField_diagTorusRotSeam_eq_of_le (h₁ : S ≤ diagTorusRot a b c)
    (h₂ : S ≤ diagTorusRot a b c') (ea eb : ℤ) (x₀ : PlaneCylinder S) :
    readLinkField (planeProj h₁) x₀ (diagTorusRotSeam a b c ea eb) =
      readLinkField (planeProj h₂) x₀ (diagTorusRotSeam a b c' ea eb) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨z, hz⟩ : ∃ z, planeCylinderHom S z = x + x₀ := QuotientAddGroup.mk_surjective _
  rw [readLinkField_linkEquiv, readLinkField_linkEquiv, ← hz, planeProj_planeCylinderHom,
    planeProj_planeCylinderHom, diagTorusRotSeam, diagTorusRotSeam,
    pullbackLinkField_diagTorusRotIsometry_linkEquiv_mk,
    pullbackLinkField_diagTorusRotIsometry_linkEquiv_mk]
  simp only [diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, Pi.one_apply, mul_one,
    diagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv, diagCoord_mk, antidiagCoord_mk]

/-- **The transverse seams of `rot D(a, b, c)` are invariant along `e₁`**
(`diagTorusRotSeam_transverse`). -/
theorem readLinkField_diagTorusRotSeam_add_single_zero (h₁ : S ≤ diagTorusRot a b c)
    (ea eb : ℤ) (x₀ : PlaneCylinder S) (k : ℤ) :
    readLinkField (planeProj h₁) (x₀ + planeCylinderHom S (k • Pi.single 0 1))
        (diagTorusRotSeam a b c ea eb) =
      readLinkField (planeProj h₁) x₀ (diagTorusRotSeam a b c ea eb) := by
  refine readLinkField_add_planeCylinderHom h₁ (fun x ν ↦ ?_) x₀
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add]
  exact diagTorusRotSeam_transverse a b c ea eb _ _ ν (by simp) (by simp)

/-- **SAME-SLAB for the third fold, the reads** ([LP1] `prop:unequal-slabs` L4297–4299 for the
fold `D(m/2, m, n) → D_m` of `prop:fold-any-side`, L4517–4523, in the rotated presentation `y =
(x₃, x₁, x₂)`): on a cross-section along `y₁` common to `rot D(a, b, c)` and `rot D(a, b, c')`,
the transverse seams of `rot D(a, b, c)` read at the base point `x₀ + k e₁` of a slab of its chain
are those of `rot D(a, b, c')` read at `x₀`, the read of its fold. -/
theorem readLinkField_diagTorusRotSeam_sameSlab (h₁ : S ≤ diagTorusRot a b c)
    (h₂ : S ≤ diagTorusRot a b c') (ea eb : ℤ) (x₀ : PlaneCylinder S) (k : ℤ) :
    readLinkField (planeProj h₁) (x₀ + planeCylinderHom S (k • Pi.single 0 1))
        (diagTorusRotSeam a b c ea eb) =
      readLinkField (planeProj h₂) x₀ (diagTorusRotSeam a b c' ea eb) := by
  rw [readLinkField_diagTorusRotSeam_add_single_zero h₁ ea eb x₀ k]
  exact readLinkField_diagTorusRotSeam_eq_of_le h₁ h₂ ea eb x₀

variable (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
  {t : ℤ} (ht : 0 < t)

/-- **SAME-SLAB for the third fold** ([LP1] `prop:unequal-slabs` L4297–4299, the fold
`D(m/2, m, n) → D(m/2, m, c')`, L4517–4523): the standard link slab operator in the transverse
seams of `rot D(a, b, c)` read at `x₀ + k e₁` is the one in those of `rot D(a, b, c')` read at
`x₀` (`readLinkField_diagTorusRotSeam_sameSlab`), for every matrix `P` and insertion `G`; in
particular their Schatten norms agree. -/
theorem axisLinkSlabOp_diagTorusRot_sameSlab (h₁ : S ≤ diagTorusRot a b c)
    (h₂ : S ≤ diagTorusRot a b c') (ea eb : ℤ) (x₀ : PlaneCylinder S) (k : ℤ)
    (P : Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ
      Fin 2)) (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ
        Fin 2)) ℂ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)) :
    axisLinkSlabOp hS hfin r ht w ρ M (readLinkField (planeProj h₁)
        (x₀ + planeCylinderHom S (k • Pi.single 0 1)) (diagTorusRotSeam a b c ea eb)) P G =
      axisLinkSlabOp hS hfin r ht w ρ M (readLinkField (planeProj h₂) x₀
        (diagTorusRotSeam a b c' ea eb)) P G := by
  rw [readLinkField_diagTorusRotSeam_sameSlab h₁ h₂ ea eb x₀ k]

end Three

/-! ### Witnesses at the printed scale `h = 18`, `m = 72`, odd side `n = 73` -/

section Witness

/-- **SAME-SLAB for the second fold at `n = 73`, `m = 72`** (`a = 36`): on the cross-section
`⟨36 e₋, 73 e₃⟩` of `D'(36, 73, 73)` along `ℓ₊`, its background read at `x₀ + j e₊` is the
background of `D(36, 72, 73)` read at `x₀` (`isSection_diagTorus_diagPlus_anySide`). -/
theorem readLinkField_diagTorus_diagPlus_sameSlab_seventyThree
    (x₀ : PlaneCylinder (planeSection (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))
      diagPlusNormal)) (j : ℤ) :
    readLinkField (planeProj (fun _ hv ↦ (mem_planeSection.1 hv).1 :
        planeSection (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ)) diagPlusNormal ≤
          diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ)))
        (x₀ + j • planeCylinderHom _ diagPlusNormal) (diagTorusBackground 36 73 73 1 0 1) =
      readLinkField (planeProj (le_of_isSection (isSection_diagTorus_diagPlus_anySide
        ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ)))) x₀
        (diagTorusBackground 36 72 73 1 0 1) :=
  readLinkField_diagTorus_diagPlus_sameSlab _ _ 1 1 x₀ j

/-- **SAME-SLAB for the third fold at `n = 73`, `m = 72`** (`a = 36`, `b = 72`): on the
cross-section of `rot D(36, 72, 73)` along `y₁`, its transverse seams read at `x₀ + k e₁` are those
of `rot D(36, 72, 72) = rot D_m` read at `x₀` (`planeSection_diagTorusRot_le`). -/
theorem readLinkField_diagTorusRotSeam_sameSlab_seventyThree
    (x₀ : PlaneCylinder (planeSection (diagTorusRot 36 72 73) axisNormal)) (k : ℤ) :
    readLinkField (planeProj (fun _ hv ↦ (mem_planeSection.1 hv).1 :
        planeSection (diagTorusRot 36 72 73) axisNormal ≤ diagTorusRot 36 72 73))
        (x₀ + planeCylinderHom _ (k • Pi.single 0 1)) (diagTorusRotSeam 36 72 73 1 1) =
      readLinkField (planeProj (planeSection_diagTorusRot_le (c' := 72)))
        x₀ (diagTorusRotSeam 36 72 72 1 1) :=
  readLinkField_diagTorusRotSeam_sameSlab _ _ 1 1 x₀ k

end Witness

end AbelianGauge
