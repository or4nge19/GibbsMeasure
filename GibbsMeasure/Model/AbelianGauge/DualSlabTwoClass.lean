/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualSlabClassShift
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferSigmaCongrRight

/-!
# The slab from the class `0` to the class `0` does not see the offset of the class `1`

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299: the slab operator depends on the two levels of the slab, not on the class system that
presents a chain. In the two-class systems `twoClassOfs ε` (offsets `0`, `ε`) the slab from
the class `0` to the class `0` has the same levels for every `ε`; its dual slab operators in
`twoClassOfs ε` and in `twoClassOfs ε'` act on different spaces (the class `1` has the offsets
`ε`, `ε'`) and have the same Schatten norms at every exponent
(`schattenNorm_dualSlabOp_twoClassOfs_zero_zero`, for `ε = ε' + h u`): the two disjoint unions of
dual mirror spaces are related class by class, the class `0` by the identity and the class `1` by
the translation by `u` (`twoClassMirrorShift`, `twoClassModeShift`), and the block kernel of the
slab is the same term in both
(`MeasureTheory.schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongrRight`).

Use: the regular slabs of the one-step chain of `C(n)` along `ℓ₋` (first fold of
`prop:fold-any-side`, L4496–4503) are presented in `twoClassOfs ε`, `ε = (h + s) mod 2`, while the
fold of `D'(m/2, n, n)` is presented in `twoClassOfs 0`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 `eq:slab-operator`; archived `QED3/OLD/` §10.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

section TwoClass

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {ε ε' : ℤ} {u : X}

/-- **The dual mirror variables of `twoClassOfs ε'` and of `twoClassOfs ε`, class by class**:
the class `0` (offset `0` in both) is the same, the class `1` (offsets `ε'` and `ε = ε' + h u`)
is read through the translation by `u` (`dualMirrorShift`). -/
noncomputable def twoClassMirrorShift (hu : ε = ε' + h u) :
    ∀ c : Fin 2, DualMirrorVar p hfin (twoClassOfs ε') c ≃ᵐ
      DualMirrorVar p hfin (twoClassOfs ε) c :=
  Fin.cases (motive := fun c ↦ DualMirrorVar p hfin (twoClassOfs ε') c ≃ᵐ
      DualMirrorVar p hfin (twoClassOfs ε) c) (MeasurableEquiv.refl _) fun i ↦
    dualMirrorShift p hfin (twoClassOfs ε') (twoClassOfs ε) (u := u) (c := i.succ)
      (c' := i.succ) (by obtain rfl := Subsingleton.elim i 0; exact hu)

theorem twoClassMirrorShift_zero (hu : ε = ε' + h u) :
    twoClassMirrorShift p hfin hu 0 = MeasurableEquiv.refl _ :=
  rfl

/-- **The class-by-class relabeling of the dual mirror variables is measure preserving**
(`measurePreserving_dualMirrorShift` on the class `1`). -/
theorem measurePreserving_twoClassMirrorShift (hu : ε = ε' + h u) (c : Fin 2) :
    MeasurePreserving (twoClassMirrorShift p hfin hu c)
      (dualMirrorMeasure p hfin r (twoClassOfs ε') c)
      (dualMirrorMeasure p hfin r (twoClassOfs ε) c) := by
  cases c using Fin.cases with
  | zero => exact MeasurePreserving.id _
  | succ i => exact measurePreserving_dualMirrorShift p hfin r _ _ _

variable (h m) (Sp : Type*)

/-- **The Fock blocks of `twoClassOfs ε'` and of `twoClassOfs ε`, class by class**: the class `0`
is the same, the crossing modes of the class `1` are translated by `u` (`chainModeShift`). -/
def twoClassModeShift (hu : ε = ε' + h u) :
    ∀ c : Fin 2, Finset (chainMode h m Sp (twoClassOfs ε' c) ×ₗ Fin 2) ≃
      Finset (chainMode h m Sp (twoClassOfs ε c) ×ₗ Fin 2) :=
  Fin.cases (motive := fun c ↦ Finset (chainMode h m Sp (twoClassOfs ε' c) ×ₗ Fin 2) ≃
      Finset (chainMode h m Sp (twoClassOfs ε c) ×ₗ Fin 2)) (Equiv.refl _) fun i ↦
    Equiv.finsetCongr (modeCongr (chainModeShift h m Sp (u := u) (o := twoClassOfs ε' i.succ)
      (o' := twoClassOfs ε i.succ) (by obtain rfl := Subsingleton.elim i 0; exact hu)))

theorem twoClassModeShift_zero (hu : ε = ε' + h u) :
    twoClassModeShift h m Sp hu 0 = Equiv.refl _ :=
  rfl

variable {h m Sp} [DecidableEq X] [DecidableEq Sp]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) [∀ k, Fintype (keySite h m Sp k)]
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode h m Sp (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode h m Sp (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode h m Sp (twoClassOfs ε' c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode h m Sp (twoClassOfs ε' c) ×ₗ Fin 2))]
  [∀ o H, Fintype (chainBlockSite h m Sp o H)]

/-- **The slab from the class `0` to the class `0` does not see the offset of the class `1`**
([LP1] `prop:unequal-slabs`, proof L4297–4299): for `ε = ε' + h u`, the dual slab operators of the
slab of step `v` from the class `0` to the class `0` in `twoClassOfs ε'` and in `twoClassOfs ε`
(the same levels `0` and `H`; operators on two different disjoint unions of dual mirror spaces)
have the same Schatten norms at every exponent, for every background `τ`, weights `β`, `α`, upper
matrix `P`, split `θ` and Grassmann insertion `G`: the block kernel is the same term, the class `1`
is carried along by the translation by `u`
(`MeasureTheory.schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongrRight`). -/
theorem schattenNorm_dualSlabOp_twoClassOfs_zero_zero (hu : ε = ε' + h u) {H : ℤ} (v : X)
    (hH : H = h v + twoClassOfs ε 0) (hgap : twoClassOfs ε 0 < H)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β α : chainMode h m Sp (twoClassOfs ε 0) ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp (twoClassOfs ε 0) ×ₗ Fin 2))
      (Finset (chainMode h m Sp (twoClassOfs ε 0) ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (twoClassOfs ε 0) H ×ₗ Fin 2 → ℂ)) (e : ℝ) :
    (dualSlabOp h m p hfin r γ w ρ M (twoClassOfs ε') 0 0 v hH hgap τ β α P θ G).schattenNorm e =
      (dualSlabOp h m p hfin r γ w ρ M (twoClassOfs ε) 0 0 v hH hgap τ β α P θ G).schattenNorm
        e := by
  have key := schattenNorm_transferOp_sigmaKernel_eq_of_sigmaCongrRight
    (ν := interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
      (Measure.count : Measure ℤ) (twoClassOfs ε 0) H)
    (dualMirrorMeasure p hfin r (twoClassOfs ε)) (dualMirrorMeasure p hfin r (twoClassOfs ε'))
    (twoClassMirrorShift p hfin hu) (measurePreserving_twoClassMirrorShift p hfin r hu)
    (twoClassModeShift h m Sp hu) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ norm_one)
    (fun _ _ ↦ norm_one) (a := 0) (b := 0)
    (E := fun z y z' ↦ Matrix.of fun I I' ↦
      dualSlabEntry h m p hfin r γ w ρ M v hH hgap τ β α P θ G z y z' I I')
    (E' := fun z y z' ↦ Matrix.of fun I I' ↦
      dualSlabEntry h m p hfin r γ w ρ M v hH hgap τ β α P θ G z y z' I I')
    (fun z y z' K K'' ↦ ((mul_one _).trans (one_mul _)).symm) e
  exact key

end TwoClass

/-! ### Witness along `ℓ₋`: the offsets `(0, 1)` and `(0, 0)` -/

section Witness

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- The class `1` of `twoClassOfs 1` is the class `1` of `twoClassOfs 0` read at the base point
moved by `e₁` (height `1` along `ℓ₋`). -/
theorem one_eq_zero_add_planeHeight_single :
    (1 : ℤ) = 0 + planeHeight hS (planeCylinderHom S (Pi.single 0 1)) := by
  rw [planeHeight_single_diagMinus, zero_add]
  rfl

/-- The step `4 e₁` of a slab of height `4` from the class `0` to the class `0`. -/
theorem four_eq_planeHeight_four_single_add_twoClassOfs :
    (4 : ℤ) = planeHeight hS ((4 : ℤ) • planeCylinderHom S (Pi.single 0 1)) + twoClassOfs 1 0 := by
  rw [map_zsmul, planeHeight_single_diagMinus]
  rfl

variable (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {Sp : Type*} [DecidableEq Sp] (γ : Fin 3 → Matrix Sp Sp ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal Sp k)]
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs 1 c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs 1 c) ×ₗ Fin 2))]
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs 0 c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs 0 c) ×ₗ Fin 2))]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H)]

/-- **The slab `0 → 0` of height `4` along `ℓ₋` in `twoClassOfs 0` and in `twoClassOfs 1`** (a
slab of even height `4` presented in the class system of an exceptional slab of odd height,
`ε = 1`, step `4 e₁`): equal Schatten norms at every exponent, for every background, weights,
upper matrix, split and insertion. -/
theorem schattenNorm_dualSlabOp_twoClassOfs_zero_zero_diagMinus
    (τ : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (β α : chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs 1 0) ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs 1 0) ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs 1 0) ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (twoClassOfs 1 0) 4 →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs 1 0) 4 ×ₗ
        Fin 2 → ℂ)) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M (twoClassOfs 0)
        0 0 ((4 : ℤ) • planeCylinderHom S (Pi.single 0 1))
        (four_eq_planeHeight_four_single_add_twoClassOfs hS) (by decide) τ β α P θ
        G).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M
        (twoClassOfs 1) 0 0 ((4 : ℤ) • planeCylinderHom S (Pi.single 0 1))
        (four_eq_planeHeight_four_single_add_twoClassOfs hS) (by decide) τ β α P θ
        G).schattenNorm e :=
  schattenNorm_dualSlabOp_twoClassOfs_zero_zero (planeCylinderHom S) hfin r γ w ρ M
    (one_eq_zero_add_planeHeight_single hS) _ _ _ τ β α P θ G e

end Witness

end AbelianGauge
