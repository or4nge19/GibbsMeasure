/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualSlabClassShift
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusOddSlab

/-!
# SAME-SLAB for the first fold: the exceptional slab of `C(n)` and the slab of `D'(a, n, n)`

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299 ("the boundary spaces and `𝔖[G_j]` depend on the cross-section and the two endpoints,
not on the torus used to close a chain"), at the exceptional slab of the first fold of
`prop:fold-any-side` (L4496–4503). The one-step chain of `C(n)` along `ℓ₋` presents all its levels
in the class `0` of `twoClassOfs ε`; its exceptional slab (step `v`, height `h + s`, odd when `n`
is odd) runs from the class `0` to the class `0`. The fold of `D'(k₁(h + s), n, n)` presents the
same slab from the class `0` to the class `1` (offsets `0`, `ε`), step `v'` with
`planeHeight (v - v') = ε`. The two slab operators have the same Schatten norms:

* `slabCross_one_modeCongr_chainModeShift`, `planeRoot_modeCongr_chainModeShift`: the crossing
  coefficients in the trivial field, hence the weights `√|c|`, are invariant under the translation
  of the modes by any `u` (`chamberDirac_translate`);
* `twoClassOfs_swap_eq_add_of_planeHeight`: the swap of the two classes is a class shift by `u`
  of height `ε`;
* `schattenNorm_dualSlabOp_cubicTorus_classShift`: GAUGE-ODD/COV
  (`schattenNorm_dualSlabOp_cubicTorus_eq_diagTorus`, the background of `C(n)` against that of
  `D'(a, n, n)`) and CLASS-SHIFT (`schattenNorm_dualSlabOp_classShift`, the upper level re-based
  by `u = v - v'`).

The regular slabs (cross-system: `twoClassOfs ε` against the fold of `D'(m/2, n, n)` in
`twoClassOfs 0`) and the closing slab are the rest of SAME-SLAB for the first fold.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2; archived `QED3/OLD/` §10 (`prop:unequal-slabs`, `prop:fold-any-side`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) [DecidableEq X] {Sp : Type*} [DecidableEq Sp]
  (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The crossing coefficients in the trivial field are invariant under the translation of the
modes by any `u`** (any height; `chamberDirac_translate` in the trivial field). -/
theorem slabCross_one_modeCongr_chainModeShift {u : X} {o' o'' : ℤ} (ho : o'' = o' + h u)
    (v : X) (q : chainMode h m Sp o' ×ₗ Fin 2) :
    slabCross h m p γ w ρ M (fun _ ↦ 1) v (modeCongr (chainModeShift h m Sp ho) q) =
      slabCross h m p γ w ρ M (fun _ ↦ 1) v q := by
  have hT : ∀ a b : (X × SignedPerm (Fin (n + 1))) × Sp,
      chamberDirac p γ w ρ M (fun _ ↦ 1) (((a.1.1 + u, a.1.2), a.2))
          (((b.1.1 + u, b.1.2), b.2)) = chamberDirac p γ w ρ M (fun _ ↦ 1) a b := fun a b ↦ by
    have e := congrFun (congrFun (chamberDirac_translate p γ w ρ M
      (fun _ : CubicalCell X (Fin (n + 1)) 1 ↦ (1 : Circle)) u) a) b
    exact e.symm
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  have h1 : ∀ z : (X × SignedPerm (Fin (n + 1))) × Sp,
      siteAdd (((z.1.1 + u, z.1.2), z.2)) v = (((siteAdd z v).1.1 + u, (siteAdd z v).1.2),
        (siteAdd z v).2) := fun z ↦ by
    simp only [siteAdd, Prod.mk.injEq, and_true]
    abel
  simp only [slabCross, ExteriorAlgebra.crossCoeff, modeCongr_toLex, chainModeShift_toLex,
    ofLex_toLex]
  rw [coe_keySiteShift, coe_keySiteShift, h1, h1, hT, hT]
  rfl

end AffineSignedPerm

namespace AbelianGauge

section SameSlab

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)

/-- **The weights `√|c|` of the crossing modes are invariant under the translation of the modes**
by any `u` (`slabCross_one_modeCongr_chainModeShift`), between two classes of two class
systems. -/
theorem planeRoot_modeCongr_chainModeShift {O O' : Type*} (ofs : O → ℤ) (ofs' : O' → ℤ) {o : O}
    {o' : O'} {u : PlaneCylinder S} (ho : ofs' o' = ofs o + planeHeight hS u)
    (q : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (ofs o) ×ₗ Fin 2) :
    planeRoot hS w ρ M ofs' o' (modeCongr (chainModeShift _ _ _ ho) q) =
      planeRoot hS w ρ M ofs o q := by
  simp only [planeRoot]
  rw [slabCross_one_modeCongr_chainModeShift]

omit [DecidableEq (PlaneCylinder S)] in
/-- **The swap of the two classes of `twoClassOfs ε` is a class shift by any `u` of height `ε`**:
the class `0` is the class `1` read at the base point moved by `u`, the class `1` the class `0`
read at the base point moved by `-u`. -/
theorem twoClassOfs_swap_eq_add_of_planeHeight (ε : ℤ) {u : PlaneCylinder S}
    (hu : planeHeight hS u = ε) (c : Fin 2) :
    twoClassOfs ε (Equiv.swap 0 1 c) = twoClassOfs ε c + planeHeight hS (![u, -u] c) := by
  fin_cases c
  · change ε = 0 + planeHeight hS u
    rw [hu, zero_add]
  · change (0 : ℤ) = ε + planeHeight hS (-u)
    rw [map_neg, hu, add_neg_cancel]

variable (n a : ℕ) (hSC : S ≤ cubicTorus (n : ℤ)) (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)] (ε : ℤ)
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

/-- **SAME-SLAB for the exceptional slab of the first fold** ([LP1] `prop:unequal-slabs`, proof
L4297–4299; `prop:fold-any-side` L4496–4503, the exceptional slab of `C(n)` and the slab of
`D'(a, n, n)`, `a = k₁(h + s)`, at every side `n`, odd included): along `ℓ₋` in the class system
`twoClassOfs ε`, the slab of step `v` from the class `0` to the class `0` in the background of
`C(n)` read at `x₀` and the slab of step `v'` from the class `0` to the class `1` in the background
of `D'(a, n, n)` read at `x₀`, with `planeHeight (v - v') = ε`, the weights `-j_σ √|c|` below and
`√|c|` above, the matrix `1`, the split `1/4` and the same photon insertion `Y`, have the same
Schatten norms at every exponent (GAUGE-ODD/COV `schattenNorm_dualSlabOp_cubicTorus_eq_diagTorus`,
CLASS-SHIFT `schattenNorm_dualSlabOp_classShift` with the swap of the classes and `u = v - v'`). -/
theorem schattenNorm_dualSlabOp_cubicTorus_classShift [NeZero n] [NeZero a] (x₀ : PlaneCylinder S)
    {H : ℤ} (v v' : PlaneCylinder S) (hvv : planeHeight hS (v - v') = ε)
    (hH : H = planeHeight hS v + twoClassOfs ε 0) (hH' : H = planeHeight hS v' + twoClassOfs ε 1)
    (hgap : twoClassOfs ε 0 < H)
    [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H)]
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 0) H → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 0 v hH hgap
        (readLinkField (planeProj hSC) x₀ (axisCoordSeam 0 (cubicTorus_dvd n 0) *
          axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2)))
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1 v' hH' hgap
        (readLinkField (planeProj hSD) x₀ (diagTorusBackground a n n 1 0 1))
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e := by
  rw [schattenNorm_dualSlabOp_cubicTorus_eq_diagTorus n a hSC hS hSD hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) x₀ 0 0 v hH hgap _ _ 1
    (fun d ↦ by rw [Matrix.mul_one, Matrix.one_mul]) _ Y e]
  have hsh := twoClassOfs_swap_eq_add_of_planeHeight hS ε hvv
  have key := schattenNorm_dualSlabOp_classShift (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) (κ := Equiv.swap 0 1) hsh (c := 0)
    (b := 0) v v' (by change v = v' + (v - v'); abel) hH hH' hgap
    (readLinkField (planeProj hSD) x₀ (diagTorusBackground a n n 1 0 1))
    (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 0)
    (planeRoot hS w ρ M (twoClassOfs ε) (Equiv.swap 0 1 0))
    (fun q ↦ planeRoot_modeCongr_chainModeShift hS w ρ M _ _ (hsh 0) q) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ 1 / 4) (fun _ ↦ rfl) (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) e
  rw [fockWeight_one, fockWeight_one] at key
  exact key

end SameSlab

/-! ### Witness: the exceptional slab of odd height `5` at the odd side `n = 7` -/

section Witness

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- The step `2 m₋ + e₁` of the exceptional slab of height `5` (`= 2 · 2 + 1`) to the class `0`
of `twoClassOfs 1`. -/
theorem planeHeight_two_diagMinus_add_single :
    (5 : ℤ) = planeHeight hS ((2 : ℤ) • planeCylinderHom S diagMinusNormal +
      planeCylinderHom S (Pi.single 0 1)) + twoClassOfs 1 0 := by
  rw [map_add, planeHeight_zsmul_diagMinusNormal, planeHeight_single_diagMinus]
  rfl

/-- The step `2 m₋` of the fold slab of `D'(5, 7, 7)` to the class `1` (offset `1`) of
`twoClassOfs 1`: height `5`. -/
theorem planeHeight_two_diagMinus_twoClassOfs_one :
    (5 : ℤ) = planeHeight hS ((2 : ℤ) • planeCylinderHom S diagMinusNormal) + twoClassOfs 1 1 := by
  rw [planeHeight_zsmul_diagMinusNormal]
  rfl

/-- The two steps differ by `e₁`, of height `1 = ε`. -/
theorem planeHeight_sub_two_diagMinus :
    planeHeight hS (((2 : ℤ) • planeCylinderHom S diagMinusNormal +
      planeCylinderHom S (Pi.single 0 1)) - (2 : ℤ) • planeCylinderHom S diagMinusNormal) = 1 := by
  rw [add_sub_cancel_left, planeHeight_single_diagMinus]
  rfl

/-- The cross-section `⟨7 e₊, 7 e₃⟩` of `C(7)` along `ℓ₋` lies in `D'(5, 7, 7)`. -/
theorem planeSection_cubicTorus_seven_le_diagTorus :
    planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal ≤
      diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ) := fun v hv ↦
  ((isSection_cubicTorus_diagMinus_anySide ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) v).1 hv).1

variable (hS7 : ∀ v ∈ planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal,
    diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS7 ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder (planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal))]
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder (planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ
      Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ
      Fin 2))]
  [Fintype (chainBlockSite (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 0) 5)]

/-- **SAME-SLAB for the exceptional slab at the odd side `n = 7`** (the instance of
`schattenNorm_dualSlabOp_cubicTorus_classShift`; [LP1] `prop:fold-any-side` L4496–4503 with an
exceptional slab of odd height `h + s = 5`, the slab of `D'(5, 7, 7)` of S50's witness): the slab of
`C(7)` of step `2 m₋ + e₁` from the class `0` to the class `0` and the slab of `D'(5, 7, 7)` of
step `2 m₋` from the class `0` to the class `1` (offset `1`) have the same Schatten norms at every
exponent, for every photon insertion. -/
theorem schattenNorm_dualSlabOp_cubicTorus_classShift_seven
    (Y : SlabCellVar (fun i ↦ planeCylinderHom _ (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs 1 0) 5 → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS7) diagMinusNormal (planeCylinderHom _) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 1) 0 0
        ((2 : ℤ) • planeCylinderHom _ diagMinusNormal + planeCylinderHom _ (Pi.single 0 1))
        (planeHeight_two_diagMinus_add_single hS7) (by decide)
        (readLinkField (planeProj (fun _ hv ↦ (mem_planeSection.1 hv).1))
          (planeCylinderHom _ (Pi.single 0 1)) (axisCoordSeam 0 (cubicTorus_dvd 7 0) *
            axisCoordSeam 1 (cubicTorus_dvd 7 1) * axisCoordSeam 2 (cubicTorus_dvd 7 2)))
        (planeSign hS7 w ρ M (twoClassOfs 1) 0) (planeRoot hS7 w ρ M (twoClassOfs 1) 0) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS7) diagMinusNormal (planeCylinderHom _) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 1) 0 1
        ((2 : ℤ) • planeCylinderHom _ diagMinusNormal)
        (planeHeight_two_diagMinus_twoClassOfs_one hS7) (by decide)
        (readLinkField (planeProj planeSection_cubicTorus_seven_le_diagTorus)
          (planeCylinderHom _ (Pi.single 0 1)) (diagTorusBackground 5 7 7 1 0 1))
        (planeSign hS7 w ρ M (twoClassOfs 1) 0) (planeRoot hS7 w ρ M (twoClassOfs 1) 1) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e :=
  schattenNorm_dualSlabOp_cubicTorus_classShift hS7 w ρ M 7 5
    (fun _ hv ↦ (mem_planeSection.1 hv).1) planeSection_cubicTorus_seven_le_diagTorus hfin r 1
    (planeCylinderHom _ (Pi.single 0 1)) _ _ (planeHeight_sub_two_diagMinus hS7) _ _ _ Y e

end Witness

end AbelianGauge
