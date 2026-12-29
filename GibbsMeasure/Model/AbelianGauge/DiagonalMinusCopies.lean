/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSlab
public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusDictionary

/-!
# The copies across `ℓ₋` read on the slabs of the two-class chain

The reflection half of the dictionary between the folds across `ℓ₋` of the operation
`C(n) → D'(n/2, n, n)` (`norm_chamberFunctional_cubicTorus_diagMinus_sq_le`) and the source's
copies `G^{[κ']}` (QED3.tex 31a47c5 L2025–2030): the reflection of the cylinder along `ℓ₋` in a
plane `j` projects to the diagonal mirror `ℓ₋ = k` of `D(a, b, c)`, and the reflection of a
placed slab insertion is the reflected insertion placed on the mirror slab.

* **The mirror read on the cylinder** (`planeSlabRefl_diagMinus_dirs_eq`,
  `planeSlabRefl_diagMinus_sign_eq`, `planeProj_planeSlabRefl_add_diagMinus`): the reflection
  `planeSlabRefl j` (`h ∘ θ = 2j - h`) has the directions and signs of the diagonal mirror of
  `D(a, b, c)` (`e₁ ↔ e₂`, signs `1`), and for `s' = θ₀ s + (k - j) m`,
  `π (θ_j x + s') = θ_k (π (x + s))`, `θ_k` the mirror `x₁ - x₂ = k`; at the two-class chain
  `s = [e₁]`, `j = b + ε`, `k = 2b + 1 + ε` gives `s' = [e₁] + b m`
  (`planeRefl_single_zero_add_diagMinus`).
* **The diagonal reflection read on the slabs** (`coe_diagReflectAutAt_apply_of_readSlab`;
  [QED3] `eq:reg-grassmann-reflection`, QED3.tex 31a47c5 L1136): if `G` is `f` of the slab
  `[o, H]` at `s` placed at `s`, `o + H' = H + o' = 2j`, then `Θ_k G` (`diagReflectAutAt`) is
  `Θ_J (f ∘ μ)` of the slab `[o', H']` at `s'` placed at `s'`, `J = γ_{m̂}`
  (`coe_reflectAut_apply_of_readSlab`).

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-cells` (L2018–2030), `eq:slab-three-untwistings`
  (L2133–2141).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

/-- The normal `e₁ - e₂` of `ℓ₋` is the normal of the diagonal mirrors `MirrorHeight.diagonalOf`. -/
theorem diagMinusNormal_eq_single_add_single_neg_one :
    diagMinusNormal = (Pi.single 0 1 + Pi.single 1 (-1) : Fin 3 → ℤ) := by
  funext i
  fin_cases i <;> rfl

/-! ### The diagonal mirror read on the cylinder along `ℓ₋` -/

section MinusMirror

variable {a b c : ℕ} [NeZero a] {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

open Classical in
/-- The reflections in `ℓ₋` of the cylinder (in any plane) and of `D(a, b, c)` (in any mirror)
have the same directions, `e₁ ↔ e₂`. -/
theorem planeSlabRefl_diagMinus_dirs_eq (j k : ℤ) :
    (planeSlabRefl diagMinusNormal_dvd_two hS j).dirs =
      (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
        (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c)
          k).toChamberSplit.refl.dirs :=
  planeRefl_diagMinus_dirs hS

open Classical in
/-- The reflections in `ℓ₋` of the cylinder and of `D(a, b, c)` have the signs `1`. -/
theorem planeSlabRefl_diagMinus_sign_eq (j k : ℤ) :
    (planeSlabRefl diagMinusNormal_dvd_two hS j).sign =
      (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
        (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c)
          k).toChamberSplit.refl.sign :=
  planeRefl_diagMinus_sign hS

open Classical in
include hSec in
/-- **The reflection of the cylinder in the plane `j`, read at the mirror point, is the diagonal
mirror `x₁ - x₂ = k` of `D(a, b, c)`**: for `s' = θ₀ s + (k - j) m` (`θ₀ = planeRefl`,
`m = e₁ - e₂`), `π (θ_j x + s') = θ_k (π (x + s))`; both are `y ↦ y ∘ (1 2) + k m` on
representatives (`diagRefl_mk`). -/
theorem planeProj_planeSlabRefl_add_diagMinus (j k : ℤ) {s s' : PlaneCylinder S}
    (hs' : (planeRefl diagMinusNormal_dvd_two hS).toFun s +
      (k - j) • planeCylinderHom S diagMinusNormal = s') (x : PlaneCylinder S) :
    planeProj (le_of_isSection hSec) ((planeSlabRefl diagMinusNormal_dvd_two hS j).toFun x + s') =
      (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
        (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c)
          k).toChamberSplit.refl.toFun (planeProj (le_of_isSection hSec) (x + s)) := by
  subst hs'
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    induction s using QuotientAddGroup.induction_on with
    | H t =>
      change ((SignedPerm.reflection diagMinusNormal diagMinusNormal_dvd_two • y +
          j • diagMinusNormal + (SignedPerm.reflection diagMinusNormal diagMinusNormal_dvd_two •
            t + (k - j) • diagMinusNormal) : Fin 3 → ℤ) :
              (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) =
        diagRefl 0 1 k _ ((y + t : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
      rw [diagRefl_mk, SignedPerm.reflection_smul (R := ℤ), SignedPerm.reflection_smul (R := ℤ)]
      congr 1
      funext i
      fin_cases i <;>
        simp [diagMinusNormal, dotProduct, Fin.sum_univ_three, Equiv.swap_apply_def,
          Matrix.vecHead, Matrix.vecTail] <;> omega

/-- **The mirror point of the two-class chain** (the witness of `hs'` in
`planeProj_planeSlabRefl_add_diagMinus` and `coe_diagReflectAutAt_apply_of_readSlab` at the folds
of `norm_chamberFunctional_cubicTorus_diagMinus_sq_le`): from `s = [e₁]` (height `1`), the
reflection in the plane `j = b + ε` read at the mirror `x₁ - x₂ = 2b + 1 + ε` lands at the base
point `[e₁] + b m` of the second slab, `θ₀ [e₁] + (b + 1) m = [e₁] + b m`. -/
theorem planeRefl_single_zero_add_diagMinus (b ε : ℤ) :
    (planeRefl diagMinusNormal_dvd_two hS).toFun (planeCylinderHom S (Pi.single 0 1)) +
        ((2 * b + 1 + ε) - (b + ε)) • planeCylinderHom S diagMinusNormal =
      planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal := by
  rw [planeRefl_toFun_eq_sub, planeHeight_single_diagMinus,
    show diagMinusNormal 0 = 1 from rfl, show 2 * b + 1 + ε - (b + ε) = b + 1 by ring, add_zsmul,
    one_zsmul]
  abel

end MinusMirror

/-! ### The diagonal reflection of a placed slab insertion -/

section MinusReflectRead

variable {a b c : ℕ} [NeZero a] {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] (r : ℝ)
  [DecidableEq (PlaneCylinder S)] {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)] {γ : Fin 3 → Matrix Sp Sp ℂ}
  (hγ : ∀ μ, (γ μ).IsHermitian) (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
include hSec in
/-- **The diagonal reflection of a placed slab insertion of `D(a, b, c)`** (the reflection `Θ₋`
of the source's copies `G^{[κ']}` across `ℓ₋`, QED3.tex 31a47c5 L2025–2030, read on the slabs;
`eq:reg-grassmann-reflection` L1136): if `G` is `f` of the slab `[o, H]` at `s` placed at `s`
(injectively), `o + H' = H + o' = 2j`, then `Θ_k G` (`diagReflectAutAt`, the mirror `x₁ - x₂ = k`)
is `Θ_J (f ∘ μ)` of the slab `[o', H']` at `s' = θ₀ s + (k - j) m` placed at `s'`: `μ` the
reflected variables of `planeSlabRefl j`, `Θ_J = slabReflectIns` at `J = γ_{m̂}`, `m = e₁ - e₂`
(`coe_reflectAut_apply_of_readSlab`, `planeProj_planeSlabRefl_add_diagMinus`). -/
theorem coe_diagReflectAutAt_apply_of_readSlab {δ j k o H o' H' : ℤ} (hoH : o + H' = 2 * j)
    (hHo : H + o' = 2 * j) [Finite (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H)]
    [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp o' H')] {s s' : PlaneCylinder S}
    (hs' : (planeRefl diagMinusNormal_dvd_two hS).toFun s +
      (k - j) • planeCylinderHom S diagMinusNormal = s')
    (hq : Set.InjOn (chamberProj (planeProj (le_of_isSection hSec)) s)
      (stdChamberBlock (planeHeight hS) diagMinusNormal o H))
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ×ₗ Fin 2 → ℂ)}
    {G : ConfigEven Sp (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) r}
    (hG : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single i 1)) (1 + 1)),
      (G ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
        (c : ℤ))) (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ↦
            (chamberProj (planeProj (le_of_isSection hSec)) s y.1.1, y.1.2)))
          (f (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ s o H
            (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3)
              (1 + 1) → ℤ)))))
    (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
      (Pi.single i 1)) (1 + 1)) :
    (diagReflectAutAt (Γ := diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (m := a) (by decide)
        (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) (r := r) hγ hγγ k G
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          (c : ℤ))) (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o' H' ↦
            (chamberProj (planeProj (le_of_isSection hSec)) s' y.1.1, y.1.2)))
        (slabReflectIns diagMinusNormal_dvd_two
          (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS j)
          (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS j) Sp
          (spinMatrix γ (unitNormal diagMinusNormal)) hoH ((add_comm o' H).trans hHo)
          (f (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS j) r
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS j) hoH hHo
            (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ s' o' H'
              (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3)
                (1 + 1) → ℤ)))))) := by
  have e : diagReflectAutAt (Γ := diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (m := a) (by decide)
      (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) (r := r) hγ hγγ k =
      (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
        (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c)
          k).toChamberSplit.refl.reflectAut diagMinusNormal_dvd_two hγ hγγ :=
    LatticeReflection.reflectAut_congr_normal _ hγ hγγ
      diagMinusNormal_eq_single_add_single_neg_one.symm _ diagMinusNormal_dvd_two
  rw [e]
  exact coe_reflectAut_apply_of_readSlab (planeSlabRefl_diagMinus_dirs_eq hS j k)
    (planeSlabRefl_diagMinus_sign_eq hS j k)
    (fun x ↦ planeProj_planeSlabRefl_add_diagMinus hSec hS j k hs' x)
    diagMinusNormal_dvd_two (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS j)
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS j) Sp r hγ hγγ (fun _ ↦ rfl) hoH hHo
    hoH ((add_comm o' H).trans hHo) hq hG A z

end MinusReflectRead

end AbelianGauge
