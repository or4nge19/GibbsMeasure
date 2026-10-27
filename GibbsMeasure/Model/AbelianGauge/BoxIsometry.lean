/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxReduction
public import GibbsMeasure.Specification.RandomField.ArrayTilt

/-!
# The reduction to two layers transported by a lattice isometry

[LP1, thm:diag-polynomial-reduction] holds "for every fixed lattice isometry `g`": the exact
identities of the reduction are transported by the covariance of the functional, and the
transported `O(t)` estimate is evaluated on the original tori with their original tilts. No
invariance of the tori or of the tilts under `g` is used.

* `LatticeIsometry.expPullback`, `pairing_expPullback_pullback`: the exponents pull back with the
  fields; `LatticeIsometry.tiltPull`, `exp_lift_tiltPull_apply`: so do the character expressions
  of the tilt.
* `LatticeIsometry.chamberFunctional_smul_pullbackConfig`, `LatticeIsometry.tiltedValue_pullback`:
  **the tilted functional is covariant**, `μ_{φ* τ}^{φ* V}(G) = μ_τ^V(ℓ (G ∘ φ*))`.
* `LatticeIsometry.shift_tiltPull_sub`, `l1Norm_shift_tiltPull_sub`: the shifted differences of the
  pulled-back tilt are those of the tilt with the pushed-forward shift.
* `AbelianGauge.reflectedTorus p g`, `AbelianGauge.torusIsometry p g`: a lattice isometry `g` of
  `ℤ^{n+1}` realized on a torus `p` as the translation of the reflected torus `p ∘ R` onto `p`;
  it covers `g` (`torusIsometry_apply`), its cells are those of the carrier's cell action
  `AffineSignedPerm.cellEquiv` (`cellMap_torusIsometry`), and its pullback reads as the carrier's
  field action `AffineSignedPerm.fieldPull` (`pullback_torusIsometry_comp`).
* `AbelianGauge.BoxReducesTo.eventually_norm_sub_le_mul_isometry`: **a box reduction transported by
  `g` is `O(t)`** on the volume sequence, with the shifted-difference bounds and the a priori bounds
  on the original tori; `IsBoxSlab.exists_twoLayer_forall_isometry`:
  [LP1, thm:diag-polynomial-reduction] with its "for every `g`" clause.

The spin part of `g` is a linear intertwiner `(S, S')` (`S S' = 1`, `S γ_v S' = γ_{R v}`), which
exists for every signed permutation in the Pauli doubling (`exists_spinIntertwiner_fromBlocks`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3 (the transport of eq:diag-outer-identity, thm:diag-polynomial-reduction).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

/-! ### Exponents and tilts pulled back along a lattice isometry -/

namespace CubicalCochain.LatticeIsometry

section Exponent

variable {X Y ι ι' : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [LinearOrder ι']
  [Fintype ι] [Fintype ι'] [Fintype X] [Fintype Y] {e : ι → X} {e' : ι' → Y}
  (φ : LatticeIsometry e e')

/-- **The pullback of a finitely supported exponent**, `β ↦ φ* β` on the finite cells: it preserves
the pairing with pulled-back fields (`pairing_expPullback_pullback`). -/
def expPullback (k : ℕ) : (CubicalCell Y ι' k →₀ ℝ) ≃ₗ[ℝ] (CubicalCell X ι k →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ _).trans
    ((φ.pullbackEquiv ℝ k).trans (Finsupp.linearEquivFunOnFinite ℝ ℝ _).symm)

theorem expPullback_apply {k : ℕ} (β : CubicalCell Y ι' k →₀ ℝ) (c : CubicalCell X ι k) :
    φ.expPullback k β c = pullback φ.toFun φ.dirs φ.sign e' k β c := by
  simp [expPullback, Finsupp.linearEquivFunOnFinite_symm_apply]
  rfl

/-- **`⟨φ* β, φ* F⟩ = ⟨β, F⟩`.** -/
theorem pairing_expPullback_pullback {k : ℕ} (β : CubicalCell Y ι' k →₀ ℝ)
    (F : CubicalCell Y ι' k → ℝ) :
    RandomField.pairing (φ.expPullback k β) (pullback φ.toFun φ.dirs φ.sign e' k F) =
      RandomField.pairing β F := by
  rw [RandomField.pairing_eq_sum, RandomField.pairing_eq_sum]
  simp only [expPullback_apply]
  exact φ.sum_pullback_mul_pullback (fun c ↦ β c) F

/-- **`⟨φ* β, F⟩ = ⟨β, (φ*)⁻¹ F⟩`.** -/
theorem pairing_expPullback {k : ℕ} (β : CubicalCell Y ι' k →₀ ℝ) (F : CubicalCell X ι k → ℝ) :
    RandomField.pairing (φ.expPullback k β) F =
      RandomField.pairing β ((φ.pullbackEquiv ℝ k).symm F) := by
  conv_lhs => rw [← (φ.pullbackEquiv ℝ k).apply_symm_apply F]
  exact φ.pairing_expPullback_pullback β _

/-- **The pulled-back tilt**: the character expression with the pulled-back exponents. -/
def tiltPull (k : ℕ) (cV : AddMonoidAlgebra ℂ (CubicalCell Y ι' k →₀ ℝ)) :
    AddMonoidAlgebra ℂ (CubicalCell X ι k →₀ ℝ) :=
  AddMonoidAlgebra.mapDomainAddEquiv ℂ (φ.expPullback k).toEquiv cV

/-- **The pulled-back tilt read on a pulled-back field is the tilt.** -/
theorem lift_tiltPull_pullback {k : ℕ} (cV : AddMonoidAlgebra ℂ (CubicalCell Y ι' k →₀ ℝ))
    (F : CubicalCell Y ι' k → ℝ) :
    AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom (φ.tiltPull k cV)
        (pullback φ.toFun φ.dirs φ.sign e' k F) =
      AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F := by
  rw [RandomField.lift_charMonoidHom_apply, RandomField.lift_charMonoidHom_apply, tiltPull,
    AddMonoidAlgebra.coeff_mapDomainAddEquiv, Finsupp.sum_equivMapDomain]
  simp only [RandomField.char_apply, LinearEquiv.coe_toEquiv, pairing_expPullback_pullback]

theorem exp_lift_tiltPull_apply {k : ℕ} (cV : AddMonoidAlgebra ℂ (CubicalCell Y ι' k →₀ ℝ))
    (t : ℝ) (F : CubicalCell Y ι' k → ℝ) :
    NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
        (φ.tiltPull k cV)) (pullback φ.toFun φ.dirs φ.sign e' k F) =
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) F := by
  rw [BoundedContinuousFunction.exp_apply, BoundedContinuousFunction.exp_apply,
    BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.smul_apply,
    lift_tiltPull_pullback]

theorem char_expPullback_pullback {k : ℕ} (β : CubicalCell Y ι' k →₀ ℝ)
    (F : CubicalCell Y ι' k → ℝ) :
    RandomField.char (φ.expPullback k β) (pullback φ.toFun φ.dirs φ.sign e' k F) =
      RandomField.char β F := by
  rw [RandomField.char_apply, RandomField.char_apply, pairing_expPullback_pullback]

/-! #### Shifted differences -/

/-- **The shifted differences of the pulled-back tilt** are the pulled-back shifted differences
of the tilt, with the shift pushed forward: `η ↦ (φ*)⁻¹ η`. -/
theorem shift_tiltPull_sub {k : ℕ} (cV : AddMonoidAlgebra ℂ (CubicalCell Y ι' (k + 1) →₀ ℝ))
    (η : CubicalCell X ι k → ℝ) :
    AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β (coboundary e k η))
        (φ.tiltPull (k + 1) cV) - φ.tiltPull (k + 1) cV =
      φ.tiltPull (k + 1) (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
        (coboundary e' k ((φ.pullbackEquiv ℝ k).symm η))) cV - cV) := by
  rw [tiltPull, tiltPull, AddMonoidAlgebra.shift_mapDomainAddEquiv, map_sub]
  congr 3
  funext β
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, pairing_expPullback,
    φ.coboundary_pullbackEquiv_symm]

theorem l1Norm_shift_tiltPull_sub {k : ℕ}
    (cV : AddMonoidAlgebra ℂ (CubicalCell Y ι' (k + 1) →₀ ℝ)) (η : CubicalCell X ι k → ℝ) :
    AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
        (fun β ↦ RandomField.pairing β (coboundary e k η)) (φ.tiltPull (k + 1) cV) -
          φ.tiltPull (k + 1) cV) =
      AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
        (coboundary e' k ((φ.pullbackEquiv ℝ k).symm η))) cV - cV) := by
  rw [shift_tiltPull_sub, tiltPull, AddMonoidAlgebra.l1Norm_mapDomainAddEquiv]

/-- The exponents generated by the shifted differences of the pulled-back tilt are the pulled-back
exponents generated by those of the tilt. -/
theorem mem_closure_shift_tiltPull_sub {k : ℕ}
    (cV : AddMonoidAlgebra ℂ (CubicalCell Y ι' (k + 1) →₀ ℝ)) (η : CubicalCell X ι k → ℝ)
    {β : CubicalCell X ι (k + 1) →₀ ℝ}
    (hβ : β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift
      (fun β ↦ RandomField.pairing β (coboundary e k η)) (φ.tiltPull (k + 1) cV) -
        φ.tiltPull (k + 1) cV).coeff.support : Set _)) :
    ∃ β' ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
        (coboundary e' k ((φ.pullbackEquiv ℝ k).symm η))) cV - cV).coeff.support : Set _),
      φ.expPullback (k + 1) β' = β := by
  have hs : ∀ l : (CubicalCell Y ι' (k + 1) →₀ ℝ) →₀ ℂ,
      ((Finsupp.equivMapDomain (φ.expPullback (k + 1)).toEquiv l).support : Set _) =
        (φ.expPullback (k + 1)).toLinearMap.toAddMonoidHom '' l.support := fun l ↦ by
    have h : (Finsupp.equivMapDomain (φ.expPullback (k + 1)).toEquiv l).support =
        l.support.map (φ.expPullback (k + 1)).toEquiv.toEmbedding := rfl
    rw [h, Finset.coe_map]
    rfl
  rw [shift_tiltPull_sub, tiltPull, AddMonoidAlgebra.coeff_mapDomainAddEquiv, hs,
    ← AddMonoidHom.map_mclosure] at hβ
  exact AddSubmonoid.mem_map.1 hβ

end Exponent

/-! ### Covariance of the tilted functional -/

section Functional

open AbelianGauge

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))
  {γ : Fin (n + 1) → Matrix s s ℂ} (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell Y (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r) {S S' : Matrix s s ℂ}
  (hSS' : S * S' = 1) (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (φ.signedPerm • v))

include hr hSS' hS in
/-- **Covariance with a bosonic weight**: if `Φ (φ* F) = Φ' F`, then
`Z_{φ* τ}[Φ(F) G] = Z_τ[Φ'(F) ℓ (G ∘ φ*)]`. -/
theorem chamberFunctional_smul_pullbackConfig
    (Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) (Φ' : (CubicalCell Y (Fin (n + 1)) 2 → ℝ) → ℂ)
    (hΦ : ∀ F, Φ (pullback φ.toFun φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 2 F) = Φ' F)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M (pullbackLinkField φ τ) r
        (fun c ↦ Φ (fieldStrength _ r 1 c) • G c) =
      chamberFunctional p' γ w ρ M τ r (fun c ↦ Φ' (fieldStrength _ r 1 c) •
        map (isometrySubst φ S S') (G (pullbackConfig φ r 1 c))) := by
  rw [chamberFunctional_pullbackConfig φ w ρ M τ hr hSS' hS]
  congr 1
  funext c
  rw [map_smul, fieldStrength_pullbackConfig, hΦ]

include hr hSS' hS in
/-- **The tilted functional is covariant**: `μ_{φ* τ}^{φ* V}(G) = μ_τ^V(ℓ (G ∘ φ*))`. -/
theorem tiltedValue_pullback (cV : AddMonoidAlgebra ℂ (CubicalCell Y (Fin (n + 1)) 2 →₀ ℝ))
    (t : ℝ) (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    tiltedValue p γ w ρ M (pullbackLinkField φ τ) r (φ.tiltPull 2 cV) t G =
      tiltedValue p' γ w ρ M τ r cV t
        (fun c ↦ map (isometrySubst φ S S') (G (pullbackConfig φ r 1 c))) := by
  have h1 := φ.chamberFunctional_smul_pullbackConfig w ρ M τ hr hSS' hS _ _
    (φ.exp_lift_tiltPull_apply cV t) G
  have h2 := φ.chamberFunctional_smul_pullbackConfig w ρ M τ hr hSS' hS _ _
    (φ.exp_lift_tiltPull_apply cV t) fun _ ↦ 1
  simp only [map_one] at h2
  exact congrArg₂ (· / ·) h1 h2

include hr hSS' hS in
/-- **The a priori quotients are covariant**: the character `φ_{φ* β}` of the pulled-back tilt
reads as `φ_β` of the tilt. -/
theorem norm_div_pullback (cV : AddMonoidAlgebra ℂ (CubicalCell Y (Fin (n + 1)) 2 →₀ ℝ))
    (t : ℝ) (β : CubicalCell Y (Fin (n + 1)) 2 →₀ ℝ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M (pullbackLinkField φ τ) r (fun c ↦
        (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
          (φ.tiltPull 2 cV)) * RandomField.char (φ.expPullback 2 β) : BoundedContinuousFunction
            (CubicalCell X (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) • G c) /
      chamberFunctional p γ w ρ M (pullbackLinkField φ τ) r (fun c ↦
        NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
          (φ.tiltPull 2 cV)) (fieldStrength _ r 1 c) • 1) =
    chamberFunctional p' γ w ρ M τ r (fun c ↦
        (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) *
          RandomField.char β : BoundedContinuousFunction (CubicalCell Y (Fin (n + 1)) 2 → ℝ) ℂ)
          (fieldStrength _ r 1 c) • map (isometrySubst φ S S') (G (pullbackConfig φ r 1 c))) /
      chamberFunctional p' γ w ρ M τ r (fun c ↦
        NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
          (fieldStrength _ r 1 c) • 1) := by
  have h1 := φ.chamberFunctional_smul_pullbackConfig w ρ M τ hr hSS' hS
    (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
      (φ.tiltPull 2 cV)) * RandomField.char (φ.expPullback 2 β) : BoundedContinuousFunction
        (CubicalCell X (Fin (n + 1)) 2 → ℝ) ℂ)
    (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) *
      RandomField.char β : BoundedContinuousFunction (CubicalCell Y (Fin (n + 1)) 2 → ℝ) ℂ)
    (fun F ↦ by
      rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply,
        φ.exp_lift_tiltPull_apply cV t, φ.char_expPullback_pullback]) G
  have h2 := φ.chamberFunctional_smul_pullbackConfig w ρ M τ hr hSS' hS _ _
    (φ.exp_lift_tiltPull_apply cV t) fun _ ↦ 1
  simp only [map_one] at h2
  exact congrArg₂ (· / ·) h1 h2

end Functional

end CubicalCochain.LatticeIsometry

/-! ### A lattice isometry of `ℤ^{n+1}` on a torus -/

namespace AbelianGauge

section Torus

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
  (g : AffineSignedPerm (Fin (n + 1)))

/-- **The reflected torus** of `p` by `g`: `ℤ^{n+1}` read through the linear part `R` of `g`,
`x ↦ p (R x)`. -/
def reflectedTorus : (Fin (n + 1) → ℤ) →+ X :=
  p.comp (signedPerm (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g)).toAddMonoidHom

theorem reflectedTorus_apply (x : Fin (n + 1) → ℤ) :
    reflectedTorus p g x = p (signedPerm (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g) x) :=
  rfl

/-- **`g` on the torus `p`**: the translation by `p v`, `v` the translation part of `g`, of the
reflected torus onto the torus, along the directions and signs of `g`. It covers `g`
(`torusIsometry_apply`). -/
def torusIsometry :
    LatticeIsometry (fun μ ↦ reflectedTorus p g (Pi.single μ 1)) (fun μ ↦ p (Pi.single μ 1)) where
  toEquiv := Equiv.addRight (p (translationPart g))
  dirs := AffineSignedPerm.dirs g
  sign := AffineSignedPerm.signs g
  map_add_step x i := by
    change x + reflectedTorus p g (Pi.single i 1) + p (translationPart g) =
      x + p (translationPart g) + (signs g i : ℤ) • p (Pi.single (dirs g i) 1)
    rw [reflectedTorus_apply, signedPerm_single, map_zsmul]
    abel

/-- **The torus isometry covers `g`**: `φ_g (p (R x)) = p (g x)`. -/
theorem torusIsometry_apply (x : Fin (n + 1) → ℤ) :
    (torusIsometry p g).toFun (reflectedTorus p g x) = p (g • x) := by
  rw [smul_eq_isometry, isometry_apply, map_add]
  rfl

/-- The linear part of the torus isometry is that of `g`. -/
theorem signedPerm_torusIsometry : (torusIsometry p g).signedPerm = g.right :=
  SignedPerm.ofCubical_dirs_signs g.right

/-- **The cells of the torus isometry are those of the cell action of `g`.** -/
theorem cellMap_torusIsometry {k : ℕ} (c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :
    (torusIsometry p g).cellMap ⟨reflectedTorus p g c.site, c.dirs⟩ =
      ⟨p (cellEquiv g k c).site, (cellEquiv g k c).dirs⟩ := by
  refine CubicalCell.ext ?_ rfl
  rw [LatticeIsometry.cellMap_site, torusIsometry_apply, smul_eq_isometry]
  simp only [AffineSignedPerm.cellEquiv, cubicalCellEquiv_apply]
  rw [map_sub, map_sum]
  rfl

/-- **The pullback by the torus isometry reads as the field action of `g`**: on the reflected torus,
`φ_g* u` read at the cells of `ℤ^{n+1}` is `g* (u read at the cells of ℤ^{n+1})`. -/
theorem pullback_torusIsometry_comp {R : Type*} [CommRing R] {k : ℕ}
    (u : CubicalCell X (Fin (n + 1)) k → R) :
    (fun c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k ↦
      pullback (torusIsometry p g).toFun (torusIsometry p g).dirs (torusIsometry p g).sign
        (fun μ ↦ p (Pi.single μ 1)) k u ⟨reflectedTorus p g c.site, c.dirs⟩) =
      fieldPull (R := R) g k (fun c ↦ u ⟨p c.site, c.dirs⟩) := by
  funext c
  rw [LatticeIsometry.pullback_eq, cellMap_torusIsometry, fieldPull_apply]
  rfl

theorem pullbackLinkField_torusIsometry_apply (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) :
    pullbackLinkField (torusIsometry p g) u ⟨reflectedTorus p g b.site, b.dirs⟩ =
      u ⟨p (cellEquiv g 1 b).site, (cellEquiv g 1 b).dirs⟩ ^
        orientation (R := ℤ) (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g)
          (b.dirs : Finset (Fin (n + 1))) := by
  rw [AffineSignedPerm.pullbackLinkField, cellMap_torusIsometry]
  rfl

variable {p g} in
theorem injOn_reflectedTorus {B : Set (Fin (n + 1) → ℤ)} (h : Set.InjOn p ((g • ·) '' B)) :
    Set.InjOn (reflectedTorus p g) B := fun x hx y hy hxy ↦ by
  have h' : p (g • x) = p (g • y) := by
    rw [← torusIsometry_apply, ← torusIsometry_apply, hxy]
  exact MulAction.injective g (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h')

end Torus

/-! ### The transported reduction on a volume sequence -/

section Transport

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

variable (r) in
/-- **A box integrand transported by `g`** onto the torus `p` (the integrand `P^g` of
[LP1, thm:diag-polynomial-reduction]): read on the reflected torus, pulled back along
`torusIsometry p g` and substituted by the spin matrices `(S, S')`. -/
def isometryReading (p : (Fin (n + 1) → ℤ) →+ X) (g : AffineSignedPerm (Fin (n + 1)))
    (S S' : Matrix s s ℂ)
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  map (isometrySubst (torusIsometry p g) S S')
    (boxIntegrand (reflectedTorus p g) y (pullbackConfig (torusIsometry p g) r 1 c))

variable (r B) in
/-- **A box shift transported by `g`** onto the torus `p`: the torus reading of `(2π/r) κ` on the
reflected torus, pushed forward along `torusIsometry p g` (the shift `(g⁻¹)* d u` of [LP1, §8.3]
before its coboundary). -/
def isometryShift (p : (Fin (n + 1) → ℤ) →+ X) (g : AffineSignedPerm (Fin (n + 1)))
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) : CubicalCell X (Fin (n + 1)) 1 → ℝ :=
  ((torusIsometry p g).pullbackEquiv ℝ 1).symm (intShift r (boxPush B (reflectedTorus p g) κ))

variable [LinearOrder (BoxSpinor B s)]

/-- **A box reduction transported by a lattice isometry `g` is `O(t)`** on a volume sequence
([LP1, thm:diag-polynomial-reduction], the "for every `g`" clause): with a linear spin intertwiner
`(S, S')` of the linear part of `g`, for tori `Xᵢ` eventually injective on `g B`, backgrounds
eventually agreeing with `τ₀` on the links `g b`, `b` based in `B` (with the orientation sign of
`g`), and on the original tori with the original tilts `cVᵢ` the shifted-difference bounds (`hC`)
and the a priori bounds (`hap`) for the transported shifts and integrands, a box reduction `Y ⇝ Y'`
gives `|μᵢᵗ(Y^g) - μᵢᵗ(Y'^g)| ≤ C' t` for `0 ≤ t ≤ 1` and all large `i`. -/
theorem BoxReducesTo.eventually_norm_sub_le_mul_isometry
    {X : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, LinearOrder ((X i × SignedPerm (Fin (n + 1))) × s)]
    (g : AffineSignedPerm (Fin (n + 1))) {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (g.right • v))
    (p : ∀ i, (Fin (n + 1) → ℤ) →+ X i) (τ : ∀ i, CubicalCell (X i) (Fin (n + 1)) 1 → Circle)
    (cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)) (hr : 0 < r)
    (hp : ∀ᶠ i in Filter.atTop, Set.InjOn (p i) ((g • ·) '' (B : Set (Fin (n + 1) → ℤ))))
    (hτ : ∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
      b.site ∈ B → τ i ⟨p i (cellEquiv g 1 b).site, (cellEquiv g 1 b).dirs⟩ ^
        orientation (R := ℤ) (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g)
          (b.dirs : Finset (Fin (n + 1))) = τ₀ b)
    (hC : ∀ κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ, ∃ C : ℝ,
      ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
        (fun β ↦ RandomField.pairing β (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1
          (isometryShift B r (p i) g κ))) (cV i) - cV i) ≤ C)
    (hap : ∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
      (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
      ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
          (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1 (isometryShift B r (p i) g κ)))
            (cV i) - cV i).coeff.support : Set _),
        ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
            (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
              (cV i)) * RandomField.char β : BoundedContinuousFunction
                (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) •
              isometryReading r (p i) g S S' P c) /
          chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
            NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
              (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ K)
    {Y Y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    {L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))}
    (h : BoxReducesTo γ w ρ M τ₀ Y Y' L) :
    ∃ C' : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (isometryReading r (p i) g S S' Y) -
        tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (isometryReading r (p i) g S S' Y')‖ ≤
          C' * t := by
  have hS' : ∀ i v, S * spinMatrix γ v * S' =
      spinMatrix γ ((torusIsometry (p i) g).signedPerm • v) := fun i v ↦ by
    rw [signedPerm_torusIsometry]
    exact hS v
  have key := BoxReducesTo.eventually_norm_sub_le_mul γ w ρ M τ₀
    (fun i ↦ reflectedTorus (p i) g) (fun i ↦ pullbackLinkField (torusIsometry (p i) g) (τ i))
    (fun i ↦ (torusIsometry (p i) g).tiltPull 2 (cV i)) hr
    (hp.mono fun i hi ↦ injOn_reflectedTorus hi)
    (hτ.mono fun i hi b hb ↦
      (pullbackLinkField_torusIsometry_apply (p i) g (τ i) b).trans (hi b hb))
    (fun κ ↦ (hC κ).imp fun C hC ↦ hC.mono fun i hi ↦
      ((torusIsometry (p i) g).l1Norm_shift_tiltPull_sub (k := 1) (cV i)
        (intShift r (boxPush B (reflectedTorus (p i) g) κ))).trans_le hi)
    (fun P κ ↦ (hap P κ).imp fun K hK ↦ hK.mono fun i hi t ht β hβ ↦
      ((torusIsometry (p i) g).mem_closure_shift_tiltPull_sub (k := 1) (cV i)
        (intShift r (boxPush B (reflectedTorus (p i) g) κ)) hβ).elim
        fun β' hβ' ↦ by
          rw [← hβ'.2, (torusIsometry (p i) g).norm_div_pullback w ρ M (τ i) hr hSS' (hS' i)]
          exact hi t ht β' hβ'.1) h
  refine key.imp fun C' hC' ↦ hC'.mono fun i hi t ht ↦ ?_
  have e1 := (torusIsometry (p i) g).tiltedValue_pullback w ρ M (τ i) hr hSS' (hS' i) (cV i) t
    (boxIntegrand (reflectedTorus (p i) g) Y)
  have e2 := (torusIsometry (p i) g).tiltedValue_pullback w ρ M (τ i) hr hSS' (hS' i) (cV i) t
    (boxIntegrand (reflectedTorus (p i) g) Y')
  exact (le_of_eq (congrArg (‖·‖) (congrArg₂ (· - ·) e1 e2)).symm).trans (hi t ht)

/-- **[LP1, thm:diag-polynomial-reduction] with the "for every `g`" clause**: a box integrand `Y`
of the slab `lo, …, lo + ℓ` at depth `D + 8n + 5 + (ℓ - 1)(4n + 7)` has a two-layer box integrand
`Y_P` at the link plane between `lo + d` and `lo + d + 1`, chosen once on `ℤ^{n+1}` (independent of
the torus, the tilt and `g`), such that for every lattice isometry `g` with a linear spin
intertwiner `(S, S')`, on every volume sequence satisfying the transported hypotheses of
`BoxReducesTo.eventually_norm_sub_le_mul_isometry`, `|μᵢᵗ(Y^g) - μᵢᵗ(Y_P^g)| ≤ C' t` for
`0 ≤ t ≤ 1` and all large `i`. The untransported estimate is
`IsBoxSlab.exists_twoLayer_norm_sub_le_mul`. -/
theorem IsBoxSlab.exists_twoLayer_forall_isometry
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ) (hd : d + 1 ≤ ℓ)
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + 8 * n + 5 + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ Y', IsBoxTwoLayer B s μ (lo + d) D Y' ∧ ∀ (g : AffineSignedPerm (Fin (n + 1)))
      {S S' : Matrix s s ℂ}, S * S' = 1 →
      (∀ v, S * spinMatrix γ v * S' = spinMatrix γ (g.right • v)) →
      ∀ {X : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        [∀ i, LinearOrder ((X i × SignedPerm (Fin (n + 1))) × s)]
        (p : ∀ i, (Fin (n + 1) → ℤ) →+ X i) (τ : ∀ i, CubicalCell (X i) (Fin (n + 1)) 1 → Circle)
        (cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)), 0 < r →
      (∀ᶠ i in Filter.atTop, Set.InjOn (p i) ((g • ·) '' (B : Set (Fin (n + 1) → ℤ)))) →
      (∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
        b.site ∈ B → τ i ⟨p i (cellEquiv g 1 b).site, (cellEquiv g 1 b).dirs⟩ ^
          orientation (R := ℤ) (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g)
            (b.dirs : Finset (Fin (n + 1))) = τ₀ b) →
      (∀ κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ, ∃ C : ℝ,
        ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
          (fun β ↦ RandomField.pairing β (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1
            (isometryShift B r (p i) g κ))) (cV i) - cV i) ≤ C) →
      (∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
        (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
        ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
            (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1 (isometryShift B r (p i) g κ)))
              (cV i) - cV i).coeff.support : Set _),
          ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) * RandomField.char β : BoundedContinuousFunction
                  (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) •
                isometryReading r (p i) g S S' P c) /
            chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ K) →
      ∃ C' : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (isometryReading r (p i) g S S' Y) -
          tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (isometryReading r (p i) g S S' Y')‖ ≤
            C' * t :=
  (hY.exists_reducesTo_twoLayer γ w ρ M τ₀ hγ hw hρ hn D d hd).elim fun Y' h ↦ ⟨Y', h.1,
    fun g _ _ hSS' hS _ _ _ _ _ p τ cV hr hp hτ hC hap ↦ h.2.elim fun _ hL ↦
      BoxReducesTo.eventually_norm_sub_le_mul_isometry γ w ρ M τ₀ g hSS' hS p τ cV hr hp hτ hC
        hap hL⟩

end Transport

end AbelianGauge
