/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxCharacterTilt

/-!
# The reduction of a curvature character transported by every lattice isometry

[QED3, thm:diag-polynomial-reduction] "for every fixed lattice isometry `g`" at a curvature
character `P = φ_β` (QED3.tex 31a47c5:3967–3984 and :3986–4024; the consumer applies it to `P`
and its reflection, :4077–4081): the exact expansion of `φ_β` holds on every torus, in particular
on the reflected torus `p ∘ R`; pulled back along the torus isometry of `g` (covariance of the
tilted functional) it is the transported identity, and the shifted tilt and the a priori bounds
are evaluated on the original tori with their original tilts. No invariance of the tori or of the
tilts under `g` is used.

* `isometryPull`: an integrand of the reflected torus transported by `g`
  (`isometryPull_boxIntegrand`: it is `isometryReading` on box integrands);
  `isometryPull_boxCurvatureChar`: the transported character is the character of the transported
  exponent.
* `isometryRealShift`, `isometryCharExp`: the real link cochain `U` and the exponent `χ`
  transported by `g`; their sizes and supports (`abs_isometryRealShift_le`,
  `mem_image_cellEquiv_of_coboundary_isometryRealShift_ne_zero`,
  `mem_image_cellEquiv_of_mem_support_isometryCharExp`).
* `exists_charTwoLayer_forall_isometry`: `(U, L)` chosen once on `ℤ^{n+1}`, and for every `g` with
  a linear spin intertwiner, on every volume sequence with the transported hypotheses,
  `|μᵢᵗ(φ_β^g) - μᵢᵗ(Y_P^g)| ≤ C t`.
* `exists_charTwoLayer_forall_isometry_diagTorus`: the same on `D_i` with no remaining hypothesis
  on the laws.

This is a REDUCTION at the curvature characters (`Ψ = 1`), not the source statement at the class
`𝒫`.
-/

@[expose] public section

noncomputable section

open Finset CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

/-! ### Transported readings -/

section Reading

variable {n : ℕ} {r : ℝ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

variable (r) in
/-- **An integrand of the reflected torus transported by `g`** onto the torus `p` (the integrand
`G^g` of [QED3, thm:diag-polynomial-reduction]): pulled back along `torusIsometry p g` and
substituted by the spin matrices `(S, S')`. On box integrands it is `isometryReading`. -/
def isometryPull (p : (Fin (n + 1) → ℤ) →+ X) (g : AffineSignedPerm (Fin (n + 1)))
    (S S' : Matrix s s ℂ)
    (G : Configuration (fun μ ↦ reflectedTorus p g (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  map (isometrySubst (torusIsometry p g) S S') (G (pullbackConfig (torusIsometry p g) r 1 c))

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **On box integrands the transported integrand is the transported reading.** -/
theorem isometryPull_boxIntegrand (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ)
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    isometryPull r p g S S' (boxIntegrand (reflectedTorus p g) y) =
      isometryReading r p g S S' y :=
  rfl

omit [DecidableEq X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- `(φ*)⁻¹` on exponents is `(φ*)⁻¹` on their values. -/
theorem expPullback_symm_apply_torusIsometry (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (χ : CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)
    (σ : CubicalCell X (Fin (n + 1)) 2) :
    ((torusIsometry p g).expPullback 2).symm χ σ =
      ((torusIsometry p g).pullbackEquiv ℝ 2).symm χ σ :=
  rfl

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The transported character is the character of the transported exponent**:
`(φ_β)^g = φ_{(φ*)⁻¹ β}`. -/
theorem isometryPull_boxCurvatureChar (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ) :
    isometryPull r p g S S' (boxCurvatureChar r B (reflectedTorus p g) β) = fun c ↦
      RandomField.char (((torusIsometry p g).expPullback 2).symm
        (Finsupp.equivFunOnFinite.symm (boxPush B (reflectedTorus p g) β)))
          (fieldStrength _ r 1 c) • 1 := by
  funext c
  have h := (torusIsometry p g).char_expPullback_pullback (((torusIsometry p g).expPullback 2).symm
    (Finsupp.equivFunOnFinite.symm (boxPush B (reflectedTorus p g) β))) (fieldStrength _ r 1 c)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [isometryPull, boxCurvatureChar, map_smul, map_one, fieldStrength_pullbackConfig]
  congr 1

variable (B) in
/-- **A real box link cochain transported by `g`** onto the torus `p`: its torus reading on the
reflected torus, pushed forward along `torusIsometry p g`. -/
def isometryRealShift (p : (Fin (n + 1) → ℤ) →+ X) (g : AffineSignedPerm (Fin (n + 1)))
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) : CubicalCell X (Fin (n + 1)) 1 → ℝ :=
  ((torusIsometry p g).pullbackEquiv ℝ 1).symm (boxPush B (reflectedTorus p g) U)

variable (B) in
/-- **The exponent `χ = β + dU` of the reduced character transported by `g`.** -/
def isometryCharExp (p : (Fin (n + 1) → ℤ) →+ X) (g : AffineSignedPerm (Fin (n + 1)))
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) : CubicalCell X (Fin (n + 1)) 2 →₀ ℝ :=
  ((torusIsometry p g).expPullback 2).symm (boxCharExp B (reflectedTorus p g) β U)

omit [Fintype X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The shift of a term is the curl of a link cochain.** -/
theorem boxCharShift_eq_coboundary (p : (Fin (n + 1) → ℤ) →+ X)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    boxCharShift r B p U κ = coboundary (fun ν ↦ p (Pi.single ν 1)) 1
      (boxPush B p U + intShift r (boxPush B p κ)) := by
  funext σ
  rw [map_add, Pi.add_apply]
  rfl

omit [Fintype X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem isometryRealShift_add_isometryShift (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    isometryRealShift B p g U + isometryShift B r p g κ =
      ((torusIsometry p g).pullbackEquiv ℝ 1).symm
        (boxPush B (reflectedTorus p g) U + intShift r (boxPush B (reflectedTorus p g) κ)) :=
  (map_add _ _ _).symm

omit [Fintype X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- The transported real link cochain is bounded like the cochain. -/
theorem abs_isometryRealShift_le (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (b : CubicalCell X (Fin (n + 1)) 1) :
    |isometryRealShift B p g U b| ≤ ∑ x ∈ B, ∑ I, |U ⟨x, I⟩| := by
  rw [isometryRealShift, LatticeIsometry.pullbackEquiv_symm_apply, abs_mul, abs_orientation,
    one_mul]
  exact abs_boxPush_real_le _ U _

omit [Fintype X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The curl of a transported real link cochain lives on the torus image of the transported
cells.** -/
theorem mem_image_cellEquiv_of_coboundary_isometryRealShift_ne_zero (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (isometryRealShift B p g U) σ ≠ 0) :
    σ ∈ ((boxShiftCells B).image (cellEquiv g 2)).image (RandomField.torusCell p 2) := by
  rw [isometryRealShift, LatticeIsometry.coboundary_pullbackEquiv_symm,
    LatticeIsometry.pullbackEquiv_symm_apply] at hσ
  obtain ⟨z, hz, hzσ⟩ := mem_image.1
    (mem_image_boxShiftCells_of_coboundary_boxPush_ne_zero _ U (right_ne_zero_of_mul hσ))
  refine mem_image.2 ⟨_, mem_image_of_mem _ hz, ?_⟩
  rw [← (torusIsometry p g).cellMap_cellInv σ, ← hzσ]
  exact (cellMap_torusIsometry p g z).symm

omit [Fintype s] [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The transported exponent of the reduced character lives on the torus image of the
transported cells.** -/
theorem mem_image_cellEquiv_of_mem_support_isometryCharExp (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1)))
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : σ ∈ (isometryCharExp B p g β U).support) :
    σ ∈ ((boxShiftCells B).image (cellEquiv g 2)).image (RandomField.torusCell p 2) := by
  have h := Finsupp.mem_support_iff.1 hσ
  rw [isometryCharExp, expPullback_symm_apply_torusIsometry,
    LatticeIsometry.pullbackEquiv_symm_apply] at h
  obtain ⟨z, hz, hzσ⟩ := mem_image.1 (mem_image_boxShiftCells_of_mem_support_boxCharExp _ β U
    (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h)))
  refine mem_image.2 ⟨_, mem_image_of_mem _ hz, ?_⟩
  rw [← (torusIsometry p g).cellMap_cellInv σ, ← hzσ]
  exact (cellMap_torusIsometry p g z).symm

omit [Fintype X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The curl of the total transported shift lives on the torus image of the transported
cells.** -/
theorem mem_image_cellEquiv_of_coboundary_isometryCharShift_ne_zero [Finite X]
    (p : (Fin (n + 1) → ℤ) →+ X) (g : AffineSignedPerm (Fin (n + 1)))
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : coboundary (fun μ ↦ p (Pi.single μ 1)) 1
      (isometryRealShift B p g U + isometryShift B r p g κ) σ ≠ 0) :
    σ ∈ ((boxShiftCells B).image (cellEquiv g 2)).image (RandomField.torusCell p 2) := by
  have := Fintype.ofFinite X
  rw [map_add, Pi.add_apply] at hσ
  by_cases h0 : coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (isometryRealShift B p g U) σ = 0
  · rw [h0, zero_add] at hσ
    exact mem_image_cellEquiv_of_coboundary_isometryShift_ne_zero p g r κ hσ
  · exact mem_image_cellEquiv_of_coboundary_isometryRealShift_ne_zero p g U h0

end Reading

/-! ### The transported estimate on a volume sequence -/

section Transport

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **[QED3, thm:diag-polynomial-reduction] at a curvature character with the "for every `g`"
clause** (QED3.tex 31a47c5:3967–3984 and :3986–4024 at `P = φ_β`): the link cochain `U` and the
two-layer box integrands `L` of the exact expansion, chosen once on `ℤ^{n+1}` (independent of the
torus, the tilt and `g`), satisfy, for every lattice isometry `g` with a linear spin intertwiner
`(S, S')` of its linear part, on every volume sequence of tori `Xᵢ` eventually injective on `g B`,
with backgrounds eventually agreeing with `τ₀` on the links `g b`, `b` based in `B` (orientation
sign of `g`), and on the original tori with the original tilts the bounded shifted differences by
the transported shifts (`hC`) and the a priori bounds of the transported box integrands at the
characters `φ_{β' + χ^g}` (`hap`): `|μᵢᵗ(φ_β^g) - μᵢᵗ(Y_P^g)| ≤ C t` for `0 ≤ t ≤ 1` and all large
`i`, `G^g = isometryPull r pᵢ g S S' G` the transported readings of `φ_β` and of `Y_P` read on the
reflected torus. The exact identity is transported by covariance (`tiltedValue_pullback`,
`norm_div_pullback`, `l1Norm_shift_tiltPull_sub`, `mem_closure_shift_tiltPull_sub`); no invariance
of the tori or tilts under `g` is used. `C` depends on `β`, `B`, `r`, `g`, `(U, L)` and the bounds
of `hC`, `hap`; not on `t` nor on `i`. -/
theorem exists_charTwoLayer_forall_isometry [LinearOrder (BoxSpinor B s)]
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) (μ : Fin (n + 1)) (lo : ℤ) (d N₂ D : ℕ)
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
      IsInnerIn B (D + 8 * n + 4 + (d + N₂) * (4 * n + 7) + 2 * (d + 1 + N₂) + 4) σ.site) :
    ∃ (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
      (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
        (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))),
      (∀ b, U b ≠ 0 → lo + 1 ≤ b.site μ ∧ b.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
        (linkEquiv.symm b).2 ≠ μ ∧
          IsInnerIn B (D + 8 * n + 4 + (d + N₂) * (4 * n + 7) + 2) b.site) ∧
      (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U) b ≠
          0 → b ∈ boxSlabLinks B μ (lo + (d + 1 : ℕ)) 1
            (D + 8 * n + 4 + (d + N₂) * (4 * n + 7) + 1)) ∧
      (∀ x ∈ L, IsBoxTwoLayer B s μ (lo + 1 + d) D x.1) ∧
      ∀ (g : AffineSignedPerm (Fin (n + 1))) {S S' : Matrix s s ℂ}, S * S' = 1 →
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
          (fun β ↦ RandomField.pairing β (coboundary (fun ν ↦ p i (Pi.single ν 1)) 1
            (isometryRealShift B (p i) g U + isometryShift B r (p i) g κ))) (cV i) - cV i) ≤
              C) →
      (∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
        (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
        ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ β' ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
            (coboundary (fun ν ↦ p i (Pi.single ν 1)) 1
              (isometryRealShift B (p i) g U + isometryShift B r (p i) g κ))) (cV i) -
                cV i).coeff.support : Set (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)),
          ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) * RandomField.char (β' + isometryCharExp B (p i) g β U) :
                  BoundedContinuousFunction (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ)
                (fieldStrength _ r 1 c) • isometryReading r (p i) g S S' P c) /
            chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ K) →
      ∃ C : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (p i) γ w ρ M (τ i) r (cV i) t
            (isometryPull r (p i) g S S' (boxCurvatureChar r B (reflectedTorus (p i) g) β)) -
          tiltedValue (p i) γ w ρ M (τ i) r (cV i) t
            (isometryPull r (p i) g S S' (boxCharTwoLayer r B (reflectedTorus (p i) g) β U L))‖ ≤
          C * t := by
  obtain ⟨U, L, hU, hδ, hL2, h⟩ := exists_charTwoLayer_norm_sub_le_mul (r := r) γ w ρ M τ₀ hγ hw
    hρ hn μ lo d N₂ D hβ
  refine ⟨U, L, hU, hδ, hL2, ?_⟩
  intro g S S' hSS' hS X _ _ _ _ p τ cV hr hp hτ hC hap
  have hS' : ∀ i v, S * spinMatrix γ v * S' =
      spinMatrix γ ((torusIsometry (p i) g).signedPerm • v) := fun i v ↦ by
    rw [signedPerm_torusIsometry]
    exact hS v
  have key := h (X := X) (fun i ↦ reflectedTorus (p i) g)
    (fun i ↦ pullbackLinkField (torusIsometry (p i) g) (τ i))
    (fun i ↦ (torusIsometry (p i) g).tiltPull 2 (cV i)) hr
    (hp.mono fun i hi ↦ injOn_reflectedTorus hi)
    (hτ.mono fun i hi b hb ↦
      (pullbackLinkField_torusIsometry_apply (p i) g (τ i) b).trans (hi b hb))
    (fun κ ↦ (hC κ).imp fun C hC ↦ hC.mono fun i hi ↦ by
      rw [boxCharShift_eq_coboundary, (torusIsometry (p i) g).l1Norm_shift_tiltPull_sub (k := 1),
        ← isometryRealShift_add_isometryShift]
      exact hi)
    (fun P κ ↦ (hap P κ).imp fun K hK ↦ hK.mono fun i hi t ht β' hβ' ↦ by
      rw [boxCharShift_eq_coboundary] at hβ'
      obtain ⟨β'', hβ'', rfl⟩ :=
        (torusIsometry (p i) g).mem_closure_shift_tiltPull_sub (k := 1) (cV i) _ hβ'
      rw [← isometryRealShift_add_isometryShift] at hβ''
      have e : (torusIsometry (p i) g).expPullback 2 β'' +
          boxCharExp B (reflectedTorus (p i) g) β U =
            (torusIsometry (p i) g).expPullback 2 (β'' + isometryCharExp B (p i) g β U) := by
        rw [map_add, isometryCharExp, LinearEquiv.apply_symm_apply]
      rw [e, (torusIsometry (p i) g).norm_div_pullback w ρ M (τ i) hr hSS' (hS' i)]
      exact hi t ht β'' hβ'')
  refine key.imp fun C hC' ↦ hC'.mono fun i hi t ht ↦ ?_
  have e1 := (torusIsometry (p i) g).tiltedValue_pullback w ρ M (τ i) hr hSS' (hS' i) (cV i) t
    (boxCurvatureChar r B (reflectedTorus (p i) g) β)
  have e2 := (torusIsometry (p i) g).tiltedValue_pullback w ρ M (τ i) hr hSS' (hS' i) (cV i) t
    (boxCharTwoLayer r B (reflectedTorus (p i) g) β U L)
  exact (le_of_eq (congrArg (‖·‖) (congrArg₂ (· - ·) e1 e2)).symm).trans (hi t ht)

end Transport

/-! ### The transported estimate on the diagonal tori `D_i` -/

section Diagonal

open Matrix

open Classical in
/-- **[QED3, thm:diag-polynomial-reduction] at a curvature character on `D_i`, for every lattice
isometry `g`, with no remaining hypothesis on the laws** (QED3.tex 31a47c5:3967–3984 and
:3986–4024 at `P = φ_β`; the shape of `IsBoxSlab.exists_twoLayer_forall_isometry_diagTorus`): with
the standing data, the tilt `O` of an offset class `A` and every sequence of covering presentations
`(τᵢ, bᵢ)` of `D_i = D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` eventually trivial on every finite set, a plaquette
exponent `β` of `ℤ³` on the planes `lo, …, lo + d + N₂ + 2` deep enough in the box has a link
cochain `U` and two-layer box integrands `L` at `j₀ = lo + d + 1`, chosen once on `ℤ³`
(independent of the torus, the tilt and `g`), such that for every lattice isometry `g` with a
linear spin intertwiner `(S, S')` of its linear part (one exists for every `g`,
`exists_spinIntertwiner_fromBlocks`), `|μᵢᵗ(φ_β^g) - μᵢᵗ(Y_P^g)| ≤ C t` for `0 ≤ t ≤ 1` and all
large `i`, on `D_i` itself (`G^g = isometryPull r pᵢ g S S' G`; `isometryPull_boxCurvatureChar`:
`φ_β^g` is the character of the transported exponent). The transported injectivity and
backgrounds come from the presentations, the transported shifted differences from
`l1Norm_shift_arrayTilt_sub_le_of_image` (they live near `g B`), the reflected a priori bounds
from `boxApriori_isometryReading_diagTorus`. `C` depends on `β`, `B`, `r`, `g`, the tilt `cO`, the
chamber data and the presentations; not on `t` nor on `i`. A REDUCTION at the curvature characters
(`Ψ = 1`), not the source statement at the class `𝒫`; witness of the hypothesis on `β`:
`exists_charTwoLayer_witness_three`. -/
theorem exists_charTwoLayer_forall_isometry_diagTorus {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {B : Finset (Fin 3 → ℤ)} [LinearOrder (BoxSpinor B (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1)
    (μ : Fin 3) (lo : ℤ) (d N₂ D : ℕ) {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
      IsInnerIn B (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4) σ.site) :
    ∃ (U : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ)
      (L : List (ExteriorAlgebra (BoxCoeff 2 r)
          (BoxSpinor B (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → BoxCoeff 2 r) ×
        (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℤ))),
      (∀ b, U b ≠ 0 → lo + 1 ≤ b.site μ ∧ b.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
        (linkEquiv.symm b).2 ≠ μ ∧
          IsInnerIn B (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2) b.site) ∧
      (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin 3 → ℤ)) (Pi.single ν 1)) 1
        (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin 3 → ℤ)) (Pi.single ν 1)) 1 U) b ≠
          0 → b ∈ boxSlabLinks B μ (lo + (d + 1 : ℕ)) 1
            (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 1)) ∧
      (∀ x ∈ L, IsBoxTwoLayer B (Fin 2 ⊕ Fin 2) μ (lo + 1 + d) D x.1) ∧
      ∀ (g : AffineSignedPerm (Fin 3)) {S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ},
        S * S' = 1 →
        (∀ v, S * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * S' =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (g.right • v)) →
        ∃ C : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
              (arrayTilt diagFrame A (2 * h)
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
              (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g S S'
                (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
                  ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g) β)) -
            tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
              (arrayTilt diagFrame A (2 * h)
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
              (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g S S'
                (boxCharTwoLayer r B (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
                  ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g)
                    β U L))‖ ≤ C * t := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  have hτg : ∀ g : AffineSignedPerm (Fin 3), ∀ᶠ i in Filter.atTop,
      ∀ b : CubicalCell (Fin 3 → ℤ) (Fin 3) 1, b.site ∈ B →
        τ i ⟨QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
            (cellEquiv g 1 b).site, (cellEquiv g 1 b).dirs⟩ ^
          orientation (R := ℤ) (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g)
            (b.dirs : Finset (Fin 3)) = 1 := fun g ↦ by
    set Q : Finset ((Fin 3 → ℤ) × Fin 3) := (B ×ˢ (Finset.univ : Finset (Fin 3))).image
      fun z ↦ linkEquiv.symm (cellEquiv g 1 (linkEquiv z)) with hQ
    filter_upwards [hτ, hb1 (Q.image Prod.fst ∪ Q.image fun z ↦ z.1 + Pi.single z.2 1)] with
      i hτi hbi b hb
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    have hz : linkEquiv.symm (cellEquiv g 1 (linkEquiv (x, ν))) ∈ Q :=
      Finset.mem_image.2 ⟨(x, ν), Finset.mem_product.2 ⟨hb, Finset.mem_univ _⟩, rfl⟩
    obtain ⟨⟨y, κ⟩, hyκ⟩ : ∃ z, linkEquiv.symm (cellEquiv g 1 (linkEquiv (x, ν))) = z := ⟨_, rfl⟩
    have hc : cellEquiv g 1 (linkEquiv (x, ν)) = linkEquiv (y, κ) := by
      rw [← hyκ, Equiv.apply_symm_apply]
    rw [hyκ] at hz
    have e := hτi y κ
    rw [hbi y (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)),
      hbi (y + Pi.single κ 1) (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun z : (Fin 3 → ℤ) × Fin 3 ↦ z.1 + Pi.single z.2 1) hz)),
      inv_one, one_mul] at e
    rw [hc]
    change τ i (linkEquiv (QuotientAddGroup.mk' _ y, κ)) ^ _ = 1
    rw [e, _root_.one_zpow]
  obtain ⟨U, L, hU, hδ, hL2, hY⟩ := exists_charTwoLayer_forall_isometry (r := r)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M 1
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne (by norm_num) μ lo d N₂ D hβ
  refine ⟨U, L, hU, hδ, hL2, fun g S S' hSS' hS ↦ hY g hSS' hS
    (X := fun i ↦ (Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
    (fun i ↦ QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) τ
    (fun i ↦ arrayTilt diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) hr
    (eventually_injOn_mk_diagTorus hn hk' ((Finset.finite_toSet B).image _)) (hτg g)
    (fun κ ↦ ?_) (fun P κ ↦ ?_)⟩
  · refine ⟨_, Filter.Eventually.of_forall fun i ↦ l1Norm_shift_arrayTilt_sub_le_of_image cO _
      (b := 4 * (∑ x ∈ B, ∑ I, |U ⟨x, I⟩| +
        |2 * Real.pi / r| * ∑ x ∈ B, ∑ I, |(κ ⟨x, I⟩ : ℝ)|))
      (mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
        abs_nonneg _) (mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
          abs_nonneg _))))
      (fun σ ↦ abs_coboundary_one_le _ (fun b ↦ (abs_add_le _ _).trans (add_le_add
        (abs_isometryRealShift_le _ g U b) (abs_isometryShift_le _ g r κ b))) σ)
      ((boxShiftCells B).image (cellEquiv g 2)) (RandomField.torusCell (QuotientAddGroup.mk' _) 2)
      fun _ hσ ↦ mem_image_cellEquiv_of_coboundary_isometryCharShift_ne_zero _ g U κ hσ⟩
  · obtain ⟨K, hK⟩ := boxApriori_isometryReading_diagTorus hn h8 h𝒟 hh heven h4 hq hrq hw hρ M
      hk' hA0 hA1 hA2 cO O hO hsupp hOsupp hrOh B τ bD hτ hbD hb1 g S S' P
      (cellNbhd (Fin 3) ((boxShiftCells B).image (cellEquiv g 2)) (2 * expRadius cO + 1))
    refine ⟨K, hK.mono fun i hi t ht β' hβ' ↦ hi t ht _ fun σ hσ ↦ ?_⟩
    rcases mem_union.1 (Finsupp.support_add (mem_coe.1 hσ)) with h1 | h2
    · exact support_subset_of_mem_closure_shift_arrayTilt_sub cO _
        ((boxShiftCells B).image (cellEquiv g 2))
        (fun _ hσ' ↦ mem_image_cellEquiv_of_coboundary_isometryCharShift_ne_zero _ g U κ hσ')
        hβ' h1
    · obtain ⟨z, hz, rfl⟩ :=
        mem_image.1 (mem_image_cellEquiv_of_mem_support_isometryCharExp _ g β U h2)
      have e : (⟨z.site + 0, z.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) = z :=
        CubicalCell.ext (add_zero _) rfl
      exact ⟨z, mem_coe.2 (e ▸ mem_cellNbhd hz (δ := 0) (fun _ ↦ by
        rw [Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _) z.dirs), rfl⟩

end Diagonal

end AbelianGauge
