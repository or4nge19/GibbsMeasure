/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalInverseCovariance
public import GibbsMeasure.Model.ChamberDirac.LevelZeroSmallFieldGain

/-!
# Covariance of the level-zero local determinant terms under the lattice step group

FBM1 Proposition 6.1 (QED3.tex 31a47c5 `prop:local-determinant-expansion`, "`E^d` covariant
under the lattice step group") at the first level `k = 0`: the level-zero term
`Ẽ₀(Z, A) = ∫₁^∞ (dy / y) Tr [F₀ S_{0,y}(Z)] - i ∫₀¹ Tr [γ₅ S_{0,y}(Z)] dy` of a connection `A`
(`localDeterminantZero` of `F₀(A) = D_A + μ + b_L P_L(A)` and the level-zero polymer propagators
`levelZeroPolymerKernel`) satisfies `Ẽ₀(Z, φ_g* A) = Ẽ₀(σ Z, A)` for the block symmetries
`g = blockSymm s r t` (the `k = 0` form of `localDeterminantC_pullback_blockSymm`).

* `IsTorusBlocks.blockSymm_smul_iff`: the block symmetries of odd side `ℓ` permute aligned blocks of
  side `ℓ`.
* `submatrix_prodCongr_chamberDiracC_add_smul_eq_mul_mul`, `submatrix_prodCongr_one_kronecker`,
  `submatrix_prodCongr_add_smul_one_kronecker_eq_mul_mul`,
  `submatrix_prodCongr_levelZeroDiracAt_eq_mul_mul`: with an even spin intertwiner `S S' = 1` of
  `R` fixing `γ₅`, `F₀ = D_z + c P` and `F_y = F₀ + i y γ₅` at the chamber lifts `Φ` of a lattice
  map are `(1 ⊗ S) F (1 ⊗ S')` for the pulled-back link field and the transported coarse mean.
* `submatrix_levelZeroReference_blockSymm_smul`: the references `F_y(A^W)` of the auxiliary tori
  (`chartFoldLinkField_linkEquiv_blockSymm_smul`, `chartBlockLabel_blockSymm_smul_iff`);
  `submatrix_chamberDiracC_add_blockMeanUnits_blockSymm_smul`,
  `submatrix_levelZeroDiracAt_blockSymm_smul`: `F₀(A)`, `F_y(A)` on the torus, the phases
  transported by `Φ`.
* `submatrix_levelZeroLocalOperator_blockSymm_smul`, `submatrix_levelZeroPiece_blockSymm_smul`,
  `submatrix_levelZeroDefect_blockSymm_smul`, `submatrix_levelZeroPolymerKernel_blockSymm_smul`:
  the local operators, pieces, defects and polymer propagators `S_{0,y}(σ Z)` (the side-`a` forms
  `submatrix_localOfRef_cornerChart_blockSymm_smul`,
  `submatrix_cutoffMatrix_chartInverse_blockSymm_smul`,
  `submatrix_lie_cutoffMatrix_chartInverse_blockSymm_smul`,
  `Parametrix.submatrix_polymerKernel_comp_equiv`).
* `localDeterminantZero_submatrix`: `Ẽ₀` is invariant under relabellings.
* `localDeterminantZero_levelZero_pullback_blockSymm`,
  `symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm`: reduction of the `k = 0`
  covariance to an even spin intertwiner fixing `γ₅`, at FBM1's level-zero phases
  `e^{i q τ A}` (`nestedPhaseMap_pullback_blockSymm`).
* `symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm_fromBlocks`: **FBM1
  Proposition 6.1 at `k = 0`, `E^d₀` covariant under the lattice step group**, in the doubled
  spinors at FBM1's level-zero data (`exists_bondHopping_intertwiner_fromBlocks`,
  `isTorusBlocks_levelZero`).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix CubicalCochain
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Aligned blocks under the block symmetries -/

/-- **The block symmetries of odd side `ℓ` permute aligned blocks of side `ℓ`**: for aligned
blocks `β` of side `ℓ` of the torus (`IsTorusBlocks`) and `g = blockSymm ℓ r a`,
`β (g x) = β (g x') ↔ β x = β x'` (`cubeIndex_blockSymm_smul`). -/
theorem IsTorusBlocks.blockSymm_smul_iff {ι B : Type*} {N ℓ : ℕ} [NeZero N] [NeZero ℓ]
    {β : (ι → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (hℓ : Odd ℓ) (r : SignedPerm ι)
    (a : ι → ℤ) (x x' : ι → ZMod N) :
    β (blockSymm ℓ r a • x) = β (blockSymm ℓ r a • x') ↔ β x = β x' := by
  obtain ⟨T, hT⟩ := hβ.1
  have : NeZero T := ⟨by rintro rfl; exact NeZero.ne N (by rw [hT, mul_zero])⟩
  have hc : ∀ y y' : ι → ZMod N, (∀ ν, (y ν).val / ℓ = (y' ν).val / ℓ) ↔
      LatticeGauge.cubeIndex ℓ T y = LatticeGauge.cubeIndex ℓ T y' := fun y y' ↦ by
    have hb : ∀ v : ZMod N, v.val / ℓ < T := fun v ↦
      Nat.div_lt_of_lt_mul (v.val_lt.trans_eq hT)
    simp only [funext_iff, LatticeGauge.cubeIndex]
    refine forall_congr' fun ν ↦ ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hb _), ZMod.val_cast_of_lt (hb _)] at h'
  rw [hβ.2, hβ.2, hc, hc, cubeIndex_blockSymm_smul hℓ hT.symm,
    cubeIndex_blockSymm_smul hℓ hT.symm, smul_left_cancel_iff]

/-! ### The level-zero operators under lattice maps -/

section Lift

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X] {s : Type*} [DecidableEq s] [Fintype s] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y}

/-- **Covariance of `F₀ = D_z + c P`** under a lattice map with an even spin intertwiner: with
`Φ = chamberEquiv φ R` on the chamber sites and `P(Φ ·, Φ ·) = (1 ⊗ S) P' (1 ⊗ S')`,
`(D_{z'} + c P)(Φ ·, Φ ·) = (1 ⊗ S) (D_z + c P') (1 ⊗ S')`
(`submatrix_prodCongr_chamberDiracC_eq_mul_mul`). -/
theorem submatrix_prodCongr_chamberDiracC_add_smul_eq_mul_mul {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S')
    (P : Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ)
    (P' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hP : P.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) * P' *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S'))
    (c : ℂ) :
    (chamberDiracC p' γ w ρ M z' + c • P).submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (chamberDiracC p γ w ρ M z + c • P') *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  rw [show ∀ A B : Matrix ((Y × SignedPerm (Fin (n + 1))) × s)
      ((Y × SignedPerm (Fin (n + 1))) × s) ℂ,
      (A + c • B).submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      A.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) +
      c • B.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) from fun _ _ ↦ rfl,
    submatrix_prodCongr_chamberDiracC_eq_mul_mul M hφ hz hS hB, hP]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [DecidableEq s] [Fintype s] in
/-- A spin-diagonal `1 ⊗ Γ` is carried by every chamber lift: `(1 ⊗ Γ)(Φ ·, Φ ·) = 1 ⊗ Γ`. -/
theorem submatrix_prodCongr_one_kronecker (φ : X ≃ Y) (R : SignedPerm (Fin (n + 1)))
    (Γ : Matrix s s ℂ) :
    ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) (Y × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        Γ).submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ := by
  rw [show ((chamberEquiv φ R).prodCongr (Equiv.refl s) : _ → _) =
      Prod.map (chamberEquiv φ R) id from rfl, ← kroneckerMap_submatrix_submatrix,
    submatrix_one_equiv, submatrix_id_id]

omit [AddCommGroup X] [AddCommGroup Y] in
/-- **Adding `c (1 ⊗ γ₅)` keeps the covariance**: for `S S' = 1` with `S' γ₅ S = γ₅` and
`F(Φ ·, Φ ·) = (1 ⊗ S) F' (1 ⊗ S')`, the same holds for `F + c (1 ⊗ γ₅)`, `F' + c (1 ⊗ γ₅)`. -/
theorem submatrix_prodCongr_add_smul_one_kronecker_eq_mul_mul (φ : X ≃ Y)
    (R : SignedPerm (Fin (n + 1))) {S S' Γ : Matrix s s ℂ} (hS : S * S' = 1)
    (hΓ : S' * Γ * S = Γ)
    (F : Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hF : F.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) * F' *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S'))
    (c : ℂ) :
    (F + c • ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) (Y × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        Γ)).submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        (F' + c • ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
          Γ)) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
  have hΓ' : S * Γ * S' = Γ := by
    conv_lhs => rw [← hΓ]
    simp only [Matrix.mul_assoc]
    rw [hS, Matrix.mul_one, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  have hG : (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hΓ']
  rw [show (F + c • ((1 : Matrix (Y × SignedPerm (Fin (n + 1)))
      (Y × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)).submatrix
        ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      F.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) +
      c • ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) (Y × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        Γ).submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) from rfl,
    hF, submatrix_prodCongr_one_kronecker]
  conv_lhs => rw [hG]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Covariance of the level-zero operator** `F_y = D_z + b_L P + i y γ₅` under a lattice map
with an even spin intertwiner fixing `γ₅` (`S' γ₅ S = γ₅`): with `Φ = chamberEquiv φ R` and
`P(Φ ·, Φ ·) = (1 ⊗ S) P' (1 ⊗ S')`, `F_y(z', P)(Φ ·, Φ ·) = (1 ⊗ S) F_y(z, P') (1 ⊗ S')`. -/
theorem submatrix_prodCongr_levelZeroDiracAt_eq_mul_mul {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ) {φ : X ≃ Y} {R : SignedPerm (Fin (n + 1))}
    (hφ : ∀ x v, φ (x + p v) = φ x + p' (R • v))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p' z' (chamberMap φ R x) i = bondPhaseC p z x i)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r i, bondHopping γ w ρ (R * r) i = S * bondHopping γ w ρ r i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ)
    (P : Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ)
    (P' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hP : P.submatrix ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) * P' *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S'))
    (bL y : ℝ) :
    (levelZeroDiracAt p' γ w ρ M z' Γ P bL y).submatrix
        ((chamberEquiv φ R).prodCongr (Equiv.refl s))
        ((chamberEquiv φ R).prodCongr (Equiv.refl s)) =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
        levelZeroDiracAt p γ w ρ M z Γ P' bL y *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') :=
  submatrix_prodCongr_add_smul_one_kronecker_eq_mul_mul φ R hS hΓ _ _
    (submatrix_prodCongr_chamberDiracC_add_smul_eq_mul_mul M hφ hz hS hB P P' hP bL) _

end Lift

/-! ### The level-zero pieces under the block symmetries -/

section Pieces

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

open ZMod

/-- **Covariance of the level-zero references under the block symmetries** (FBM1 §3.3 at
`k = 0`): for FBM1's aligned windows (`ℓ ∣ s`, `ℓ` and `s / ℓ` odd, `s K = N`),
`g = blockSymm s r b` on the torus, `g_K = blockSymm 1 r b` on the cubes, `h = blockSymm w r 0`
on the auxiliary torus (`w = chartWidth ℓ J`) and an even spin intertwiner `S S' = 1` of `r`
with `S' γ₅ S = γ₅`, the reference of the cube `g_K k` at `e^{i q A}` and the phases `φ_L`, at
the chamber lifts of `h`, is `(1 ⊗ S) R (1 ⊗ S')` for the reference `R` of `k` at
`e^{i q φ_g* A}` and the phases `φ_L ∘ Φ`, `Φ` the chamber lift of `g`. -/
theorem submatrix_levelZeroReference_blockSymm_smul {N K ℓ J sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ))
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    (k : Fin (n + 1) → ZMod K) :
    (levelZeroReference γ w ρ ℓ M Γ bL J sc (expLinkC q A) φL y (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroReference γ w ρ ℓ M Γ bL J sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S') := by
  have hp := torusCast_single (ι := Fin (n + 1)) (chartSide ℓ J)
  have hR := signedPerm_toLatticeIsometry (blockSymm (chartWidth ℓ J) r 0) hp
  have hφ : ∀ x v, MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)
      (x + torusCast (chartSide ℓ J) v) =
      MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0) x + torusCast (chartSide ℓ J) (r • v) :=
    fun x v ↦ by
      have h := ((blockSymm (chartWidth ℓ J) r 0).toLatticeIsometry hp).toFun_add x v
      rw [hR] at h
      exact h
  have hz : ∀ x i, bondPhaseC (torusCast (chartSide ℓ J))
      (chartFoldLinkField (torusCast N) ℓ J sc (blockSymm 1 r b • k) (expLinkC q A))
      (chamberMap (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r x) i =
      bondPhaseC (torusCast (chartSide ℓ J))
        (chartFoldLinkField (torusCast N) ℓ J sc k
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))) x i := fun x i ↦ by
    have h := bondPhaseC_chamberMap_of_linkEquiv
      ((blockSymm (chartWidth ℓ J) r 0).toLatticeIsometry hp)
      (chartFoldLinkField_linkEquiv_blockSymm_smul hNK hℓ hdvd hodd r b k
        (fun x ν ↦ expLinkC_pullback_linkEquiv
          ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)) q A x ν)) x i
    rw [hR] at h
    exact h
  have hβ := blockMeanUnits_congr_of_iff (s := s)
    (β' := (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
      fun ν ↦ (v.1 ν).val / ℓ) ∘
        ⇑(chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r))
    (β := fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
      fun ν ↦ (v.1 ν).val / ℓ)
    (fun v v' ↦ chartBlockLabel_blockSymm_smul_iff hℓ r v.1 v'.1)
  have hψ : (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
      φL (chartSite (torusCast N) ℓ J sc (blockSymm 1 r b • k) (chartFold ℓ J v.1), v.2)) ∘
        ⇑(chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r) =
      fun v ↦ (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r)
        (chartSite (torusCast N) ℓ J sc k (chartFold ℓ J v.1), v.2) := by
    funext v
    simp only [Function.comp_apply, chamberEquiv_apply, chamberMap, MulAction.toPerm_apply]
    rw [chartSite_chartFold_blockSymm_smul hNK hℓ hdvd hodd (torusCast_single N) r b k]
  have hP : (blockMeanUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
        fun ν ↦ (v.1 ν).val / ℓ)
      (fun v ↦ φL (chartSite (torusCast N) ℓ J sc (blockSymm 1 r b • k)
        (chartFold ℓ J v.1), v.2))).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        blockMeanUnits (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
          fun ν ↦ (v.1 ν).val / ℓ)
          (fun v ↦ (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r)
            (chartSite (torusCast N) ℓ J sc k (chartFold ℓ J v.1), v.2)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S') := by
    rw [submatrix_blockMeanUnits, hβ, hψ, kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one, Matrix.mul_one]
  rw [levelZeroReference, levelZeroReference]
  exact submatrix_prodCongr_levelZeroDiracAt_eq_mul_mul M hφ hz hS hB hΓ _ _ hP bL y

/-- **Covariance of FBM1's `F₀ = D_A + c P_L` on the torus under the block symmetries**: for
aligned blocks `β` of odd side `ℓ` (`IsTorusBlocks`), `ℓ ∣ s` with `s / ℓ` odd,
`g = blockSymm s r b` with chamber lift `Φ` and an even spin intertwiner `S S' = 1` of `r`,
`(D_{e^{iqA}} + c Π_{φ_L})(Φ ·, Φ ·) = (1 ⊗ S) (D_{e^{iq φ_g* A}} + c Π_{φ_L ∘ Φ}) (1 ⊗ S')`. -/
theorem submatrix_chamberDiracC_add_blockMeanUnits_blockSymm_smul {N ℓ sc : ℕ} [NeZero N]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ))
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S') (c : ℂ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) :
    (chamberDiracC (torusCast N) γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s) (fun v ↦ β v.1) φL).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        (chamberDiracC (torusCast N) γ w ρ M
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) +
          c • blockMeanUnits (fun v ↦ β v.1)
            (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r)) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hp := torusCast_single (ι := Fin (n + 1)) N
  have hRr := signedPerm_toLatticeIsometry (blockSymm sc r b) hp
  have hφ : ∀ x v, MulAction.toPerm (blockSymm sc r b) (x + torusCast N v) =
      MulAction.toPerm (blockSymm sc r b) x + torusCast N (r • v) := fun x v ↦ by
    have h := ((blockSymm sc r b).toLatticeIsometry hp).toFun_add x v
    rw [hRr] at h
    exact h
  have hz : ∀ x i, bondPhaseC (torusCast N) (expLinkC q A)
      (chamberMap (MulAction.toPerm (blockSymm sc r b)) r x) i =
      bondPhaseC (torusCast N) (expLinkC q (pullback
          ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
          ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
          ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
          (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) x i := fun x i ↦ by
    have h := bondPhaseC_expLinkC_pullback ((blockSymm sc r b).toLatticeIsometry hp) q A x i
    rw [hRr] at h
    exact h
  obtain ⟨a', hg⟩ : ∃ a', blockSymm sc r b = blockSymm ℓ r a' := ⟨_, by
    conv_lhs => rw [← Nat.div_mul_cancel hdvd]
    exact blockSymm_mul_eq hℓ hodd r b⟩
  have hβ' := blockMeanUnits_congr_of_iff (s := s)
    (β' := (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) ∘
      ⇑(chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r))
    (β := fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v v' ↦ by
      change β (blockSymm sc r b • v.1) = β (blockSymm sc r b • v'.1) ↔ β v.1 = β v'.1
      rw [hg]
      exact hβ.blockSymm_smul_iff hℓ r a' v.1 v'.1)
  have hP : (blockMeanUnits (s := s) (fun v ↦ β v.1) φL).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        blockMeanUnits (fun v ↦ β v.1) (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
    rw [submatrix_blockMeanUnits, hβ', kronecker_one_mul_blockMeanUnits, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one, Matrix.mul_one]
  exact submatrix_prodCongr_chamberDiracC_add_smul_eq_mul_mul M hφ hz hS hB _ _ hP c

/-- **Covariance of FBM1's level-zero operator on the torus** `F_y(A) = D_A + b_L Π_{φ_L} + i y γ₅`
under the block symmetries (`submatrix_chamberDiracC_add_blockMeanUnits_blockSymm_smul`,
`S' γ₅ S = γ₅`). -/
theorem submatrix_levelZeroDiracAt_blockSymm_smul {N ℓ sc : ℕ} [NeZero N] [NeZero ℓ]
    {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β)
    (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ) :
    (levelZeroDiracAt (torusCast N) γ w ρ M (expLinkC q A) Γ
        (blockMeanUnits (fun v ↦ β v.1) φL) bL y).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroDiracAt (torusCast N) γ w ρ M
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) Γ
          (blockMeanUnits (fun v ↦ β v.1)
            (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r)) bL y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') :=
  submatrix_prodCongr_add_smul_one_kronecker_eq_mul_mul _ r hS hΓ _ _
    (submatrix_chamberDiracC_add_blockMeanUnits_blockSymm_smul hβ hℓ hdvd hodd M q r b hS hB
      (bL : ℂ) A φL) _

end Pieces

/-! ### The level-zero local inverses and polymer propagators -/

section Walk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

open ZMod

/-- **Covariance of the level-zero local operators** under the block symmetries: in the setting of
`submatrix_levelZeroReference_blockSymm_smul` with aligned blocks `β` of side `ℓ` and an embedded
chamber `w ≤ N`, the local operator of the cube `g_K k` at `e^{i q A}`, `φ_L`, at the chamber
lifts of `h`, is `(1 ⊗ S)` times the local operator of `k` at `e^{i q φ_g* A}`, `φ_L ∘ Φ` times
`(1 ⊗ S')` (`submatrix_localOfRef_cornerChart_blockSymm_smul`). -/
theorem submatrix_levelZeroLocalOperator_blockSymm_smul {N K ℓ J sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ J ≤ N) {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ) (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    (k : Fin (n + 1) → ZMod K) :
    (levelZeroLocalOperator γ w ρ (torusCast N) β ℓ M Γ bL J sc (expLinkC q A) φL y
        (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r).prodCongr
          (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm (chartWidth ℓ J) r 0)) r).prodCongr
          (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroLocalOperator γ w ρ (torusCast N) β ℓ M Γ bL J sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
          S') :=
  submatrix_localOfRef_cornerChart_blockSymm_smul hNK hℓ hdvd hodd hN r b S S' _ _ _ _ k
    (submatrix_levelZeroReference_blockSymm_smul hNK hℓ hdvd hodd M q r b hS hB hΓ bL A φL y k)
    (submatrix_levelZeroDiracAt_blockSymm_smul hβ hℓ hdvd hodd M q r b hS hB hΓ bL A φL y)

/-- **Covariance of the level-zero pieces** `h_k S_k h_k` (FBM1's window `J = ⌊3 (s / ℓ) / 2⌋`):
the piece of `g_K k` at `e^{i q A}`, `φ_L`, at the chamber lifts of `g`, is `(1 ⊗ S)` times the
piece of `k` at `e^{i q φ_g* A}`, `φ_L ∘ Φ` times `(1 ⊗ S')`. -/
theorem submatrix_levelZeroPiece_blockSymm_smul {N K ℓ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    (k : Fin (n + 1) → ZMod K) :
    (levelZeroPiece γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL y
        (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroPiece γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') :=
  submatrix_cutoffMatrix_chartInverse_blockSymm_smul hNK hℓ hdvd hodd hN r b hS _ _ k
    (submatrix_levelZeroLocalOperator_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hS hB hΓ bL A
      φL y k)

/-- **Covariance of the level-zero defects** `⁅h_k, F_y⁆ S_k h_k`. -/
theorem submatrix_levelZeroDefect_blockSymm_smul {N K ℓ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    (k : Fin (n + 1) → ZMod K) :
    (levelZeroDefect γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL y
        (blockSymm 1 r b • k)).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroDefect γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) y k *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') :=
  submatrix_lie_cutoffMatrix_chartInverse_blockSymm_smul hNK hℓ hdvd hodd hN r b hS _ _ _ _ k
    (submatrix_levelZeroLocalOperator_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hS hB hΓ bL A
      φL y k)
    (submatrix_levelZeroDiracAt_blockSymm_smul hβ hℓ hdvd hodd M q r b hS hB hΓ bL A φL y)

/-- **Covariance of FBM1's level-zero polymer propagators** `S_{0,y}(Z, A)` under the block
symmetries: for supports with `X' (g_K c) = σ (X' c)`, the propagator of `σ Z` at `e^{i q A}`,
`φ_L`, at the chamber lifts of `g`, is `(1 ⊗ S) S_{0,y}(Z) (1 ⊗ S')` at `e^{i q φ_g* A}`,
`φ_L ∘ Φ` (`Parametrix.submatrix_polymerKernel_comp_equiv`). -/
theorem submatrix_levelZeroPolymerKernel_blockSymm_smul {N K ℓ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (b : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r b • c) = (X' c).image σ) (Z : Finset κ') (y : ℝ) :
    (levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A) φL X' (Z.image σ)
        y).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s)) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r b).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (φL ∘ chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r) X' Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  exact submatrix_polymerKernel_comp_equiv
    ((chamberEquiv (MulAction.toPerm (blockSymm sc r b)) r).prodCongr (Equiv.refl s))
    (MulAction.toPerm (blockSymm 1 r b))
    ⟨(1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S,
      (1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S',
      by rw [← mul_kronecker_mul, Matrix.one_mul, hS, one_kronecker_one],
      by rw [← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one]⟩
    (fun k ↦ submatrix_levelZeroPiece_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hS hB hΓ bL
      A φL y k)
    (fun k ↦ submatrix_levelZeroDefect_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r b hS hB hΓ bL
      A φL y k) X' σ hX Z

end Walk

/-! ### The level-zero local determinant terms -/

section Determinant

open ZMod

/-- **The level-zero term is invariant under relabellings** `e` of the indices:
`F₀(e ·, e ·)`, `S(e ·, e ·)` and `G_y(e ·, e ·)` give the same term (the traces are). -/
theorem localDeterminantZero_submatrix {V : Type*} [Fintype V]
    (F S : Matrix V V ℂ) (G : ℝ → Matrix V V ℂ) (e : V ≃ V) :
    localDeterminantZero (F.submatrix e e) (S.submatrix e e) (fun y ↦ (G y).submatrix e e) =
      localDeterminantZero F S G := by
  have htr : ∀ A : Matrix V V ℂ, (A.submatrix e e).trace = A.trace := fun A ↦
    Equiv.sum_comp e (fun i ↦ A i i)
  simp only [localDeterminantZero, submatrix_mul_equiv, htr]

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **Reduction of FBM1 Proposition 6.1 at `k = 0` ("`Ẽ₀` covariant under the lattice step
group") to an even spin intertwiner**: for aligned blocks `β` of odd side `ℓ` (`IsTorusBlocks`),
FBM1's aligned windows (`ℓ ∣ s`, `s / ℓ` odd, `s K = N`, embedded chambers), the level-zero
phases `φ_L(A) = e^{i q τ A}` (`nestedPhaseMap (torusCast N) ℓ 1 torusLift`), a block symmetry
`g = blockSymm s r t`, an even spin intertwiner `S S' = 1` of `r` with `S' γ₅ S = γ₅`
(`exists_bondHopping_intertwiner_fromBlocks` in FBM1's doubled spinors) and supports with
`X' (g_K c) = σ (X' c)`: `Ẽ₀(Z, φ_g* A) = Ẽ₀(σ Z, A)`. The phases of `φ_g* A` are those of `A`
at the chamber lift `Φ` of `g` (`nestedPhaseMap_pullback_blockSymm`), `F₀` and `S_{0,y}` are
conjugated by `1 ⊗ S` at `Φ` (`submatrix_chamberDiracC_add_blockMeanUnits_blockSymm_smul`,
`submatrix_levelZeroPolymerKernel_blockSymm_smul`), and the traces do not see either
(`localDeterminantZero_submatrix`, `localDeterminantZero_conj`). -/
theorem localDeterminantZero_levelZero_pullback_blockSymm {N K ℓ sc : ℕ} [NeZero N] [NeZero K]
    [NeZero ℓ] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    localDeterminantZero
        (chamberDiracC (torusCast N) γ w ρ M
            (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).sign
              (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift)
              (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).toFun
                ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).dirs
                ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).sign
                (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift)
            (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).toFun
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).dirs
              ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).sign
              (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A)) X' Z) =
      localDeterminantZero
        (chamberDiracC (torusCast N) γ w ρ M (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) A))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) A) X' (Z.image σ)) := by
  obtain ⟨a', hg⟩ : ∃ a', blockSymm sc r t = blockSymm (ℓ ^ 1) r a' := ⟨_, by
    rw [pow_one]
    conv_lhs => rw [← Nat.div_mul_cancel hdvd]
    exact blockSymm_mul_eq hℓ hodd r t⟩
  have hψ : expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift)
      (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).toFun
        ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).dirs
        ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A) =
      expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) A ∘
        chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r := by
    funext v
    ext
    rw [coe_expPhaseC, Function.comp_apply, coe_expPhaseC, hg,
      nestedPhaseMap_pullback_blockSymm hℓ (by rw [pow_one]; exact hβ.1)]
    rfl
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hΓ' : S * Γ * S' = Γ := by
    conv_lhs => rw [← hΓ]
    simp only [Matrix.mul_assoc]
    rw [hS, Matrix.mul_one, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  have hF := submatrix_chamberDiracC_add_blockMeanUnits_blockSymm_smul hβ hℓ hdvd hodd M q r t
    hS hB (bL : ℂ) A (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) A)
  have hK : (fun y ↦ (levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q A)
      (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) A) X' (Z.image σ) y).submatrix
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))
        ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s))) =
      fun y ↦ ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S) *
        levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc
          (expLinkC q (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).toFun
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).dirs
            ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).sign
            (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A))
          (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) A ∘
            chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r) X' Z y *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ S') :=
    funext fun y ↦ submatrix_levelZeroPolymerKernel_blockSymm_smul hβ hNK hℓ hdvd hodd hN M q r t
      hS hB hΓ bL A _ X' σ hX Z y
  rw [← hψ] at hF hK
  have hKK : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hS', one_kronecker_one]
  have hKΓ : ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') =
      (1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hΓ']
  conv_rhs => rw [← localDeterminantZero_submatrix _ _ _
    ((chamberEquiv (MulAction.toPerm (blockSymm sc r t)) r).prodCongr (Equiv.refl s)), hF,
    submatrix_prodCongr_one_kronecker, hK]
  exact (localDeterminantZero_conj _ _ _ hKK hKΓ).symm

/-- **Reduction of FBM1 Proposition 6.1 at `k = 0` ("`E^d₀` covariant under the lattice step
group") to an even spin intertwiner**: in the setting of
`localDeterminantZero_levelZero_pullback_blockSymm`, the symmetrized level-zero terms
`E^d₀(Z, A) = ¼ (Ẽ₀(Z, A) + Ẽ₀(Z, -A) + conj Ẽ₀(Z, Ā) + conj Ẽ₀(Z, -Ā))` satisfy
`E^d₀(Z, φ_g* A) = E^d₀(σ Z, A)` (`symmetrizedTerm_comp_eq`). -/
theorem symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm {N K ℓ sc : ℕ}
    [NeZero N] [NeZero K] [NeZero ℓ] {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = N) (hℓ : Odd ℓ)
    (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hN : chartWidth ℓ (3 * (sc / ℓ) / 2) ≤ N)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M q : ℝ)
    (r : SignedPerm (Fin (n + 1))) (t : Fin (n + 1) → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {Γ : Matrix s s ℂ} (hΓ : S' * Γ * S = Γ) (bL : ℝ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (σ : κ' ≃ κ')
    (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ) (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (torusCast N) γ w ρ M (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) B))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q B)
          (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) B) X' Z))
        (pullback ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).toFun
          ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).dirs
          ((blockSymm sc r t).toLatticeIsometry (torusCast_single N)).sign
          (fun μ ↦ torusCast N (Pi.single μ 1)) 1 A) =
      symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (torusCast N) γ w ρ M (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) B))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (torusCast N) β ℓ M Γ bL sc (expLinkC q B)
          (expPhaseC q (nestedPhaseMap (torusCast N) ℓ 1 torusLift) B) X' (Z.image σ))) A :=
  symmetrizedTerm_comp_eq (fun A ↦ map_neg _ A) (fun A ↦ (star_pullback _ _ _ _ _ A).symm)
    (fun A ↦ localDeterminantZero_levelZero_pullback_blockSymm hβ hNK hℓ hdvd hodd hN γ w ρ M q
      r t hS hB hΓ bL X' σ hX Z A) A

end Determinant

/-! ### FBM1's level-zero terms in the doubled spinors -/

section Doubled

open ZMod EuclideanSpace

variable {n : ℕ} {u : Type*} [Fintype u] [DecidableEq u] {σ : Fin (n + 1) → Matrix u u ℂ}

/-- **FBM1 Proposition 6.1 at `k = 0`, "`E^d₀` covariant under the lattice step group"**, in the
doubled spinors at FBM1's level-zero data: for `γ = diag(σ, -σ)` (`σ` a Clifford family; FBM1's
chamber spinors at the Pauli matrices), `γ₅ = (0 1; 1 0)`, the unit torus `(ℤ/L^0 L N')^{n+1}`
with its `L`-blocks (`L` odd), the level-zero phases `e^{i q τ A}`, FBM1's windows (`L ∣ s`,
`s / L` odd, `s K = L^0 L N'`, `3 s + L ≤ L^0 L N'`), every block symmetry `g = blockSymm s r t`
and supports with `X' (g_K c) = σ' (X' c)`: `E^d₀(Z, φ_g* A) = E^d₀(σ' Z, A)`. The spin
intertwiner is `exists_bondHopping_intertwiner_fromBlocks`; the blocks are
`isTorusBlocks_levelZero`. -/
theorem symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm_fromBlocks
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) {L N' K sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (M bL q : ℝ) (r : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 1) → ℤ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (σ' : κ' ≃ κ') (hX : ∀ c, X' (blockSymm 1 r t • c) = (X' c).image σ') (Z : Finset κ')
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
            (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := u ⊕ u)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) B))
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (levelZeroPolymerKernel (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M (fromBlocks 0 1 1 0) bL
          sc (expLinkC q B) (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) B) X' Z))
        (pullback ((blockSymm sc r t).toLatticeIsometry
            (torusCast_single (L ^ 0 * (L * N')))).toFun
          ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).dirs
          ((blockSymm sc r t).toLatticeIsometry (torusCast_single (L ^ 0 * (L * N')))).sign
          (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 A) =
      symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
            (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := u ⊕ u)
            (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) B))
        (1 ⊗ₖ fromBlocks 0 1 1 0)
        (levelZeroPolymerKernel (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M (fromBlocks 0 1 1 0) bL
          sc (expLinkC q B) (expPhaseC q (nestedPhaseMap (torusCast _) L 1 torusLift) B) X'
          (Z.image σ'))) A := by
  obtain ⟨S, S', hS, hB, hΓ⟩ := exists_bondHopping_intertwiner_fromBlocks hσσ w ρ r
  have hN : chartWidth L (3 * (sc / L) / 2) ≤ L ^ 0 * (L * N') := by
    rw [chartWidth_three_mul_div_two hdvd hodd]
    omega
  exact symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm isTorusBlocks_levelZero
    hNK hL hdvd hodd hN _ w ρ M q r t hS hB hΓ bL X' σ' hX Z A

end Doubled

end AffineSignedPerm
