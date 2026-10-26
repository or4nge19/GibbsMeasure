/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockBloch
public import GibbsMeasure.Model.ChamberDirac.CellPeriodicity
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlochNorm

/-!
# Bloch factorization of the block torus operator

Multiplying the coarse Bloch fibre by its within-cell character changes the boundary twist into
a constant link field and conjugates the block mean by the cell phase. Thus each fibre of
`blockTorusOperator` is conjugate to `cellOperator` at `θ + 2π k / J`. The finite torus determinant
is the product of these cell determinants, with no spectral hypotheses; invertibility and the
log-norm identity follow from the same factorization. The `L²` inverse norm is exactly the
maximum of the sampled cell inverse norms, since the within-cell characters are unitary.
-/

@[expose] public section

noncomputable section

open Function Matrix Finset Real
open scoped Kronecker Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n ℓ J : ℕ} [NeZero ℓ] [NeZero J] {s : Type*} [Fintype s] [DecidableEq s]

omit [Fintype s] [DecidableEq s] in
/-- The fine character restricted to a cell is its periodic-gauge phase. -/
theorem torusChar_offset_eq_cellPhase (k : Fin (n + 1) → ZMod J)
    (r : Fin (n + 1) → ZMod ℓ) (g : SignedPerm (Fin (n + 1))) :
    ZMod.torusChar (ℓ * J) (fun ν ↦ ((k ν).val : ZMod (ℓ * J)))
      (fun ν ↦ ((r ν).val : ZMod (ℓ * J))) =
      (cellPhase ℓ (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ)) (r, g) : ℂ) := by
  have hk : (fun ν ↦ ((k ν).val : ZMod (ℓ * J))) =
      fun ν ↦ (((k ν).val : ℤ) : ZMod (ℓ * J)) := by simp
  have hr (ν : Fin (n + 1)) : (((r ν).val : ZMod (ℓ * J))).val = (r ν).val :=
    ZMod.val_natCast_of_lt ((r ν).val_lt.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos J)))
  rw [hk, ZMod.torusChar_intCast, coe_cellPhase]
  simp only [hr, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Int.cast_natCast, Nat.cast_mul]
  congr 1
  simp only [Finset.sum_div, div_mul_eq_mul_div, Finset.sum_mul]
  apply sum_congr rfl
  intro ν _
  ring

/-- The within-cell character identifies a coarse Bloch fibre with the periodic-gauge chamber
operator at the shifted constant connection. -/
theorem blochSymbol_chamberDirac_blockChart_mul_diagonal
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (φ : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ZMod J) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    let η := cellPhase ℓ (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ))
    let Φ := diagonal fun a : ((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s ↦
      (η a.1 : ℂ)
    ((chamberDirac p γ w ρ mass (constantLink φ)).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm).blochSymbol k * Φ =
      Φ * chamberDirac (q.comp p) γ w ρ mass
        (constantLink (blochMomentum φ (fun ν ↦ ((k ν).val : ZMod (ℓ * J))))) := by
  dsimp only
  let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
    (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
  let η := cellPhase ℓ (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ))
  let Φ := diagonal fun a : ((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s ↦
    (η a.1 : ℂ)
  let P : Fin (n + 1) → ZMod (ℓ * J) := fun ν ↦ ((k ν).val : ZMod (ℓ * J))
  let e := chamberBlockEquiv (n := n) (ℓ := ℓ) (J := J) (s := s)
  have hqr (z : Fin (n + 1) → ZMod J) (r : Fin (n + 1) → ZMod ℓ) :
      q ((ZMod.piBlockEquiv ℓ J _).symm (z, r)) = r := by
    ext ν
    simpa [q, AddMonoidHom.piMap_apply, ZMod.piBlockEquiv_symm_apply,
      ZMod.blockEquiv_symm_apply] using
      ZMod.cast_cast_zmod_of_le (Nat.le_mul_of_pos_right ℓ (NeZero.pos J)) (r ν)
  have hchar (z : Fin (n + 1) → ZMod J) (r : Fin (n + 1) → ZMod ℓ)
      (g : SignedPerm (Fin (n + 1))) :
      ZMod.torusChar (ℓ * J) P ((ZMod.piBlockEquiv ℓ J _).symm (z, r)) =
        ZMod.torusChar J k z * (η (r, g) : ℂ) := by
    rw [ZMod.torusChar_piBlockEquiv_symm]
    have hk : (fun ν ↦ ZMod.coarseMomentum ℓ J (P ν)) = k := by
      ext ν
      simp [P, ZMod.coarseMomentum]
    rw [hk]
    congr 1
    exact torusChar_offset_eq_cellPhase k r g
  have hwave (f : ((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s → ℂ) :
      ZMod.blochWave k (Φ *ᵥ f) ∘ e =
        fun a ↦ ZMod.torusChar (ℓ * J) P a.1.1 * f ((q a.1.1, a.1.2), a.2) := by
    funext ⟨⟨x, g⟩, α⟩
    obtain ⟨⟨z, r⟩, rfl⟩ := (ZMod.piBlockEquiv ℓ J (Fin (n + 1))).symm.surjective x
    have he : e (((ZMod.piBlockEquiv ℓ J _).symm (z, r), g), α) = (z, ((r, g), α)) :=
      e.apply_symm_apply (z, ((r, g), α))
    simp only [Function.comp_apply, he, ZMod.blochWave_apply, Φ, mulVec_diagonal, hqr]
    rw [hchar z r g]
    ring
  refine (toLin' : Matrix _ _ ℂ ≃ₗ[ℂ] _).injective (LinearMap.ext fun f ↦ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec]
  apply (isTorusInvariant_chamberDirac_blockChart p γ w ρ mass φ).blochSymbol_mulVec_eq
  rw [submatrix_mulVec_equiv, Equiv.symm_symm, hwave,
    chamberDirac_mulVec_torusChar_comp p γ w ρ mass hp q φ P]
  funext a
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    congrFun (hwave (chamberDirac (q.comp p) γ w ρ mass
      (constantLink (blochMomentum φ P)) *ᵥ f)) (e.symm a) |>.symm

/-- The block-penalized operator on a torus of `J` cells per side and mesh `1 / ℓ`.
The momentum offset `θ` gives the link field `exp (i θ / ℓ)` and the cell mean phases
`exp (i θ · r / ℓ)`, where `r` is the position within the block. -/
def blockTorusOperator
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) :
    Matrix (((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  let e := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
  (ℓ : ℂ) • chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i)
    (constantLink fun ν ↦ θ ν / ℓ) + (μ : ℂ) • 1 +
    (b : ℂ) • blockMeanUnits (fun v ↦ (e v).1)
      (fun v ↦ cellPhase ℓ (fun ν ↦ (θ ν : ℂ)) (e v).2)

omit [Fintype s] in
/-- In the block chart the averaging term is a copy of the cell mean at each coarse site. -/
theorem submatrix_blockTorusOperator
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) :
    (blockTorusOperator p γ w ρ μ b θ).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm =
      (ℓ : ℂ) • (chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i)
        (constantLink fun ν ↦ θ ν / ℓ)).submatrix
          chamberBlockEquiv.symm chamberBlockEquiv.symm + (μ : ℂ) • 1 +
      (b : ℂ) • ((1 : Matrix (Fin (n + 1) → ZMod J) _ ℂ) ⊗ₖ
        blockMeanUnits (s := s) (fun _ ↦ ()) (cellPhase ℓ (fun ν ↦ (θ ν : ℂ)))) := by
  simp only [blockTorusOperator, submatrix_add, submatrix_smul, Pi.add_apply, Pi.smul_apply,
    submatrix_one_equiv, submatrix_blockMeanUnits_chamberBlockEquiv]

omit [Fintype s] in
/-- The block-penalized operator commutes with translations by one full cell. -/
theorem isTorusInvariant_blockTorusOperator
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) :
    ((blockTorusOperator p γ w ρ μ b θ).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm).IsTorusInvariant := by
  rw [submatrix_blockTorusOperator]
  exact (((isTorusInvariant_chamberDirac_blockChart p γ w ρ _ _).smul _).add
    (isTorusInvariant_one.smul _)).add ((isTorusInvariant_one_kronecker _).smul _)

/-- A block Bloch symbol of the torus operator is conjugate to the cell operator at
`θ + 2π k / J`. -/
theorem blochSymbol_blockTorusOperator_mul_diagonal
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ZMod J) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    let η := cellPhase ℓ (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ))
    let Φ := diagonal fun a : ((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s ↦
      (η a.1 : ℂ)
    ((blockTorusOperator p γ w ρ μ b θ).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm).blochSymbol k * Φ =
      Φ * cellOperator (q.comp p) γ w ρ μ b
        (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ)) := by
  dsimp only
  let η := cellPhase ℓ (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ))
  let Φ := diagonal fun a : ((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s ↦
    (η a.1 : ℂ)
  have hphase : cellPhase ℓ (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ)) =
      fun v ↦ cellPhase ℓ (fun ν ↦ (θ ν : ℂ)) v * η v := by
    simpa only [Pi.add_def, Pi.mul_def, Complex.ofReal_add, η] using
      cellPhase_add (N := ℓ) (fun ν ↦ (θ ν : ℂ))
        (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ))
  have hmean : blockMeanUnits (s := s) (fun _ ↦ ())
      (cellPhase ℓ (fun ν ↦ (θ ν : ℂ))) * Φ =
      Φ * blockMeanUnits (fun _ ↦ ())
        (cellPhase ℓ (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ))) := by
    rw [hphase, blockMeanUnits_mul_right, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      diagonal_mul_diagonal_inv, Matrix.one_mul]
  have hmom : blochMomentum (fun ν ↦ θ ν / ℓ)
      (fun ν ↦ ((k ν).val : ZMod (ℓ * J))) =
      fun ν ↦ (θ ν + 2 * π * (k ν).val / J) / ℓ := by
    funext ν
    have hv := ZMod.val_natCast_of_lt
      ((k ν).val_lt.trans_le (Nat.le_mul_of_pos_left J (NeZero.pos ℓ)))
    simp only [blochMomentum, hv, Nat.cast_mul]
    ring
  rw [submatrix_blockTorusOperator, blochSymbol_add, blochSymbol_add,
    blochSymbol_smul, blochSymbol_smul, blochSymbol_smul, blochSymbol_one,
    blochSymbol_one_kronecker, add_mul, add_mul, smul_mul, smul_mul, smul_mul,
    blochSymbol_chamberDirac_blockChart_mul_diagonal p hp, hmom, hmean,
    cellOperator_ofReal, blockMean, ← cellPhase_ofReal]
  simp only [mul_add, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Φ, η]

/-- The periodic-gauge change preserves the inverse norm of each Bloch symbol. -/
theorem l2_opNorm_inv_blochSymbol_blockTorusOperator
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ZMod J) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    ‖(((blockTorusOperator p γ w ρ μ b θ).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm).blochSymbol k)⁻¹‖ =
      ‖(cellOperator (q.comp p) γ w ρ μ b
        (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ)))⁻¹‖ := by
  let η := cellPhase ℓ (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ))
  let Φ := diagonal fun a : ((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s ↦
    (η a.1 : ℂ)
  have hΦu : Φ ∈ unitary (Matrix _ _ ℂ) := by
    apply mem_unitaryGroup_iff.mpr
    rw [star_eq_conjTranspose]
    simpa only [Φ, η, cellPhase_ofReal, Circle.toUnits_apply, Units.val_mk0] using
      diagonal_mul_conjTranspose_diagonal (s := s)
        (cellPhaseCircle ℓ (fun ν ↦ 2 * π * (k ν).val / J))
  have hΦ : Φ⁻¹ ∈ unitary (Matrix _ _ ℂ) := by
    rw [inv_eq_right_inv hΦu.2]
    exact Unitary.star_mem hΦu
  have h := blochSymbol_blockTorusOperator_mul_diagonal p hp γ w ρ μ b θ k
  dsimp only at h ⊢
  change _ * Φ = Φ * _ at h
  have hi := congrArg Inv.inv h
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev] at hi
  have hn := congrArg norm hi
  rwa [CStarRing.norm_mem_unitary_mul _ hΦ, CStarRing.norm_mul_mem_unitary _ hΦ] at hn

/-- The periodic-gauge change preserves each Bloch determinant. -/
theorem det_blochSymbol_blockTorusOperator
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ZMod J) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    (((blockTorusOperator p γ w ρ μ b θ).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm).blochSymbol k).det =
      (cellOperator (q.comp p) γ w ρ μ b
        (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ))).det := by
  let η := cellPhase ℓ (fun ν ↦ ((2 * π * (k ν).val / J : ℝ) : ℂ))
  let Φ := diagonal fun a : ((Fin (n + 1) → ZMod ℓ) × SignedPerm (Fin (n + 1))) × s ↦
    (η a.1 : ℂ)
  have hΦ : Φ.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ Units.ne_zero (η a.1)
  have h := congrArg Matrix.det
    (blochSymbol_blockTorusOperator_mul_diagonal p hp γ w ρ μ b θ k)
  rw [det_mul, det_mul] at h
  exact mul_right_cancel₀ hΦ (by simpa only [Φ, η, mul_comm] using h)

/-- The finite torus determinant is the product of the cell determinants sampled at the
shifted coarse momentum grid. No invertibility or spectral assumption is needed. -/
theorem det_blockTorusOperator_eq_prod
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    (blockTorusOperator p γ w ρ μ b θ).det =
      ∏ k : Fin (n + 1) → ZMod J, (cellOperator (q.comp p) γ w ρ μ b
        (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ))).det := by
  have h := (isTorusInvariant_blockTorusOperator p γ w ρ μ b θ).det_eq_prod_blochSymbol
  simpa only [det_submatrix_equiv_self, det_blochSymbol_blockTorusOperator p hp] using h

/-- Invertibility of the block torus operator is equivalent to invertibility of its sampled
cell operators. -/
theorem isUnit_blockTorusOperator_iff
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    IsUnit (blockTorusOperator p γ w ρ μ b θ) ↔
      ∀ k : Fin (n + 1) → ZMod J, IsUnit (cellOperator (q.comp p) γ w ρ μ b
        (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ))) := by
  simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_blockTorusOperator_eq_prod p hp,
    Finset.prod_ne_zero_iff, mem_univ, forall_const]

/-- The full torus inverse norm is the maximum of the sampled cell inverse norms.
The equality includes arbitrary real connection offsets. -/
theorem l2_opNorm_inv_blockTorusOperator_eq_iSup
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) (hu : IsUnit (blockTorusOperator p γ w ρ μ b θ)) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    ‖(blockTorusOperator p γ w ρ μ b θ)⁻¹‖ =
      ⨆ k : Fin (n + 1) → ZMod J, ‖(cellOperator (q.comp p) γ w ρ μ b
        (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ)))⁻¹‖ := by
  have hdet : IsUnit ((blockTorusOperator p γ w ρ μ b θ).submatrix
      chamberBlockEquiv.symm chamberBlockEquiv.symm).det := by
    simpa only [det_submatrix_equiv_self] using (isUnit_iff_isUnit_det _).mp hu
  have h := Matrix.IsTorusInvariant.l2_opNorm_inv_eq_iSup_blochSymbol_inv
    (isTorusInvariant_blockTorusOperator p γ w ρ μ b θ) hdet
  simpa only [inv_submatrix_equiv, l2_opNorm_submatrix_equiv,
    l2_opNorm_inv_blochSymbol_blockTorusOperator p hp] using h

/-- The logarithm of the finite torus determinant norm is the sum over its Bloch cells. -/
theorem log_norm_det_blockTorusOperator_eq_sum
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (θ : Fin (n + 1) → ℝ) (hu : IsUnit (blockTorusOperator p γ w ρ μ b θ)) :
    let q := AddMonoidHom.piMap fun _ : Fin (n + 1) ↦
      (ZMod.castHom (dvd_mul_right ℓ J) (ZMod ℓ)).toAddMonoidHom
    Real.log ‖(blockTorusOperator p γ w ρ μ b θ).det‖ =
      ∑ k : Fin (n + 1) → ZMod J, Real.log ‖(cellOperator (q.comp p) γ w ρ μ b
        (fun ν ↦ ((θ ν + 2 * π * (k ν).val / J : ℝ) : ℂ))).det‖ := by
  rw [det_blockTorusOperator_eq_prod p hp, norm_prod, Real.log_prod]
  intro k _
  exact norm_ne_zero_iff.mpr ((isUnit_iff_isUnit_det _).mp
    ((isUnit_blockTorusOperator_iff p hp γ w ρ μ b θ).mp hu k)).ne_zero

end AffineSignedPerm
