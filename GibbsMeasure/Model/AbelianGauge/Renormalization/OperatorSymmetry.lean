/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionTranspose
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityGauge
public import GibbsMeasure.Model.ChamberDirac.ConnectionMap

/-!
# Charge conjugation, reality and gauge covariance of the exact block operators

NLM1 Proposition 7.1 (`prop:rgnl-symmetries`) passes the symmetries of the local logarithm
through the primitive operators. At the exact operators (parameters `s'' = 1`) of C9's step, the
fine block operator `F_∞ = blockedOperatorC`, the field map `H_k = meanFieldC` and the coarse
operator `D_k = coarseOperatorC` of a complex link field `z = e^{i q B}` and complex averaging
phases `ψ = e^{i q τ_k B}`, the three actions are:

* **charge conjugation** `B ↦ -B`, i.e. `z ↦ z⁻¹`, `ψ ↦ ψ⁻¹` (`expLinkC_neg`, `expPhaseC_neg`):
  for a charge conjugation matrix `V` (`V V' = 1`, `V (-γ_νᵀ) V' = γ_ν`; NLM1's `𝖢`),
  `F_∞(-B) = (1 ⊗ V) F_∞(B)ᵀ (1 ⊗ V')` (`blockedOperatorC_inv_eq`) and, on blocks of a common
  size, `D_k(-B) = (1 ⊗ V) D_k(B)ᵀ (1 ⊗ V')` (`coarseOperatorC_inv_eq`): NLM1's
  `M_k(-B)ᵀ = 𝖢⁻¹ M_k(B) 𝖢` for `M_k = b - D_k`. The spin conjugation alone is
  `kronecker_one_mul_blockedOperatorC_mul`.
* **reality** `B ↦ -B̄`, i.e. `z ↦ conj z`, `ψ ↦ conj ψ`: the entrywise conjugate of `F_∞` is
  `F_∞` with conjugated spin matrices, link field and phases (`map_conj_blockedOperatorC`), and
  likewise for `D_k` (`map_conj_coarseOperatorC`); with `ϰ` (`W conj(γ_ν) W' = γ_ν`) this is
  NLM1's `conj H_k(-B̄) = ϰ⁻¹ H_k(B) ϰ` after the spin conjugation.
* **real gauge** `B ↦ B - dΛ`, i.e. bond phases conjugated by a site function `c` and phases
  `ψ c κ⁻¹` (`κ` on the blocks): `F_∞ ↦ c⁻¹ F_∞ c` (`blockedOperatorC_gauge`),
  `H_k ↦ c⁻¹ H_k κ` (`meanFieldC_gauge`), `D_k ↦ κ⁻¹ D_k κ` (`coarseOperatorC_gauge`): NLM1's
  `H_k(B¹)(x, ·) = e^{i e Λ(c)} H_k(B)(x, ·) e^{-i e Λ^u}`.

These hold at every complex connection, invertible or not: the inverses are Mathlib's matrix
inverses.

## References

* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*,
  Proposition 7.1 and its proof (the primitive identities).
* FBM1: *Chamber fermion locality and local integration*, §4.3 (the barred field map
  `H̄_k = 𝖢⁻¹ H_k(-A) 𝖢`).
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) (η b μ : ℝ)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

/-! ### Charge conjugation -/

section Charge

omit [AddCommGroup X] in
/-- The fine block mean commutes with the spin conjugation. -/
theorem kronecker_one_mul_blockLiftUnits_mul_blockAverageUnits_mul (ψ : X → ℂˣ)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1) * blockAverageUnits (s := s)
            (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1)) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
        blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1) := by
  rw [← Matrix.mul_assoc, kronecker_one_mul_blockLiftUnits, Matrix.mul_assoc, Matrix.mul_assoc,
    blockAverageUnits_mul_kronecker_one, ← Matrix.mul_assoc ((1 : Matrix B B ℂ) ⊗ₖ V),
    ← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one, Matrix.one_mul]

variable (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)

include hw in
/-- **Spin conjugation of the fine block operator**: for `V V' = 1`,
`(1 ⊗ V) F_∞(γ) (1 ⊗ V') = F_∞(V γ V')`. -/
theorem kronecker_one_mul_blockedOperatorC_mul (hη : η ≠ 0) {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        blockedOperatorC p γ w ρ β η b μ z ψ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') =
      blockedOperatorC p (fun ν ↦ V * γ ν * V') w ρ β η b μ z ψ := by
  rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ z ψ hw hη,
    blockedOperatorC_eq_smul_terminalFineMaps p _ w ρ β η b μ z ψ hw hη]
  simp only [terminalFineMaps, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul]
  rw [← hoppingMatrix_id_const_eq_kronecker, ← hoppingMatrix_id_const_eq_kronecker,
    hoppingMatrix_id_mul_chamberDiracC_mul w ρ p _ γ z hV, hoppingMatrix_id_const_eq_kronecker,
    hoppingMatrix_id_const_eq_kronecker]
  congr 3
  exact kronecker_one_mul_blockLiftUnits_mul_blockAverageUnits_mul β ψ hV

include hw in
/-- **Charge conjugation of the fine block operator** (`B ↦ -B`): for a charge conjugation
matrix `V` (`V V' = 1`, `V (-γ_νᵀ) V' = γ_ν`), `F_∞(z⁻¹, ψ⁻¹) = (1 ⊗ V) F_∞(z, ψ)ᵀ (1 ⊗ V')`. -/
theorem blockedOperatorC_inv_eq (hη : η ≠ 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) :
    blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹ =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) *
        (blockedOperatorC p γ w ρ β η b μ z ψ)ᵀ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') := by
  rw [transpose_blockedOperatorC p γ w ρ β η b μ z ψ hw,
    kronecker_one_mul_blockedOperatorC_mul p _ w ρ β η b μ hw _ _ hη hV]
  congr 1
  exact (funext hγV).symm

include hw in
/-- **Charge conjugation of the coarse operator** (`B ↦ -B`, NLM1's `M_k(-B)ᵀ = 𝖢⁻¹ M_k(B) 𝖢`):
on blocks of `N` chamber sites, for a charge conjugation matrix `V`,
`D_k(z⁻¹, ψ⁻¹) = (1 ⊗ V) D_k(z, ψ)ᵀ (1 ⊗ V')`. -/
theorem coarseOperatorC_inv_eq (hη : η ≠ 0) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} = N) :
    coarseOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹ =
      ((1 : Matrix B B ℂ) ⊗ₖ V) * (coarseOperatorC p γ w ρ β η b μ z ψ)ᵀ *
        ((1 : Matrix B B ℂ) ⊗ₖ V') := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  -- the block maps at the inverse phases
  have hQm : blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ⁻¹) v.1) = (N : ℂ)⁻¹ • (blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))ᵀ := by
    have h := transpose_blockAverageUnits_inv (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) hN
    rw [← transpose_transpose (blockAverageUnits _ _), show (fun v : X × SignedPerm (Fin (n + 1))
      ↦ (ψ⁻¹) v.1) = fun v ↦ (ψ v.1)⁻¹ from rfl, h, transpose_smul]
  have hQm' : blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ (ψ⁻¹) v.1) = (N : ℂ) • (blockAverageUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))ᵀ := by
    have h := transpose_blockAverageUnits_inv (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ⁻¹) v.1) hN
    simp only [Pi.inv_apply, inv_inv] at h
    rw [h, smul_smul, mul_inv_cancel₀ hNc, one_smul]
    rfl
  -- the spin conjugation commutes with the transposed block maps
  have hQ'G : (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1))ᵀ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) =
      ((1 : Matrix B B ℂ) ⊗ₖ V) * (blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))ᵀ := by
    have h := kronecker_one_mul_blockLiftUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) Vᵀ
    have h' := congrArg transpose h
    simpa only [transpose_mul, ← kroneckerMap_transpose, transpose_one, transpose_transpose]
      using h'
  have hG'Q : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V') * (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1))ᵀ =
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1))ᵀ * ((1 : Matrix B B ℂ) ⊗ₖ V') := by
    have h := blockAverageUnits_mul_kronecker_one (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) V'ᵀ
    have h' := congrArg transpose h
    simpa only [transpose_mul, ← kroneckerMap_transpose, transpose_one, transpose_transpose]
      using h'
  set Q := blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1)
  set Q' := blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1)
  set G := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V
  set G' := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hGG' : G * G' = 1 := by rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hG'G : G' * G = 1 := by rw [← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one]
  have hBB : ((1 : Matrix B B ℂ) ⊗ₖ V) * ((1 : Matrix B B ℂ) ⊗ₖ V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  -- the fine operator at the inverse data and its inverse
  have hF := blockedOperatorC_inv_eq p γ w ρ β η b μ hw z ψ hη hV hγV
  have hFi : (blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ =
      G * ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹)ᵀ * G' := by
    rw [hF, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hG'G,
      inv_eq_left_inv hGG', transpose_nonsing_inv, Matrix.mul_assoc]
  -- assemble
  simp only [coarseOperatorC, terminalCoarseMaps_eq]
  change (b : ℂ) • 1 - ((b : ℂ) ^ 2) • (blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ⁻¹) v.1) *
      (blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ * blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ⁻¹) v.1)) =
    ((1 : Matrix B B ℂ) ⊗ₖ V) * ((b : ℂ) • 1 - ((b : ℂ) ^ 2) •
      (Q * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ * Q'))ᵀ * ((1 : Matrix B B ℂ) ⊗ₖ V')
  rw [hQm, hQm', hFi]
  have hmid : (N : ℂ)⁻¹ • Q'ᵀ * (G * ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹)ᵀ * G') *
      ((N : ℂ) • Qᵀ) = ((1 : Matrix B B ℂ) ⊗ₖ V) *
        (Q * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ * Q')ᵀ * ((1 : Matrix B B ℂ) ⊗ₖ V') := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hNc, one_smul]
    rw [transpose_mul, transpose_mul]
    calc Q'ᵀ * (G * ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹)ᵀ * G') * Qᵀ
        = (Q'ᵀ * G) * ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹)ᵀ * (G' * Qᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ'G, hG'Q]; simp only [Matrix.mul_assoc]
  rw [hmid, transpose_sub, transpose_smul, transpose_one, transpose_smul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB, Matrix.mul_smul,
    Matrix.smul_mul]

end Charge

/-! ### Reality -/

section Reality

/-- The entrywise conjugate of an inverse is the inverse of the entrywise conjugate. -/
theorem _root_.Matrix.map_starRingEnd_nonsing_inv {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : (A⁻¹).map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))⁻¹ := by
  have h : ∀ M : Matrix m m ℂ, M.map (starRingEnd ℂ) = Mᴴᵀ := fun M ↦ by
    ext i j
    simp [conjTranspose_apply]
  rw [h, h, conjTranspose_nonsing_inv, transpose_nonsing_inv]

omit [Fintype X] [DecidableEq X] [Fintype s] [Fintype B] in
theorem map_starRingEnd_ofReal_smul {m m' : Type*} (r : ℝ) (A : Matrix m m' ℂ) :
    ((r : ℂ) • A).map (starRingEnd ℂ) = (r : ℂ) • A.map (starRingEnd ℂ) := by
  ext i j
  simp

variable (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)

include hw in
/-- **Complex conjugation of the fine block operator** (reality, `B ↦ -B̄`): the entrywise
conjugate is the block operator of the conjugate spin matrices, link field and phases. -/
theorem map_conj_blockedOperatorC (hη : η ≠ 0) {ψ₂ : X → ℂˣ}
    (hψ₂ : ∀ x, (ψ₂ x : ℂ) = starRingEnd ℂ (ψ x)) :
    (blockedOperatorC p γ w ρ β η b μ z ψ).map (starRingEnd ℂ) =
      blockedOperatorC p (fun ν ↦ (γ ν).map (starRingEnd ℂ)) w ρ β η b μ
        (fun l ↦ starRingEnd ℂ (z l)) ψ₂ := by
  rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ z ψ hw hη,
    blockedOperatorC_eq_smul_terminalFineMaps p _ w ρ β η b μ _ ψ₂ hw hη]
  rw [terminalFineMaps, terminalFineMaps, ← Complex.ofReal_inv, map_starRingEnd_ofReal_smul,
    Matrix.map_add _ (map_add _), map_starRingEnd_ofReal_smul, Matrix.map_mul,
    map_conj_chamberDiracC,
    map_conj_blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (ψ := fun v ↦ ψ v.1) (ψ₂ := fun v ↦ ψ₂ v.1) (fun v ↦ hψ₂ v.1),
    map_conj_blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (ψ := fun v ↦ ψ v.1) (ψ₂ := fun v ↦ ψ₂ v.1) (fun v ↦ hψ₂ v.1)]

include hw in
/-- **Complex conjugation of the coarse operator** (reality): the entrywise conjugate of `D_k` is
the coarse operator of the conjugate spin matrices, link field and phases. -/
theorem map_conj_coarseOperatorC (hη : η ≠ 0) {ψ₂ : X → ℂˣ}
    (hψ₂ : ∀ x, (ψ₂ x : ℂ) = starRingEnd ℂ (ψ x)) :
    (coarseOperatorC p γ w ρ β η b μ z ψ).map (starRingEnd ℂ) =
      coarseOperatorC p (fun ν ↦ (γ ν).map (starRingEnd ℂ)) w ρ β η b μ
        (fun l ↦ starRingEnd ℂ (z l)) ψ₂ := by
  have hF := map_conj_blockedOperatorC p γ w ρ β η b μ hw z ψ hη hψ₂
  simp only [coarseOperatorC, terminalCoarseMaps_eq]
  change ((b : ℂ) • 1 - ((b : ℂ) ^ 2) • (blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
      (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ * blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))).map (starRingEnd ℂ) =
    (b : ℂ) • 1 - ((b : ℂ) ^ 2) • (blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ₂ v.1) *
      (blockedOperatorC p (fun ν ↦ (γ ν).map (starRingEnd ℂ)) w ρ β η b μ
        (fun l ↦ starRingEnd ℂ (z l)) ψ₂)⁻¹ * blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ₂ v.1))
  rw [← hF, ← Matrix.map_starRingEnd_nonsing_inv, show ((b : ℂ) ^ 2) = ((b ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Matrix.map_sub _ (map_sub _), map_starRingEnd_ofReal_smul,
    map_starRingEnd_ofReal_smul,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, Matrix.map_mul,
    map_conj_blockLiftUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (ψ := fun v ↦ ψ v.1) (ψ₂ := fun v ↦ ψ₂ v.1) (fun v ↦ hψ₂ v.1),
    map_conj_blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (ψ := fun v ↦ ψ v.1) (ψ₂ := fun v ↦ ψ₂ v.1) (fun v ↦ hψ₂ v.1)]

include hw in
/-- **Spin conjugation of the coarse operator**: for `V V' = 1`,
`(1 ⊗ V) D_k(γ) (1 ⊗ V') = D_k(V γ V')`. -/
theorem kronecker_one_mul_coarseOperatorC_mul (hη : η ≠ 0) {V V' : Matrix s s ℂ}
    (hV : V * V' = 1) :
    ((1 : Matrix B B ℂ) ⊗ₖ V) * coarseOperatorC p γ w ρ β η b μ z ψ *
        ((1 : Matrix B B ℂ) ⊗ₖ V') =
      coarseOperatorC p (fun ν ↦ V * γ ν * V') w ρ β η b μ z ψ := by
  set G := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V
  set G' := (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V'
  have hV' : V' * V = 1 := mul_eq_one_comm.1 hV
  have hGG' : G * G' = 1 := by rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hG'G : G' * G = 1 := by rw [← mul_kronecker_mul, Matrix.one_mul, hV', one_kronecker_one]
  have hBB : ((1 : Matrix B B ℂ) ⊗ₖ V) * ((1 : Matrix B B ℂ) ⊗ₖ V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV, one_kronecker_one]
  have hFi : G * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ * G' =
      (blockedOperatorC p (fun ν ↦ V * γ ν * V') w ρ β η b μ z ψ)⁻¹ := by
    rw [← kronecker_one_mul_blockedOperatorC_mul p γ w ρ β η b μ hw z ψ hη hV,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hGG', inv_eq_left_inv hG'G,
      Matrix.mul_assoc]
  have hQ := blockAverageUnits_mul_kronecker_one (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) V
  have hQ' := kronecker_one_mul_blockLiftUnits (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) V'
  simp only [coarseOperatorC, terminalCoarseMaps_eq]
  change ((1 : Matrix B B ℂ) ⊗ₖ V) * ((b : ℂ) • 1 - ((b : ℂ) ^ 2) • (blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
      (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ * blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))) *
      ((1 : Matrix B B ℂ) ⊗ₖ V') =
    (b : ℂ) • 1 - ((b : ℂ) ^ 2) • (blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
      (blockedOperatorC p (fun ν ↦ V * γ ν * V') w ρ β η b μ z ψ)⁻¹ * blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))
  rw [← hFi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hBB, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [← hQ', ← Matrix.mul_assoc ((1 : Matrix B B ℂ) ⊗ₖ V), ← hQ]
  simp only [Matrix.mul_assoc]
  rfl

include hw in
/-- **Reality of the fine block operator** (NLM1's `conj F(-B̄) = ϰ⁻¹ F(B) ϰ`): for `ϰ = W`
(`W W' = 1`, `W conj(γ_ν) W' = γ_ν`), `F_∞(conj z, conj ψ) = (1 ⊗ W) conj F_∞(z, ψ) (1 ⊗ W')`. -/
theorem blockedOperatorC_conj_eq (hη : η ≠ 0) {ψ₂ : X → ℂˣ}
    (hψ₂ : ∀ x, (ψ₂ x : ℂ) = starRingEnd ℂ (ψ x)) {W W' : Matrix s s ℂ} (hW : W * W' = 1)
    (hγW : ∀ ν, W * (γ ν).map (starRingEnd ℂ) * W' = γ ν) :
    blockedOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z l)) ψ₂ =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) *
        (blockedOperatorC p γ w ρ β η b μ z ψ).map (starRingEnd ℂ) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W') := by
  rw [map_conj_blockedOperatorC p γ w ρ β η b μ hw z ψ hη hψ₂,
    kronecker_one_mul_blockedOperatorC_mul p _ w ρ β η b μ hw _ _ hη hW]
  congr 1
  exact (funext hγW).symm

include hw in
/-- **Reality of the coarse operator**: `D_k(conj z, conj ψ) = (1 ⊗ W) conj D_k(z, ψ) (1 ⊗ W')`
for `ϰ = W` as in `blockedOperatorC_conj_eq`. -/
theorem coarseOperatorC_conj_eq (hη : η ≠ 0) {ψ₂ : X → ℂˣ}
    (hψ₂ : ∀ x, (ψ₂ x : ℂ) = starRingEnd ℂ (ψ x)) {W W' : Matrix s s ℂ} (hW : W * W' = 1)
    (hγW : ∀ ν, W * (γ ν).map (starRingEnd ℂ) * W' = γ ν) :
    coarseOperatorC p γ w ρ β η b μ (fun l ↦ starRingEnd ℂ (z l)) ψ₂ =
      ((1 : Matrix B B ℂ) ⊗ₖ W) * (coarseOperatorC p γ w ρ β η b μ z ψ).map (starRingEnd ℂ) *
        ((1 : Matrix B B ℂ) ⊗ₖ W') := by
  rw [map_conj_coarseOperatorC p γ w ρ β η b μ hw z ψ hη hψ₂,
    kronecker_one_mul_coarseOperatorC_mul p _ w ρ β η b μ hw _ _ hη hW]
  congr 1
  exact (funext hγW).symm

end Reality

/-! ### Real gauge covariance -/

section Gauge

omit [AddCommGroup X] in
/-- **Gauge covariance of the reverse average**: the phases `φ c / κ(block)` give
`Q♯' = diag(c)⁻¹ Q♯ diag(κ)`. -/
theorem blockLiftUnits_gauge (β : X × SignedPerm (Fin (n + 1)) → B)
    (φ : X × SignedPerm (Fin (n + 1)) → ℂˣ) (c : X → ℂˣ) (κ : B → ℂˣ) :
    blockLiftUnits (s := s) β (fun v ↦ φ v * c v.1 * (κ (β v))⁻¹) =
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
        blockLiftUnits (s := s) β φ * diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) := by
  ext a e
  rw [mul_diagonal, diagonal_mul, blockLiftUnits_apply, blockLiftUnits_apply]
  split_ifs with h
  · rw [← h.1]
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
    ring
  · ring

variable (z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (c : X → ℂˣ) (κ : B → ℂˣ)

include hw in
/-- **Real gauge covariance of the fine block operator**: if the bond phases of `z'` are those of
`z` conjugated by `c` and the phases are `ψ c κ⁻¹`, then `F_∞' = diag(c)⁻¹ F_∞ diag(c)`. -/
theorem blockedOperatorC_gauge (hη : η ≠ 0)
    (h : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1) :
    blockedOperatorC p γ w ρ β η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹) =
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
        blockedOperatorC p γ w ρ β η b μ z ψ *
        diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)) := by
  rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ z' _ hw hη,
    blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ z ψ hw hη]
  have hQ := blockAverageUnits_gauge (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) c κ
  have hQ' := blockLiftUnits_gauge (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) c κ
  have hκ : diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) *
      diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  simp only [terminalFineMaps, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  change (η : ℂ)⁻¹ • (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z' +
      ((η * b : ℝ) : ℂ) • (blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1 * c v.1 * (κ (β v.1))⁻¹) *
      blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1 * c v.1 * (κ (β v.1))⁻¹))) = _
  rw [hQ, hQ', chamberDiracC_eq_diagonal_mul_mul_diagonal p γ w ρ _ c h]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal fun a : B × s ↦ (κ a.1 : ℂ)), hκ, Matrix.one_mul]

include hw in
/-- **Real gauge covariance of the field map** (NLM1's
`H_k(B¹)(x, ·) = e^{i e Λ(c)} H_k(B)(x, ·) e^{-i e Λ^u}`): `H_k' = diag(c)⁻¹ H_k diag(κ)`. -/
theorem meanFieldC_gauge (hη : η ≠ 0)
    (h : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1) :
    meanFieldC p γ w ρ β η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹) =
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
        meanFieldC p γ w ρ β η b μ z ψ * diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) := by
  have hc : diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)) *
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  have hc' : diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  have hQ' := blockLiftUnits_gauge (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) c κ
  change (b : ℂ) • ((blockedOperatorC p γ w ρ β η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹))⁻¹ *
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1 * c v.1 * (κ (β v.1))⁻¹)) =
    diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
      ((b : ℂ) • ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ * blockLiftUnits (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))) *
      diagonal (fun a : B × s ↦ (κ a.1 : ℂ))
  rw [blockedOperatorC_gauge p γ w ρ β η b μ hw z z' ψ c κ hη h, hQ', Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, inv_eq_left_inv hc', inv_eq_left_inv hc]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)),
    hc, Matrix.one_mul]

include hw in
/-- **Real gauge covariance of the coarse operator**: `D_k' = diag(κ)⁻¹ D_k diag(κ)`. -/
theorem coarseOperatorC_gauge (hη : η ≠ 0)
    (h : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1) :
    coarseOperatorC p γ w ρ β η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹) =
      diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) * coarseOperatorC p γ w ρ β η b μ z ψ *
        diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) := by
  have hc : diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)) *
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  have hκ : diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
      diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  have hQ := blockAverageUnits_gauge (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) c κ
  rw [coarseOperatorC_eq, coarseOperatorC_eq, meanFieldC_gauge p γ w ρ β η b μ hw z z' ψ c κ hη h]
  rw [hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hκ,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)),
    hc, Matrix.one_mul]

end Gauge

end AffineSignedPerm
