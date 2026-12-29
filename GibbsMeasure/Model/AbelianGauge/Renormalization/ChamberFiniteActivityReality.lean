/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFirstActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberChargeConjugation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionSubstitutionLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationReality

/-!
# The reality of the chamber fermion kernels

NLM1, proof of `prop:rgnl-symmetries`, the reality part (QED3.tex 31a47c5 l.12358–12385):
"Transform `s ↦ s̄`, `t ↦ t̄`, `ζ ↦ -ζ` and `(A, 𝒞) ↦ (-Ā, -𝒞̄)`. The fermion identities are
`conj H_k(s̄'', -B̄) = ϰ⁻¹ H_k(s'', B) ϰ`, `conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`" and "the
kernel `M_k(X, B)` obeys the corresponding identity", with RN1's `ϰ = γ₅ 𝖢 = σ₂ ⊗ σ₂`
(QED3.tex l.8530–8537: real, `ϰᵀ = ϰ = ϰ⁻¹`).

* `AffineSignedPerm.coarseTransportMap_star`: the coarse transports `τ A(z', z)` are real.
* `chamberReality_spec` (**witness**): `ϰ = γ₅ (i γ₂)` is a real symmetric involution with
  `ϰ γ̄_μ ϰ = γ_μ` and `ϰ γ̄₅ ϰ = -γ₅` for the chamber matrices (`chamberChargeConj_spec`).
* `expLinkC_neg_star`, `coe_expPhaseC_neg_star`: the link field and the phases of `-B̄` are the
  conjugates of those of `B` (for a real linear phase map).
* `neg_star_data`, `map_conj_weakenedMeanField_neg_star`, `map_conj_weakenedCovariance_neg_star`,
  `map_conj_weakenedDiracCell_neg_star`: for any reality matrix `ϰ = W` (`W W' = 1`,
  `W γ̄_μ W' = γ_μ`, `W Γ̄ W' = -Γ`) and real linear phase maps `τ`, `τ_c`, the families at
  `(s̄'', -B̄)` are the conjugates of `(1 ⊗ W') (·)(s'', B) (1 ⊗ W)`
  (`ChamberDirac/WeakenedReality`).
* `map_conj_weakenedMeanField_chamber_neg_star`, `map_conj_weakenedCovariance_chamber_neg_star`,
  `map_conj_weakenedDiracCell_chamber_neg_star` (**[NL1, l.12366–12372, l.12378–12379]**): the
  printed identities `conj H_k(s̄'', -B̄) = ϰ⁻¹ H_k(s'', B) ϰ`,
  `conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ` and `conj M_k(X, -B̄) = ϰ⁻¹ M_k(X, B) ϰ` at the
  chamber spin matrices `γ_μ`, `Γ = γ₅` and RN1's `ϰ`, for the families that NLM1's sharp shifts,
  fluctuation fields and first families read (`weakenedSharpShift`, `weakenedFluctuationField`,
  `weakenedDiracCell`), at any real linear fine and coarse phase maps (NLM1's `τ_k`,
  `nestedPhaseMap_star`, and coarse transports, `coarseTransportMap_star`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* [RN1] *Renormalization step*, §2.1–2.2 (QED3.tex l.8526–8644).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ)

/-- **The coarse transports are real**: `τ Ā(z', z) = conj (τ A(z', z))` (home: `CoarseTransport`,
after `coarseTransportMap_apply`). -/
theorem coarseTransportMap_star (N₁ : ℕ) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    coarseTransportMap p L k N₁ (star A) = star (coarseTransportMap p L k N₁ A) := by
  funext z
  rw [coarseTransportMap_apply, Pi.star_apply, coarseTransportMap_apply]
  exact LinearMap.complexExtend_star _ (latticeLinkField A)

end AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **RN1's reality matrix of the chamber spinors** (**witness**, QED3.tex 31a47c5 l.8530–8537:
`ϰ = γ₅ 𝖢 = σ₂ ⊗ σ₂`, real, `ϰᵀ = ϰ = ϰ⁻¹`): `ϰ = γ₅ (i γ₂)` satisfies `ϰ ϰ = 1`,
`ϰ γ̄_μ ϰ = γ_μ`, `ϰ γ̄₅ ϰ = -γ₅`, `ϰ̄ = ϰ` and `ϰᵀ = ϰ` (`chamberChargeConj_spec`). -/
theorem chamberReality_spec :
    let ϰ := chamberGammaFive * (Complex.I • chamberGamma 1)
    ϰ * ϰ = 1 ∧ (∀ μ, ϰ * (chamberGamma μ).map (starRingEnd ℂ) * ϰ = chamberGamma μ) ∧
      ϰ * chamberGammaFive.map (starRingEnd ℂ) * ϰ = -chamberGammaFive ∧
      ϰ.map (starRingEnd ℂ) = ϰ ∧ ϰᵀ = ϰ := by
  intro ϰ
  obtain ⟨-, -, -, hC, -, -, -, -, -, -, hb, ht, h1, hμ, hΓ⟩ := chamberChargeConj_spec
  have hϰ : ϰ = fromBlocks 0 1 1 0 *
      fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) := by
    rw [hC]
    rfl
  rw [hϰ]
  exact ⟨h1, hμ, hΓ, hb, ht⟩

/-- **`ϰ𝖢 = -𝖢ϰ`** (QED3.tex 31a47c5 l.12374, "for the barred field use `ϰ𝖢 = -𝖢ϰ`") for RN1's
`𝖢 = i γ₂` and `ϰ = γ₅ 𝖢`, with `𝖢⁻¹ = -𝖢` and `𝖢` real (`chamberChargeConj_spec`): the
hypotheses `hWV`, `hV'W'`, `hVc`, `hV'c` of `map_conj_barWeakenedMeanField_neg_star` at
`W = W' = ϰ`, `V = 𝖢`, `V' = -𝖢`. -/
theorem chamberReality_chargeConj_spec :
    let C := Complex.I • chamberGamma 1
    let ϰ := chamberGammaFive * C
    ϰ * C = -(C * ϰ) ∧ -C * ϰ = -(ϰ * -C) ∧ C.map (starRingEnd ℂ) = C ∧
      (-C).map (starRingEnd ℂ) = -C := by
  intro C ϰ
  have hC : C.map (starRingEnd ℂ) = C := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [C, chamberGamma, pauli]
  have hκ : ϰ * C = -(C * ϰ) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [ϰ, C, chamberGamma, chamberGammaFive, pauli, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two]
  refine ⟨hκ, ?_, hC, ?_⟩
  · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hκ]
  · rw [Matrix.map_neg _ (map_neg _), hC]

section Data

variable {Lk V : Type*} (q : ℝ)

/-- **The link field of `-Ā` is the conjugate link field** (home: `ConnectionMap`, after
`expLinkC_star`): `z(-Ā) = conj z(A)`. -/
theorem expLinkC_neg_star (A : Lk → ℂ) :
    expLinkC q (-star A) = fun l ↦ starRingEnd ℂ (expLinkC q A l) := by
  rw [expLinkC_neg, expLinkC_star]
  funext l
  rw [Pi.inv_apply, inv_inv]

/-- **The phases of `-Ā` are the conjugate phases** for a real linear phase map (home:
`ConnectionMap`, after `coe_expPhaseC_star`). -/
theorem coe_expPhaseC_neg_star (τ : (Lk → ℂ) →ₗ[ℂ] (V → ℂ))
    (hτ : ∀ A, τ (star A) = star (τ A)) (A : Lk → ℂ) (v : V) :
    (expPhaseC q τ (-star A) v : ℂ) = starRingEnd ℂ (expPhaseC q τ A v) := by
  rw [expPhaseC_neg, Units.val_inv_eq_inv_val, coe_expPhaseC_star q τ hτ, inv_inv]

end Data

section Families

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
  (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] {W W' : Matrix s s ℂ}

omit [NeZero n] [NeZero Nc] [DecidableEq B₁] [Fintype B₁] in
/-- The data of `-B̄` are the conjugate data of `B`: the link field, the fine phases and the coarse
phases of the cell field of a link field, for real linear phase maps. -/
theorem neg_star_data (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) :
    (∀ l, expLinkC q (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) l =
        starRingEnd ℂ (expLinkC q (fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) l)) ∧
      (∀ v, (expPhaseC q τ (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) v : ℂ) =
        starRingEnd ℂ (expPhaseC q τ (fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
          v)) ∧
      ∀ v, (expPhaseC q τc (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) v : ℂ) =
        starRingEnd ℂ (expPhaseC q τc (fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
          v) := by
  have hB : (fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) =
      -star fun c ↦ B (LatticeLink.equivCubicalCell.symm c) := rfl
  refine ⟨fun l ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hB, expLinkC_neg_star, Complex.conj_conj]
  · rw [hB, coe_expPhaseC_neg_star q τ hτ, Complex.conj_conj]
  · rw [hB, coe_expPhaseC_neg_star q τc hτc, Complex.conj_conj]

/-- **The reality identity of `H_k` at the data of `-B̄`** (reduction of NLM1's
`conj H_k(s̄'', -B̄) = ϰ⁻¹ H_k(s'', B) ϰ`, QED3.tex 31a47c5 l.12366–12370, to the reality matrix
`ϰ = W`; the chamber instance is `map_conj_weakenedMeanField_chamber_neg_star`): for `W W' = 1`,
`W γ̄_μ W' = γ_μ`, `W Γ̄ W' = -Γ` and real linear phase maps `τ`, `τ_c`, the weakened mean field of
NLM1's sharp shifts at `(s̄'', -B̄)` is `conj ((1 ⊗ W') H_k(s'', B) (1 ⊗ W))`. -/
theorem map_conj_weakenedMeanField_neg_star (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (expPhaseC q τc fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3))
        ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) ℂ) ⊗ₖ W') *
        weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
          (expPhaseC q τc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) s'' *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) := by
  obtain ⟨hz, hψ, hψc⟩ := neg_star_data τ τc q hτ hτc B
  have key := spinConj_map_conj_weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
    cubeNeighbours π _ a b' _ _ hW hγ hΓ hz hψ hψc (fun c ↦ starRingEnd ℂ (s'' c))
    (t₂ := s'') fun c ↦ (Complex.conj_conj _).symm
  rw [← key]
  have hW' : W' * W = 1 := mul_eq_one_comm.1 hW
  have h1 : ((1 : Matrix ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3))
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) ℂ) ⊗ₖ W') *
      ((1 : Matrix ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3))
        ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) ℂ) ⊗ₖ W) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW', one_kronecker_one]
  have h2 : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW', one_kronecker_one]
  simp only [← Matrix.mul_assoc]
  rw [h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]

omit [NeZero n] [NeZero Nc] [NeZero K] [Fintype s] in
/-- Undoing a spin conjugation: `(1 ⊗ W) X (1 ⊗ W') = Y` with `W W' = 1` gives
`X = (1 ⊗ W') Y (1 ⊗ W)`. -/
theorem eq_one_kronecker_mul_mul_of_mul_eq [Fintype s] {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (hW : W * W' = 1) {X Y : Matrix (I × s) (J × s) ℂ}
    (h : ((1 : Matrix I I ℂ) ⊗ₖ W) * X * ((1 : Matrix J J ℂ) ⊗ₖ W') = Y) :
    X = ((1 : Matrix I I ℂ) ⊗ₖ W') * Y * ((1 : Matrix J J ℂ) ⊗ₖ W) := by
  have hW' : W' * W = 1 := mul_eq_one_comm.1 hW
  have h1 : ((1 : Matrix I I ℂ) ⊗ₖ W') * ((1 : Matrix I I ℂ) ⊗ₖ W) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW', one_kronecker_one]
  have h2 : ((1 : Matrix J J ℂ) ⊗ₖ W') * ((1 : Matrix J J ℂ) ⊗ₖ W) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW', one_kronecker_one]
  rw [← h]
  simp only [← Matrix.mul_assoc]
  rw [h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- **The reality identity of `Γ_k` at the data of `-B̄`** (reduction of NLM1's
`conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`, QED3.tex 31a47c5 l.12371–12372, to the reality matrix
`ϰ = W`; chamber instance `map_conj_weakenedCovariance_chamber_neg_star`): under the hypotheses of
`map_conj_weakenedMeanField_neg_star`, the weakened coarse covariance of NLM1's fluctuation field
at `(s̄'', -B̄)` is `conj ((1 ⊗ W') Γ_k(s'', B) (1 ⊗ W))`. -/
theorem map_conj_weakenedCovariance_neg_star (c' : ℝ) (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (expPhaseC q τc fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) a b' c'
        (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
          (expPhaseC q τc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b' c'
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) s'' *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) := by
  obtain ⟨hz, hψ, hψc⟩ := neg_star_data τ τc q hτ hτc B
  exact eq_one_kronecker_mul_mul_of_mul_eq hW (spinConj_map_conj_weakenedCovariance γ w ρ p L ℓ₁
    β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π _ a b' c' _ _ hW hγ hΓ hz hψ hψc
    (fun c ↦ starRingEnd ℂ (s'' c)) (t₂ := s'') fun c ↦ (Complex.conj_conj _).symm)

/-- **The reality identity of `M_k` at the data of `-B̄`** (reduction of NLM1's "the kernel
`M_k(X, B)` obeys the corresponding identity", QED3.tex 31a47c5 l.12378–12379, to the reality
matrix `ϰ = W`; chamber instance `map_conj_weakenedDiracCell_chamber_neg_star`): under the
hypotheses of `map_conj_weakenedMeanField_neg_star`,
`conj M_k(X, -B̄) = (1 ⊗ W') M_k(X, B) (1 ⊗ W)` for the local Dirac primitive of `G₁`. -/
theorem map_conj_weakenedDiracCell_neg_star (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K)) :
    (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' ℓ₁ (-star B)
        X).map (starRingEnd ℂ) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') *
        weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' ℓ₁ B X *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) := by
  obtain ⟨hz, hψ, hψc⟩ := neg_star_data τ τc q hτ hτc B
  exact eq_one_kronecker_mul_mul_of_mul_eq hW (spinConj_map_conj_weakenedDiracPrimitive γ w ρ p L
    ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π _ a b' _ _ hW hγ hΓ hz hψ hψc X)

/-! ### The Hölder rows and the sharp shifts -/

omit [NeZero n] [NeZero Nc] [NeZero K] [Fintype s] [DecidableEq s] [DecidableEq B₁] [Fintype B₁] in
/-- **The transport relation** `conj U_{-B̄}(x, x') = U_B(x, x')` (QED3.tex 31a47c5 l.12376): the
pair transports are exponentials of a real contour functional. -/
theorem conj_pairTransport_neg_star (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (x x' : Fin 3 → ZMod (n * Nc)) :
    starRingEnd ℂ (Extraction.pairTransport q (-star B) x x') =
      Extraction.pairTransport q B x x' := by
  simp only [Extraction.pairTransport, ← Complex.exp_conj, map_neg, LinearMap.complexExtend_star,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj, map_neg]
  ring_nf

omit [NeZero n] [NeZero Nc] [NeZero K] [Fintype s] [DecidableEq B₁] [Fintype B₁] in
/-- **The conjugate of a Hölder quotient with scalar phases** is the quotient of the conjugate
phases (the scales are real). -/
theorem map_conj_holderQuotient {Q V : Type*} [DecidableEq V] (fst snd : Q → V) (D : Q → ℝ)
    (U : Q → ℂ) :
    (holderQuotient (s := s) fst snd D U).map (starRingEnd ℂ) =
      holderQuotient (s := s) fst snd D fun x ↦ starRingEnd ℂ (U x) := by
  ext x y
  simp only [map_apply, holderQuotient_apply_of_scalar]
  split_ifs <;> simp [map_div₀]

omit [NeZero n] [NeZero Nc] [NeZero K] [Fintype s] [DecidableEq s] [DecidableEq B₁] [Fintype B₁] in
/-- **The conjugate of an evaluation matrix** is the evaluation matrix of the conjugates. -/
theorem map_conj_evalMatrix {C V' Q : Type*} [Fintype C] (H : Matrix C V' ℂ) (δ : Matrix Q C ℂ) :
    (evalMatrix H δ).map (starRingEnd ℂ) =
      evalMatrix (H.map (starRingEnd ℂ)) (δ.map (starRingEnd ℂ)) := by
  rw [evalMatrix, evalMatrix, fromCols_map, transpose_map, transpose_map, Matrix.map_mul]

/-- **The reality identity of the Hölder rows of `H_k^#`** (reduction of NLM1's "the transport
relation `conj U_{-B̄}(x, x') = U_B(x, x')` then gives the same identities for the Hölder rows",
QED3.tex 31a47c5 l.12375–12377, to the reality matrix `ϰ = W`): under the hypotheses of
`map_conj_weakenedMeanField_neg_star`, the sharp shift `J_k^#` of NLM1's first families at
`(-B̄', -B̄, s̄'')` is the conjugate of `(1 ⊗ W') J_k^#(B', B, s'') (1 ⊗ W)` on the
first-localization legs. -/
theorem map_conj_weakenedSharpShift_neg_star (α : ℝ) (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ (-star B')
        (-star B) fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ W').submatrix
          firstLegChart firstLegChart *
        weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ B' B s'' *
        ((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ W).submatrix
          firstLegChart firstLegChart := by
  have hδ : ∀ B₀ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ Extraction.pairTransport q (-star B₀) x.1.1.1 x.1.2.1)).map (starRingEnd ℂ) =
      holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ Extraction.pairTransport q B₀ x.1.1.1 x.1.2.1) := fun B₀ ↦ by
    rw [map_conj_holderQuotient]
    simp only [conj_pairTransport_neg_star]
  rw [submatrix_firstLegChart_one_kronecker, submatrix_firstLegChart_one_kronecker,
    weakenedSharpShift, weakenedSharpShift, fromBlocks_map, transpose_map,
    Matrix.map_sub _ (map_sub _), map_conj_evalMatrix, map_conj_evalMatrix, hδ, hδ,
    map_conj_weakenedMeanField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ hW hγ hΓ hτ hτc,
    map_conj_weakenedMeanField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ hW hγ hΓ hτ hτc,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W'),
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W'),
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.map_zero (starRingEnd ℂ) (map_zero _), Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  congr 1
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, transpose_mul, transpose_mul, transpose_transpose,
    fromBlocks_transpose, transpose_transpose, transpose_transpose, transpose_zero, transpose_zero,
    Matrix.mul_assoc]

/-- **The reality identity of the barred mean field** (reduction of NLM1's "for the barred field use
`ϰ𝖢 = -𝖢ϰ`", QED3.tex 31a47c5 l.12373–12374, to the reality matrix `ϰ = W`): for a real charge
conjugation matrix `𝖢 = V`, `𝖢⁻¹ = V'` anticommuting with `W`, `W'`, under the hypotheses of
`map_conj_weakenedMeanField_neg_star`, `H̄_k(s̄'', -B̄) = conj ((1 ⊗ W') H̄_k(s'', B) (1 ⊗ W))`
(`H̄_k = (1 ⊗ V') H_k(-B) (1 ⊗ V)`, `barWeakenedMeanField`). -/
theorem map_conj_barWeakenedMeanField_neg_star (V V' : Matrix s s ℂ) (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V')) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (expPhaseC q τc fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) V V'
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3))
        ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) ℂ) ⊗ₖ W') *
        barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
          (expPhaseC q τc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) V V' s'' *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) := by
  obtain ⟨hz, hψ, hψc⟩ := neg_star_data τ τc q hτ hτc B
  have key := spinConj_map_conj_weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
    cubeNeighbours π (expPhaseC q τc fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))⁻¹
    a b' (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))⁻¹
    (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))⁻¹
    (ψL₂ := (expPhaseC q τc fun c ↦ B (LatticeLink.equivCubicalCell.symm c))⁻¹)
    (z₂ := (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))⁻¹)
    (ψ₂ := (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c))⁻¹) hW hγ hΓ
    (fun l ↦ by rw [Pi.inv_apply, Pi.inv_apply, map_inv₀, hz l])
    (fun v ↦ by rw [Pi.inv_apply, Pi.inv_apply, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, map_inv₀, hψ v])
    (fun v ↦ by rw [Pi.inv_apply, Pi.inv_apply, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, map_inv₀, hψc v])
    (fun c ↦ starRingEnd ℂ (s'' c)) (t₂ := s'') fun c ↦ (Complex.conj_conj _).symm
  rw [barWeakenedMeanField, barWeakenedMeanField, Matrix.map_mul, Matrix.map_mul,
    map_conj_one_kronecker_of, map_conj_one_kronecker_of, hVc, hV'c,
    eq_one_kronecker_mul_mul_of_mul_eq hW key]
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hV'W']
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hWV]
  simp only [kronecker_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]

/-- **The reality identity of the barred sharp shift `J̄_k^#`** (reduction of NLM1's barred and
Hölder-row reality identities, QED3.tex 31a47c5 l.12373–12377, to the reality matrix `ϰ = W`):
under the hypotheses of `map_conj_barWeakenedMeanField_neg_star`, the barred sharp shift at
`(-B̄', -B̄, s̄'')` is the conjugate of `(1 ⊗ W') J̄_k^#(B', B, s'') (1 ⊗ W)` on the
first-localization legs. -/
theorem map_conj_barWeakenedSharpShift_neg_star (α : ℝ) (V V' : Matrix s s ℂ) (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V')) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V'
        (-star B') (-star B) fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ W').submatrix
          firstLegChart firstLegChart *
        barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V'
          B' B s'' *
        ((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ W).submatrix
          firstLegChart firstLegChart := by
  have hδ : ∀ B₀ : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ,
      (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ Extraction.pairTransport q (-(-star B₀)) x.1.1.1 x.1.2.1)).map
          (starRingEnd ℂ) =
      holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ Extraction.pairTransport q (-B₀) x.1.1.1 x.1.2.1) := fun B₀ ↦ by
    rw [map_conj_holderQuotient]
    have h : -(-star B₀) = -star (-B₀) := by rw [star_neg]
    simp only [h, conj_pairTransport_neg_star]
  rw [submatrix_firstLegChart_one_kronecker, submatrix_firstLegChart_one_kronecker,
    barWeakenedSharpShift, barWeakenedSharpShift, fromBlocks_map, transpose_map,
    Matrix.map_sub _ (map_sub _), map_conj_evalMatrix, map_conj_evalMatrix, hδ, hδ,
    map_conj_barWeakenedMeanField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ V V' hW hγ hΓ hVc
      hV'c hWV hV'W' hτ hτc,
    map_conj_barWeakenedMeanField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ V V' hW hγ hΓ hVc
      hV'c hWV hV'W' hτ hτc,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W'),
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W'),
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.map_zero (starRingEnd ℂ) (map_zero _), Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  congr 1
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, transpose_mul, transpose_mul, transpose_transpose,
    fromBlocks_transpose, transpose_transpose, transpose_transpose, transpose_zero, transpose_zero,
    Matrix.mul_assoc]

omit [NeZero n] [NeZero Nc] [NeZero K] [DecidableEq B₁] in
/-- Two spin conjugations by `W' ⊗ 1`, `W ⊗ 1` (`W W' = 1`) compose. -/
theorem one_kronecker_conj_mul_conj [DecidableEq B₁] {I : Type*} [Fintype I] [DecidableEq I]
    (hW : W * W' = 1) (X : Matrix (I × s) (B₁ × s) ℂ) (Y : Matrix (B₁ × s) (B₁ × s) ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ W') * X * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) *
        (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') * Y * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W)) =
      ((1 : Matrix I I ℂ) ⊗ₖ W') * (X * Y) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) := by
  have h2 : ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W) * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W), h2, Matrix.one_mul]

/-- **The reality identity of the fluctuation field `W_k^# = H_k^# Γ_k`** (reduction of NLM1's
identities for `H_k`, `Γ_k` and the Hölder rows, QED3.tex 31a47c5 l.12366–12377, to the reality
matrix `ϰ = W`): under the hypotheses of `map_conj_weakenedMeanField_neg_star`,
`conj W_k^#(-B̄, s̄'') = (1 ⊗ W)ᵀ W_k^#(B, s'') ((1 ⊗ W')ᵀ` on the first-localization legs`)`. -/
theorem map_conj_weakenedFluctuationField_neg_star (α c' : ℝ) (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ c'
        (-star B) fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W)ᵀ *
        weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ c'
          B s'' *
        (((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ W').submatrix
          firstLegChart firstLegChart)ᵀ := by
  have hδ : (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
      (fun x ↦ Extraction.pairTransport q (-star B) x.1.1.1 x.1.2.1)).map (starRingEnd ℂ) =
      holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ Extraction.pairTransport q B x.1.1.1 x.1.2.1) := by
    rw [map_conj_holderQuotient]
    simp only [conj_pairTransport_neg_star]
  rw [submatrix_firstLegChart_one_kronecker, weakenedFluctuationField, weakenedFluctuationField,
    fromCols_map, map_conj_evalMatrix, Matrix.map_mul, hδ,
    map_conj_weakenedMeanField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ hW hγ hΓ hτ hτc,
    map_conj_weakenedCovariance_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ c' hW hγ hΓ hτ hτc,
    one_kronecker_conj_mul_conj hW,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W')]
  simp only [Matrix.map_zero (starRingEnd ℂ) (map_zero _), fromBlocks_transpose, transpose_zero,
    mul_fromCols, Matrix.mul_zero, Matrix.mul_assoc, fromCols_mul_fromBlocks, Matrix.zero_mul,
    zero_add, add_zero]

/-- **The reality identity of the barred fluctuation field `W̄_k^# = H̄_k^#`** (reduction of
NLM1's barred and Hölder-row reality identities, QED3.tex 31a47c5 l.12373–12377, to the reality
matrix `ϰ = W`): under the hypotheses of `map_conj_barWeakenedMeanField_neg_star`,
`conj W̄_k^#(-B̄, s̄'') = (1 ⊗ W)ᵀ W̄_k^#(B, s'') ((1 ⊗ W')ᵀ` on the first-localization legs`)`. -/
theorem map_conj_barWeakenedFluctuationField_neg_star (α : ℝ) (V V' : Matrix s s ℂ)
    (hW : W * W' = 1) (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V')) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V'
        (-star B) fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W)ᵀ *
        barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁
          V V' B s'' *
        (((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ W').submatrix
          firstLegChart firstLegChart)ᵀ := by
  have hδ : (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
      (fun x ↦ Extraction.pairTransport q (-(-star B)) x.1.1.1 x.1.2.1)).map (starRingEnd ℂ) =
      holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
        (fun x ↦ Extraction.pairTransport q (-B) x.1.1.1 x.1.2.1) := by
    rw [map_conj_holderQuotient]
    have h : -(-star B) = -star (-B) := by rw [star_neg]
    simp only [h, conj_pairTransport_neg_star]
  rw [submatrix_firstLegChart_one_kronecker, barWeakenedFluctuationField,
    barWeakenedFluctuationField, fromCols_map, map_conj_evalMatrix, hδ,
    map_conj_barWeakenedMeanField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ V V' hW hγ hΓ hVc
      hV'c hWV hV'W' hτ hτc,
    evalMatrix_one_kronecker_mul_mul _ _ (holderQuotient_mul_one_kronecker _ _ _ _ W')]
  simp only [Matrix.map_zero (starRingEnd ℂ) (map_zero _), fromBlocks_transpose, transpose_zero,
    mul_fromCols, Matrix.mul_zero, Matrix.mul_assoc, fromCols_mul_fromBlocks, Matrix.zero_mul,
    zero_add, add_zero]

/-! ### The chamber instances: NLM1's printed identities -/

/-- **[NL1, proof of prop:rgnl-symmetries, `conj H_k(s̄'', -B̄) = ϰ⁻¹ H_k(s'', B) ϰ`]**
(QED3.tex 31a47c5 l.12366–12370) at the chamber spin matrices `γ_μ = σ₃ ⊗ σ_μ`, `Γ = γ₅` and RN1's
`ϰ = γ₅ (i γ₂)` (l.8530–8537), for the weakened mean field `H_k(s'', B)` that NLM1's sharp shifts
and fluctuation fields read, at real linear fine and coarse phase maps `τ`, `τ_c` (the source's
`τ_k`, `nestedPhaseMap_star`, and coarse transports, `coarseTransportMap_star`), every `s''`,
every complex connection `B`. -/
theorem map_conj_weakenedMeanField_chamber_neg_star
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁)
    (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hτ : ∀ A, τ (star A) = star (τ A)) (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (weakenedMeanField chamberGamma w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc chamberGammaFive
        cubeNeighbours π
        (expPhaseC q τc fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3))
        ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3)) ℂ) ⊗ₖ
          (chamberGammaFive * (Complex.I • chamberGamma 1))⁻¹) *
        weakenedMeanField chamberGamma w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc chamberGammaFive
          cubeNeighbours π (expPhaseC q τc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) s'' *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1))) := by
  obtain ⟨h1, hμ, hΓ, -, -⟩ := chamberReality_spec
  rw [Matrix.inv_eq_left_inv h1]
  exact map_conj_weakenedMeanField_neg_star chamberGamma w ρ p L β₁ m chamberGammaFive τ π τc q a
    b' ℓ₁ h1 hμ hΓ hτ hτc B s''

/-- **[NL1, proof of prop:rgnl-symmetries, `conj Γ_k(s̄'', -B̄) = ϰ⁻¹ Γ_k(s'', B) ϰ`]**
(QED3.tex 31a47c5 l.12371–12372) at the chamber spin matrices and RN1's `ϰ = γ₅ (i γ₂)`, for the
weakened coarse covariance `Γ_k(s'', B)` of NLM1's fluctuation field (`weakenedFluctuationField`),
at real linear fine and coarse phase maps, every `s''`, every `B`. -/
theorem map_conj_weakenedCovariance_chamber_neg_star (c' : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁)
    (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hτ : ∀ A, τ (star A) = star (τ A)) (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (weakenedCovariance chamberGamma w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc chamberGammaFive
        cubeNeighbours π
        (expPhaseC q τc fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c)) a b' c'
        (expLinkC q fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ (-star B) (LatticeLink.equivCubicalCell.symm c))
        fun c ↦ starRingEnd ℂ (s'' c)).map (starRingEnd ℂ) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1))⁻¹) *
        weakenedCovariance chamberGamma w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc chamberGammaFive
          cubeNeighbours π (expPhaseC q τc fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) a b'
          c' (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) s'' *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1))) := by
  obtain ⟨h1, hμ, hΓ, -, -⟩ := chamberReality_spec
  rw [Matrix.inv_eq_left_inv h1]
  exact map_conj_weakenedCovariance_neg_star chamberGamma w ρ p L β₁ m chamberGammaFive τ π τc q
    a b' ℓ₁ c' h1 hμ hΓ hτ hτc B s''

/-- **[NL1, proof of prop:rgnl-symmetries, "the kernel `M_k(X, B)` obeys the corresponding
identity"]** (QED3.tex 31a47c5 l.12378–12379), `conj M_k(X, -B̄) = ϰ⁻¹ M_k(X, B) ϰ`, at the chamber
spin matrices and RN1's `ϰ = γ₅ (i γ₂)`, for the local Dirac primitive of `G₁`
(`weakenedDiracCell`), at real linear fine and coarse phase maps, every polymer `X`, every `B`. -/
theorem map_conj_weakenedDiracCell_chamber_neg_star
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁)
    (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hτ : ∀ A, τ (star A) = star (τ A)) (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K)) :
    (weakenedDiracCell (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π (expPhaseC q τc)
        q a b' ℓ₁ (-star B) X).map (starRingEnd ℂ) =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1))⁻¹) *
        weakenedDiracCell (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
          (expPhaseC q τc) q a b' ℓ₁ B X *
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1))) := by
  obtain ⟨h1, hμ, hΓ, -, -⟩ := chamberReality_spec
  rw [Matrix.inv_eq_left_inv h1]
  exact map_conj_weakenedDiracCell_neg_star chamberGamma w ρ p L β₁ m chamberGammaFive τ π τc q a
    b' ℓ₁ h1 hμ hΓ hτ hτc B X

end Families

end AbelianGauge

/-! ### The reality map on the generators -/

namespace ExteriorAlgebra

section StarMap

variable {M₀ M N₀ N : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N₀] [Module ℂ N₀] [StarAddMonoid N₀] [StarModule ℂ N₀] [AddCommGroup N]
  [Module ℂ N] [StarAddMonoid N] [StarModule ℂ N]

/-- **The coefficient conjugation after two substitutions** (home: `Semilinear`, after
`mapSemilinear_comp`): if `star (F (G v)) = G' (star (F' v))` on the generators, then
`star_* (F_* (G_* x)) = G'_* (star_* (F'_* x))`. -/
theorem mapSemilinear_star_map_map {F : M →ₗ[ℂ] N} {G : M₀ →ₗ[ℂ] M} {F' : M₀ →ₗ[ℂ] N₀}
    {G' : N₀ →ₗ[ℂ] N} (h : ∀ v, star (F (G v)) = G' (star (F' v)))
    (x : ExteriorAlgebra ℂ M₀) :
    mapSemilinear (starLinearEquiv ℂ : N ≃ₗ⋆[ℂ] N).toLinearMap (map F (map G x)) =
      map G' (mapSemilinear (starLinearEquiv ℂ : N₀ ≃ₗ⋆[ℂ] N₀).toLinearMap (map F' x)) := by
  have key : (mapSemilinear (starLinearEquiv ℂ : N ≃ₗ⋆[ℂ] N).toLinearMap).comp
      ((map F).toRingHom.comp (map G).toRingHom) =
      (map G').toRingHom.comp
        ((mapSemilinear (starLinearEquiv ℂ : N₀ ≃ₗ⋆[ℂ] N₀).toLinearMap).comp
          (map F').toRingHom) := by
    apply ringHom_ext
    · intro r
      simp
    · intro m
      simp [h]
  exact DFunLike.congr_fun key x

end StarMap

section PairStar

variable {κ κ' : Type*}

/-- **The coefficient conjugation of a pair substitution** (home: `Substitution`, after
`pairMap_single_one`): `star (pairMap P Q v) = pairMap P̄ Q̄ (star v)`. -/
theorem star_pairMap [Fintype κ] (P Q : Matrix κ' κ ℂ) (v : κ ×ₗ Fin 2 → ℂ) :
    star (pairMap P Q v) =
      pairMap (P.map (starRingEnd ℂ)) (Q.map (starRingEnd ℂ)) (star v) := by
  have hM : (Matrix.reindex toLex toLex (Matrix.blockDiagonal ![P, Q])).map (starRingEnd ℂ) =
      Matrix.reindex toLex toLex
        (Matrix.blockDiagonal ![P.map (starRingEnd ℂ), Q.map (starRingEnd ℂ)]) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply]
    split_ifs with h
    · rw [h]
      generalize (toLex.symm j).2 = c
      fin_cases c <;> rfl
    · exact map_zero _
  funext q
  rw [Pi.star_apply, Complex.star_def]
  simp only [pairMap, Matrix.mulVecLin_apply]
  rw [RingHom.map_mulVec, hM]
  rfl

/-- **Two pair substitutions compose pointwise** (the form of `pairMap_comp_pairMap` without
orders on the labels; home: `Substitution`). -/
theorem pairMap_pairMap_apply {κ'' : Type*} [Fintype κ] [Fintype κ'] (P Q : Matrix κ'' κ' ℂ)
    (P' Q' : Matrix κ' κ ℂ) (v : κ ×ₗ Fin 2 → ℂ) :
    pairMap P Q (pairMap P' Q' v) = pairMap (P * P') (Q * Q') v := by
  have h : (fun k ↦ ![P, Q] k * ![P', Q'] k) = ![P * P', Q * Q'] := by
    funext c
    fin_cases c <;> rfl
  simp only [pairMap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]
  rw [← Matrix.blockDiagonal_mul, h]

/-- **The conjugate of a shift of rows** is the shift by the conjugate rows (home:
`RowSubstitution`). -/
theorem map_conj_shiftRows [DecidableEq κ] (U : Finset κ) (T : Matrix κ κ ℂ) :
    (shiftRows U T).map (starRingEnd ℂ) = shiftRows U (T.map (starRingEnd ℂ)) := by
  ext i j
  simp only [Matrix.map_apply, shiftRows, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The conjugate of a substitution of rows** is the substitution of the conjugate rows (home:
`RowSubstitution`). -/
theorem map_conj_substRows [DecidableEq κ] (U : Finset κ) (T : Matrix κ κ ℂ) :
    (substRows U T).map (starRingEnd ℂ) = substRows U (T.map (starRingEnd ℂ)) := by
  ext i j
  simp only [Matrix.map_apply, substRows, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

end PairStar

end ExteriorAlgebra

namespace AbelianGauge.Extraction

open Matrix ExteriorAlgebra
open scoped Kronecker

section SpinBarReality

variable {L Λ s : Type*} [Fintype s]

/-- **The coefficient conjugation of a spin–bar substitution** (home: `NormalizedCharge`, after
`legSpinSubst_apply`): `star (S_{τ, M} v) = S_{τ, M̄} (star v)`. -/
theorem star_legSpinSubst (e : L ≃ Λ × s) (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ)
    (v : L ×ₗ Fin 2 → ℂ) :
    star (legSpinSubst e τ M v) =
      legSpinSubst e τ (fun ω ↦ (M ω).map (starRingEnd ℂ)) (star v) := by
  funext g
  simp only [Pi.star_apply, legSpinSubst_apply, star_sum, star_mul', Matrix.map_apply,
    Complex.star_def]

/-- **A bar-preserving spin substitution intertwining two pair substitutions** (the analogue of
`legSpinSubst_swap_comp_pairMap` at `τ = 1`): for `S = legSpinSubst e 1 ![C, C]`
(`S = pairMap Kᵀ Kᵀ`, `K = 1 ⊗ C` read through the chart, `legSpinSubst_eq_pairMap`),
`S ∘ pairMap P Q = pairMap P' Q' ∘ S` as soon as `Kᵀ P = P' Kᵀ` and `Kᵀ Q = Q' Kᵀ`. -/
theorem legSpinSubst_one_comp_pairMap [Fintype L] [Finite Λ] [DecidableEq Λ] (e : L ≃ Λ × s)
    (C : Matrix s s ℂ) {P Q P' Q' : Matrix L L ℂ}
    (hP : (((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ * P =
      P' * (((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ)
    (hQ : (((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ * Q =
      Q' * (((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)ᵀ) :
    legSpinSubst e 1 ![C, C] ∘ₗ pairMap P Q = pairMap P' Q' ∘ₗ legSpinSubst e 1 ![C, C] := by
  rw [legSpinSubst_eq_pairMap]
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, ExteriorAlgebra.pairMap_pairMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hP, hQ]

/-- **A bar-preserving spin substitution intertwines two shifts conjugated on both bars** (the
analogue of `legSpinSubst_comp_pairMap_shiftRows_conj` at `τ = 1`): for `C C' = 1`,
`S = legSpinSubst e 1 ![C', C']`, `K = 1 ⊗ C`, `K' = 1 ⊗ C'` and a set `U` of legs closed under
the spin of the chart, `S ∘ pairMap (shiftRows U (K' T K)) (shiftRows U (K' T' K)) =
pairMap (shiftRows U T) (shiftRows U T') ∘ S`. -/
theorem legSpinSubst_one_comp_pairMap_shiftRows_conj [DecidableEq s] [Fintype L] [DecidableEq L]
    [Finite Λ] [DecidableEq Λ] (e : L ≃ Λ × s) {C C' : Matrix s s ℂ} (hCC : C * C' = 1)
    (U : Finset L) (hU : ∀ j l, (e j).1 = (e l).1 → (j ∈ U ↔ l ∈ U)) (T T' : Matrix L L ℂ) :
    legSpinSubst e 1 ![C', C'] ∘ₗ pairMap
        (shiftRows U (((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e * T *
          ((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e))
        (shiftRows U (((1 : Matrix Λ Λ ℂ) ⊗ₖ C').submatrix e e * T' *
          ((1 : Matrix Λ Λ ℂ) ⊗ₖ C).submatrix e e)) =
      pairMap (shiftRows U T) (shiftRows U T') ∘ₗ legSpinSubst e 1 ![C', C'] := by
  have := Fintype.ofFinite Λ
  have hK : ∀ D D' : Matrix s s ℂ, ((1 : Matrix Λ Λ ℂ) ⊗ₖ D).submatrix e e *
      ((1 : Matrix Λ Λ ℂ) ⊗ₖ D').submatrix e e =
      ((1 : Matrix Λ Λ ℂ) ⊗ₖ (D * D')).submatrix e e := fun D D' ↦ by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  have hK1r : ∀ X : Matrix L L ℂ, X * ((1 : Matrix Λ Λ ℂ) ⊗ₖ (1 : Matrix s s ℂ)).submatrix e e =
      X := fun X ↦ by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hUK : ∀ (D : Matrix s s ℂ) (j l : L), ((1 : Matrix Λ Λ ℂ) ⊗ₖ D).submatrix e e j l ≠ 0 →
      (j ∈ U ↔ l ∈ U) := fun D j l h ↦ hU j l (by
    by_contra hne
    simp [kroneckerMap_apply, Matrix.one_apply, hne] at h)
  refine legSpinSubst_one_comp_pairMap e C' ?_ ?_
  · refine ExteriorAlgebra.transpose_mul_shiftRows (hUK C') fun j _ k ↦ ?_
    rw [Matrix.mul_assoc (_ * _), hK, hCC, hK1r]
  · refine ExteriorAlgebra.transpose_mul_shiftRows (hUK C') fun j _ k ↦ ?_
    rw [Matrix.mul_assoc (_ * _), hK, hCC, hK1r]

end SpinBarReality

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction ExteriorAlgebra

section GeneratorReality

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
  (q a b' : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] {W W' : Matrix s s ℂ}

omit [NeZero n] [NeZero Nc] [NeZero K] [DecidableEq s] [DecidableEq B₁] [Fintype B₁] in
/-- Undoing a conjugation: `X̄ = A Y B` gives `X = Ā Ȳ B̄`. -/
theorem eq_map_conj_mul_mul_of_map_conj_eq {I J I' J' : Type*} [Fintype I'] [Fintype J']
    {X : Matrix I J ℂ} {A : Matrix I I' ℂ} {Y : Matrix I' J' ℂ} {Bm : Matrix J' J ℂ}
    (h : X.map (starRingEnd ℂ) = A * Y * Bm) :
    X = A.map (starRingEnd ℂ) * Y.map (starRingEnd ℂ) * Bm.map (starRingEnd ℂ) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← h]
  ext i j
  simp

omit [NeZero n] [NeZero Nc] [NeZero K] [DecidableEq s] [Fintype s] [DecidableEq B₁]
  [Fintype B₁] in
/-- The conjugate of `1 ⊗ C` on the first-localization legs is `1 ⊗ C̄`. -/
theorem map_conj_submatrix_firstLegChart_one_kronecker [DecidableEq B₁] (C : Matrix s s ℂ) :
    (((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
        (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ C).submatrix firstLegChart
        firstLegChart).map (starRingEnd ℂ) =
      ((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
        (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ
          C.map (starRingEnd ℂ)).submatrix firstLegChart firstLegChart := by
  rw [← Matrix.submatrix_map, map_conj_one_kronecker_of]

/-- **The reality map carries the sharp shifts at `(-B̄', -B̄, s̄'')` to the conjugate shifts**
(the generator form of NLM1's identities for `J_k^#`, `J̄_k^#`, QED3.tex 31a47c5 l.12366–12377;
reduction to the reality matrix `ϰ = W`): under the hypotheses of
`map_conj_barWeakenedSharpShift_neg_star`, `S = legSpinSubst firstLegChart 1 ![W̄', W̄']`
(`𝐊 = conj ∘ map S`) satisfies `S ∘ pairMap (shiftRows J^#(-B̄', -B̄, s̄''))
(shiftRows J̄^#(-B̄', -B̄, s̄'')) = pairMap (shiftRows conj J^#(B', B, s''))
(shiftRows conj J̄^#(B', B, s'')) ∘ S`. -/
theorem legSpinSubst_comp_pairMap_shiftRows_weakenedSharpShift_neg_star
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] (α : ℝ) (V V' : Matrix s s ℂ) (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V')) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    legSpinSubst firstLegChart 1 ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)] ∘ₗ
        pairMap (shiftRows activityLegSet
          (weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁
            (-star B') (-star B) fun c ↦ starRingEnd ℂ (s'' c)))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π
            (expPhaseC q τc) q a b' α ℓ₁ V V' (-star B') (-star B)
            fun c ↦ starRingEnd ℂ (s'' c))) =
      pairMap (shiftRows activityLegSet
          ((weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ B' B
            s'').map (starRingEnd ℂ)))
          (shiftRows activityLegSet ((barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π
            (expPhaseC q τc) q a b' α ℓ₁ V V' B' B s'').map (starRingEnd ℂ))) ∘ₗ
        legSpinSubst firstLegChart 1 ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)] := by
  have hCC : W.map (starRingEnd ℂ) * W'.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hW, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [eq_map_conj_mul_mul_of_map_conj_eq (map_conj_weakenedSharpShift_neg_star γ w ρ p L β₁ m Γ τ
      π τc q a b' ℓ₁ α hW hγ hΓ hτ hτc B' B s''),
    eq_map_conj_mul_mul_of_map_conj_eq (map_conj_barWeakenedSharpShift_neg_star γ w ρ p L β₁ m Γ
      τ π τc q a b' ℓ₁ α V V' hW hγ hΓ hVc hV'c hWV hV'W' hτ hτc B' B s''),
    map_conj_submatrix_firstLegChart_one_kronecker, map_conj_submatrix_firstLegChart_one_kronecker]
  refine legSpinSubst_one_comp_pairMap_shiftRows_conj firstLegChart hCC activityLegSet
    (fun j l h ↦ ?_) _ _
  rcases j with a | ⟨c, σ⟩ | ⟨r, σ⟩ <;> rcases l with a' | ⟨c', σ'⟩ | ⟨r', σ'⟩ <;>
    simp_all [activityLegSet, firstLegChart_inl, firstLegChart_inr_inl, firstLegChart_inr_inr]

/-- **`𝐊` on the shifted activity legs** (NLM1 eq:rgnl-G2, eq:rgnl-G3 under the reality map,
QED3.tex 31a47c5 l.12366–12377; reduction to the reality matrix `ϰ = W`): under the hypotheses of
`legSpinSubst_comp_pairMap_shiftRows_weakenedSharpShift_neg_star`,
`𝐊 (sh_{-B̄', -B̄, s̄''} x) = sh_{B', B, s''} (𝐊 x)` for the shift
`sh = map (pairMap (shiftRows J^#) (shiftRows J̄^#))` and `𝐊 = conj ∘ map S`. -/
theorem mapRingHom_map_legSpinSubst_map_pairMap_shiftRows_weakenedSharpShift_neg_star
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] (α : ℝ) (V V' : Matrix s s ℂ) (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V')) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B' B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (x : ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)) :
    mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
        ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)])
      (map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁
            (-star B') (-star B) fun c ↦ starRingEnd ℂ (s'' c)))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π
            (expPhaseC q τc) q a b' α ℓ₁ V V' (-star B') (-star B)
            fun c ↦ starRingEnd ℂ (s'' c)))) x)) =
      map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ B' B
            s''))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p L β₁ m Γ τ π
            (expPhaseC q τc) q a b' α ℓ₁ V V' B' B s'')))
        (mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
          ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)]) x)) := by
  rw [mapRingHom_starRingEnd_eq]
  refine mapSemilinear_star_map_map (fun v ↦ ?_) x
  have h := LinearMap.congr_fun (legSpinSubst_comp_pairMap_shiftRows_weakenedSharpShift_neg_star
    γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ α V V' hW hγ hΓ hVc hV'c hWV hV'W' hτ hτc B' B s'') v
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h, star_pairMap, map_conj_shiftRows, map_conj_shiftRows]
  congr 3 <;> ext i j <;> simp

/-- **`𝐊` on the fluctuation shift** (NLM1 eq:rgnl-GW under the reality map, the identities for
`W_k^#`, `W̄_k^#`, QED3.tex 31a47c5 l.12366–12377 with "Wick pairings are … invariant under
`W ↦ UW`, `W̄ ↦ (U⁻¹)ᵀ W̄`", l.12293–12299; reduction to the reality matrix `ϰ = W`): under the
hypotheses of `map_conj_barWeakenedFluctuationField_neg_star`, with `U = 1 ⊗ W̄'` on the
fluctuation generators (`P = Uᵀ` on both bars) and `S = legSpinSubst firstLegChart 1 ![W̄', W̄']`
on the old ones, `star (P (W^#(-B̄, s̄'') ψ)) = W^#(B, s'') (star (S ψ))` on both bars. -/
theorem star_pairMap_pairMap_weakenedFluctuationField_neg_star (α c' : ℝ) (V V' : Matrix s s ℂ)
    (hW : W * W' = 1) (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V')) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (ψ : FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ) :
    star (pairMap ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ
        (pairMap (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b'
            α ℓ₁ c' (-star B) fun c ↦ starRingEnd ℂ (s'' c))
          (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α
            ℓ₁ V V' (-star B) fun c ↦ starRingEnd ℂ (s'' c)) ψ)) =
      pairMap (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α
          ℓ₁ c' B s'')
        (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁
          V V' B s'')
        (star (legSpinSubst firstLegChart 1 ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)]
          ψ)) := by
  have hU : (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ).map (starRingEnd ℂ) *
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W)ᵀ = 1 := by
    rw [transpose_map, map_conj_one_kronecker_of, ← transpose_mul, ← mul_kronecker_mul,
      Matrix.one_mul]
    have h2 : (W'.map (starRingEnd ℂ)).map (starRingEnd ℂ) = W' := by
      ext i j
      simp
    rw [h2, hW, one_kronecker_one, transpose_one]
  have key : ∀ X Y : Matrix (B₁ × s) (FirstLeg (n * Nc) sc s B₁) ℂ,
      X.map (starRingEnd ℂ) = ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W)ᵀ * Y *
        (((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ W').submatrix
          firstLegChart firstLegChart)ᵀ →
      (((1 : Matrix B₁ B₁ ℂ) ⊗ₖ W'.map (starRingEnd ℂ))ᵀ * X).map (starRingEnd ℂ) =
        Y * ((((1 : Matrix (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc))
          (B₁ ⊕ (ChamberSite (n * Nc) ⊕ HolderPair (n * Nc) sc)) ℂ) ⊗ₖ
            ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)] 0).submatrix firstLegChart
            firstLegChart)ᵀ).map (starRingEnd ℂ) := fun X Y hXY ↦ by
    rw [Matrix.map_mul, hXY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.cons_val_zero, transpose_map, map_conj_submatrix_firstLegChart_one_kronecker]
    have h2 : (W'.map (starRingEnd ℂ)).map (starRingEnd ℂ) = W' := by
      ext i j
      simp
    rw [h2]
  rw [pairMap_pairMap_apply, star_pairMap, legSpinSubst_eq_pairMap, star_pairMap,
    pairMap_pairMap_apply,
    key _ _ (map_conj_weakenedFluctuationField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ α c' hW
      hγ hΓ hτ hτc B s''),
    key _ _ (map_conj_barWeakenedFluctuationField_neg_star γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ α V V'
      hW hγ hΓ hVc hV'c hWV hV'W' hτ hτc B s'')]
  rfl

/-- **`𝐊` on the quadratic forms of `G₁`** (NLM1, "the kernel `M_k(X, B)` obeys the corresponding
identity, and `ϰᵀ ϰ = 1` preserves the mass form", QED3.tex 31a47c5 l.12378–12379; reduction to the
reality matrix `ϰ = W`): under the hypotheses of `map_conj_weakenedDiracCell_neg_star` and
`W'ᵀ W' = 1`, `𝐊 ⟨Ψ̄, M(X, -B̄) Ψ⟩ = ⟨Ψ̄, M(X, B) Ψ⟩` on the unit generators, `𝐊 = conj ∘ map S`,
`S = legSpinSubst firstLegChart 1 ![W̄', W̄']`. -/
theorem mapRingHom_map_legSpinSubst_gaussianForm_weakenedDiracCell_neg_star
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] (hW : W * W' = 1) (hW'o : W'ᵀ * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (B : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K)) :
    mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
        ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)])
      (gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π
          (expPhaseC q τc) q a b' ℓ₁ (-star B) X) 0 0 0 :
            Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ))) =
      gaussianForm (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π
          (expPhaseC q τc) q a b' ℓ₁ B X) 0 0 0 :
            Matrix (FirstLeg (n * Nc) sc s B₁) (FirstLeg (n * Nc) sc s B₁) ℂ) := by
  have hM := map_conj_weakenedDiracCell_neg_star (sc := sc) γ w ρ p L β₁ m Γ τ π τc q a b' ℓ₁ hW
    hγ hΓ hτ hτc B X
  have h2 : (W'.map (starRingEnd ℂ)).map (starRingEnd ℂ) = W' := by
    ext i j
    simp
  rw [legSpinSubst_eq_pairMap, map_pairMap_gaussianForm, mapRingHom_gaussianForm]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    transpose_transpose, submatrix_firstLegChart_one_kronecker, fromBlocks_transpose,
    transpose_zero, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    fromBlocks_map, Matrix.map_zero (starRingEnd ℂ) (map_zero _), Matrix.map_mul, transpose_map,
    map_conj_one_kronecker_of, h2, hM]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kroneckerMap_transpose, transpose_one,
    ← mul_kronecker_mul, Matrix.one_mul, hW'o, one_kronecker_one, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one,
    Matrix.mul_one]

/-- **The first families are real** (reduction of the reality part of the first-localization
symmetry, QED3.tex 31a47c5 l.12358–12385, to the reality of the incoming activity `𝓔` and of the
mass term on ALL connection pairs and to the reality matrix `ϰ = W`): under the hypotheses of
`map_conj_barWeakenedSharpShift_neg_star` and `W'ᵀ W' = 1`, at a real vertex `σ` (`σ̄ = σ`) where
the photon field of the reflected box point is `Z'(σ) = -Z̄(σ)`,
`𝐊 G_i(σ, X; -Ā, -𝒞̄, Z'; 𝓔', y') = G_i(σ, X; A, 𝒞, Z; 𝓔, y)` for the three first families
(eq:rgnl-G1–eq:rgnl-G3), `𝐊 = conj ∘ map S`, `S = legSpinSubst firstLegChart 1 ![W̄', W̄']`, when
`𝐊 𝓔'(X; -ζ̄) = 𝓔(X; ζ)` for every `ζ` and `𝐊 y'(X) = y(X)` (`𝓔' = 𝓔`, `y' = y` is the reality
of the incoming data). `G₁` by
`mapRingHom_map_legSpinSubst_gaussianForm_weakenedDiracCell_neg_star`, the shifts of `G₂`, `G₃` by
`mapRingHom_map_legSpinSubst_map_pairMap_shiftRows_weakenedSharpShift_neg_star`. -/
theorem mapRingHom_map_legSpinSubst_weakenedFirstFamily_neg_star
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)] {K' : ℕ} (α : ℝ) (V V' : Matrix s s ℂ)
    (hW : W * W' = 1) (hW'o : W'ᵀ * W' = 1) (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hΓ : W * Γ.map (starRingEnd ℂ) * W' = -Γ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V')) (hτ : ∀ A, τ (star A) = star (τ A))
    (hτc : ∀ A, τc (star A) = star (τc A))
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (E' E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (y' y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (hE : ∀ X ζ, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)]) (E' X (-star ζ))) = E X ζ)
    (hy : ∀ X, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)]) (y' X)) = y X)
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hσ : ∀ c, starRingEnd ℂ (σ c) = σ c)
    (hZ : Zf' (fun i ↦ σ (.inl i)) = -star (Zf fun i ↦ σ (.inl i))) :
    mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
        ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)])
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf' (-star A)
        (-star Cc) E' y' i X σ)) =
      weakenedFirstFamily γ w ρ p L β₁ m Γ τ π (expPhaseC q τc) q a b' α ℓ₁ V V' Zf A Cc E y i X
        σ := by
  have hB : -star A + -star Cc = -star (A + Cc) := by rw [star_add, neg_add]
  have hBZ : -star A + -star Cc + Zf' (fun i ↦ σ (.inl i)) =
      -star (A + Cc + Zf (fun i ↦ σ (.inl i))) := by
    rw [hZ, star_add, star_add, neg_add, neg_add]
  have hAZ : ((-star A + Zf' (fun i ↦ σ (.inl i)), -star Cc) :
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)) =
      -star (A + Zf (fun i ↦ σ (.inl i)), Cc) := by
    simp only [hZ, Prod.star_def, Prod.neg_mk, star_add, neg_add]
  have hA0 : ((-star A, -star Cc) : (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)) = -star (A, Cc) := by
    rfl
  have hs : (fun c ↦ σ (.inr c)) = fun c ↦ starRingEnd ℂ (σ (.inr c)) :=
    funext fun c ↦ (hσ _).symm
  fin_cases i
  · simp only [weakenedFirstFamily, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [map_sub, map_sub, hBZ, hB,
      mapRingHom_map_legSpinSubst_gaussianForm_weakenedDiracCell_neg_star γ w ρ p L β₁ m Γ τ π τc
        q a b' ℓ₁ hW hW'o hγ hΓ hτ hτc,
      mapRingHom_map_legSpinSubst_gaussianForm_weakenedDiracCell_neg_star γ w ρ p L β₁ m Γ τ π τc
        q a b' ℓ₁ hW hW'o hγ hΓ hτ hτc]
  · simp only [weakenedFirstFamily, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [map_sub, map_sub, hBZ, hB, hAZ, hA0]
    conv_lhs => rw [hs]
    rw [mapRingHom_map_legSpinSubst_map_pairMap_shiftRows_weakenedSharpShift_neg_star γ w ρ p L β₁
      m Γ τ π τc q a b' ℓ₁ α V V' hW hγ hΓ hVc hV'c hWV hV'W' hτ hτc, hE, hE]
  · simp only [weakenedFirstFamily, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [map_sub, map_sub, hBZ, hB]
    conv_lhs => rw [hs]
    rw [mapRingHom_map_legSpinSubst_map_pairMap_shiftRows_weakenedSharpShift_neg_star γ w ρ p L β₁
      m Γ τ π τc q a b' ℓ₁ α V V' hW hγ hΓ hVc hV'c hWV hV'W' hτ hτc, hy]

end GeneratorReality

end AbelianGauge

/-! ### The reality of the reconstruction rows -/

namespace AffineSignedPerm

open Matrix
open scoped Kronecker

section RowReality

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (Y : Set X) [DecidablePred (· ∈ Y)] (η b μ h : ℝ)

omit [Fintype X] [Fintype s] in
/-- **The conjugate of a hopping block** is the block of the conjugate spin matrices (the weights
and `ρ` are real). -/
theorem map_conj_bondHopping (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (bondHopping γ w ρ r i).map (starRingEnd ℂ) =
      bondHopping (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ r i := by
  ext a c
  simp [bondHopping, Matrix.map_apply, Matrix.sum_apply, Matrix.one_apply,
    apply_ite (starRingEnd ℂ), map_ofNat]

omit [Fintype X] [Fintype s] in
/-- **The conjugate of a stencil difference** is the difference of the conjugate spin matrices
and link field (home: `Reconstruction`, after `bondDifferenceC`). -/
theorem map_conj_bondDifferenceC (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (i : Fin (n + 2)) :
    (bondDifferenceC p γ w ρ z i).map (starRingEnd ℂ) =
      bondDifferenceC p (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ
        (fun l ↦ starRingEnd ℂ (z l)) i := by
  have hb : ∀ x i, starRingEnd ℂ (bondPhaseC p z x i) =
      bondPhaseC p (fun l ↦ starRingEnd ℂ (z l)) x i := fun x i ↦ by
    unfold bondPhaseC
    split_ifs <;> simp
  ext a c
  have e := fun r ↦ congrFun (congrFun (map_conj_bondHopping γ w ρ r i) a.2) c.2
  simp only [Matrix.map_apply] at e
  simp only [bondDifferenceC, Matrix.map_apply, Matrix.sub_apply, hoppingMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, apply_ite (starRingEnd ℂ), map_zero, map_mul, hb, e]

/-- **Spin conjugation of a stencil difference**: for `W' W = 1`,
`(1 ⊗ W') Δᵢ(γ; z) (1 ⊗ W) = Δᵢ(W' γ W; z)`. -/
theorem spinConj_bondDifferenceC {W W' : Matrix s s ℂ} (hW : W' * W = 1)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (i : Fin (n + 2)) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W') *
        bondDifferenceC p γ w ρ z i *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) =
      bondDifferenceC p (fun μ ↦ W' * γ μ * W) w ρ z i := by
  rw [← hoppingMatrix_id_const_eq_kronecker, ← hoppingMatrix_id_const_eq_kronecker,
    bondDifferenceC, bondDifferenceC, Matrix.mul_sub, Matrix.sub_mul,
    hoppingMatrix_mul_hoppingMatrix, hoppingMatrix_mul_hoppingMatrix,
    hoppingMatrix_mul_hoppingMatrix, hoppingMatrix_mul_hoppingMatrix]
  simp only [Function.comp_id, Function.id_comp, id_eq]
  congr 1 <;> congr 1 <;> funext x <;>
    simp only [bondHopping, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Finset.mul_sum, Finset.sum_mul, Matrix.mul_one, hW]

/-- The leaving sites commute with the spin matrices. -/
theorem one_kronecker_mul_outDiag (W : Matrix s s ℂ) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) *
        outDiag p Y = outDiag p Y *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) := by
  ext a c
  rw [outDiag, mul_diagonal, diagonal_mul, kroneckerMap_apply, Matrix.one_apply]
  by_cases hac : a.1 = c.1
  · rw [hac]
    ring
  · simp [hac]

/-- **Spin conjugation of the first reconstruction row**: for `W' W = 1`,
`(1 ⊗ W') T^{(1)}(γ) (1 ⊗ W) = T^{(1)}(W' γ W)`. -/
theorem spinConj_reconstructionInC {W W' : Matrix s s ℂ} (hW : W' * W = 1)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) :
    ((1 : Matrix B B ℂ) ⊗ₖ W') * reconstructionInC p γ w ρ β Y η b μ z ψ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) =
      reconstructionInC p (fun μ ↦ W' * γ μ * W) w ρ β Y η b μ z ψ := by
  have h1 : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W') *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one]
  have hO : ∀ D, ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      W') * (outDiag p Y * D) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) =
      outDiag p Y * (((1 : Matrix (X × SignedPerm (Fin (n + 1)))
        (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W') * D *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W)) :=
    fun D ↦ by rw [← Matrix.mul_assoc, one_kronecker_mul_outDiag, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [reconstructionInC, reconstructionInC, ← Matrix.mul_assoc,
    ← blockAverageUnits_mul_kronecker_one, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_one, h1, hO,
    spinConj_bondDifferenceC p γ w ρ hW]

/-- **Spin conjugation of the second reconstruction row**: for `W' W = 1`,
`(1 ⊗ W') T^{(2)}(γ) (1 ⊗ W) = T^{(2)}(W' γ W)`. -/
theorem spinConj_reconstructionOutC {W W' : Matrix s s ℂ} (hW : W' * W = 1) (ψ : X → ℂˣ) :
    ((1 : Matrix B B ℂ) ⊗ₖ W') * reconstructionOutC p γ w ρ β Y η b h ψ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) =
      reconstructionOutC p (fun μ ↦ W' * γ μ * W) w ρ β Y η b h ψ := by
  rw [reconstructionOutC, reconstructionOutC, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← blockAverageUnits_mul_kronecker_one,
    Matrix.mul_assoc _ _ (outDiag p Y), one_kronecker_mul_outDiag, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 2
  rw [← hoppingMatrix_id_const_eq_kronecker, ← hoppingMatrix_id_const_eq_kronecker,
    ← Matrix.mul_assoc, hoppingMatrix_mul_hoppingMatrix, hoppingMatrix_mul_hoppingMatrix]
  simp only [Function.comp_id, id_eq]
  congr 1
  funext x
  simp only [bondHopping, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Finset.mul_sum, Finset.sum_mul, Matrix.mul_one, hW]

omit [Fintype X] [Fintype s] [DecidableEq B] [Fintype B] in
/-- The conjugate of a scalar multiple. -/
theorem map_conj_smul_matrix {m m' : Type*} (c : ℂ) (M : Matrix m m' ℂ) :
    (c • M).map (starRingEnd ℂ) = starRingEnd ℂ c • M.map (starRingEnd ℂ) := by
  ext i j
  simp

omit [Fintype X] [Fintype s] [DecidableEq B] [Fintype B] in
/-- The conjugate of a finite sum. -/
theorem map_conj_sum_matrix {m m' ι : Type*} (t : Finset ι) (M : ι → Matrix m m' ℂ) :
    (∑ i ∈ t, M i).map (starRingEnd ℂ) = ∑ i ∈ t, (M i).map (starRingEnd ℂ) := by
  ext i j
  simp [Matrix.sum_apply]

omit [Fintype X] [Fintype s] [DecidableEq B] [Fintype B] in
/-- The leaving sites are real. -/
theorem map_conj_outDiag : (outDiag (s := s) p Y).map (starRingEnd ℂ) = outDiag p Y := by
  ext i j
  simp only [outDiag, Matrix.map_apply, diagonal_apply]
  split_ifs <;> simp

omit [Fintype B] in
/-- **The conjugate of the first reconstruction row** is the row of the conjugate spin matrices,
link field and phases (`b`, `μ`, `η` real). -/
theorem map_conj_reconstructionInC (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {ψ ψ₂ : X → ℂˣ}
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v)) :
    (reconstructionInC p γ w ρ β Y η b μ z ψ).map (starRingEnd ℂ) =
      reconstructionInC p (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ β Y η b μ
        (fun l ↦ starRingEnd ℂ (z l)) ψ₂ := by
  rw [reconstructionInC, reconstructionInC, Matrix.map_mul,
    map_conj_blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (ψ := fun v ↦ ψ v.1) (ψ₂ := fun v ↦ ψ₂ v.1) fun v ↦ hψ v.1]
  congr 1
  simp only [Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), map_conj_smul_matrix,
    Matrix.map_mul, map_conj_sum_matrix, map_conj_bondDifferenceC, map_conj_outDiag,
    Matrix.map_one _ (map_zero _) (map_one _), map_inv₀, Complex.conj_ofReal, map_add, map_one,
    map_div₀]

omit [Fintype B] in
/-- **The conjugate of the second reconstruction row** is the row of the conjugate spin matrices
and phases (`b`, `η`, `h` real). -/
theorem map_conj_reconstructionOutC {ψ ψ₂ : X → ℂˣ}
    (hψ : ∀ v, (ψ₂ v : ℂ) = starRingEnd ℂ (ψ v)) :
    (reconstructionOutC p γ w ρ β Y η b h ψ).map (starRingEnd ℂ) =
      reconstructionOutC p (fun μ ↦ (γ μ).map (starRingEnd ℂ)) w ρ β Y η b h ψ₂ := by
  rw [reconstructionOutC, reconstructionOutC, map_conj_smul_matrix, Matrix.map_mul,
    Matrix.map_mul, map_conj_blockAverageUnits (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (ψ := fun v ↦ ψ v.1) (ψ₂ := fun v ↦ ψ₂ v.1) fun v ↦ hψ v.1, map_conj_outDiag]
  congr 2
  · simp only [map_neg, map_mul, map_inv₀, Complex.conj_ofReal]
  · ext a c
    simp only [Matrix.map_apply, hoppingMatrix_apply, apply_ite (starRingEnd ℂ), map_zero]
    have e := congrFun (congrFun (map_conj_bondHopping γ w ρ a.1.2 (Fin.last (n + 1))) a.2) c.2
    simp only [Matrix.map_apply] at e
    simp only [id_eq, e]

end RowReality

end AffineSignedPerm

namespace AbelianGauge.Extraction

open Matrix ExteriorAlgebra AffineSignedPerm
open scoped Kronecker

section SubstitutionReality

variable {N sc : ℕ} {s B₁ : Type*}

/-- **The conjugate of the substitution rows** are the rows of the conjugates. -/
theorem map_conj_substitutionRows (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    (substitutionRows (sc := sc) p T₁ T₂).map (starRingEnd ℂ) =
      substitutionRows p (T₁.map (starRingEnd ℂ)) (T₂.map (starRingEnd ℂ)) := by
  ext j k
  rcases j with a | ξ <;> rcases k with b | c | πα
  · simp [substitutionRows]
  · simp [substitutionRows]
  · simp only [substitutionRows, Matrix.map_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> simp
  · simp [substitutionRows]
  · simp [substitutionRows]
  · simp [substitutionRows]

variable [NeZero N] [Fintype s] [Fintype B₁] [DecidableEq (FirstLeg N sc s B₁)]

/-- **The coefficient conjugation of a local substitution**: `star (sub v) = sub̄ (star v)`, the
substitution with the conjugate rows. -/
theorem star_localSubstitutionMap (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (U : Finset (B₁ × s))
    (T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ)
    (v : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) :
    star (localSubstitutionMap p U T₁ T₂ T₁b T₂b v) =
      localSubstitutionMap p U (T₁.map (starRingEnd ℂ)) (T₂.map (starRingEnd ℂ))
        (T₁b.map (starRingEnd ℂ)) (T₂b.map (starRingEnd ℂ)) (star v) := by
  rw [localSubstitutionMap, localSubstitutionMap, star_pairMap, map_conj_substRows,
    map_conj_substRows, map_conj_substitutionRows, map_conj_substitutionRows]

/-- **A bar-preserving spin substitution intertwines the local substitutions with spin-conjugated
rows** (the analogue of `legSpinSubst_comp_localSubstitutionMap_barRow` at `τ = 1`): for
`C C' = 1`, `S = legSpinSubst firstLegChart 1 ![C', C']` and a set `U` of unit labels closed under
the spin, the substitution with rows `C' Tᵢ C` (on both bars) is carried by `S` to the one with
rows `Tᵢ`. -/
theorem legSpinSubst_one_comp_localSubstitutionMap_barRow [DecidableEq s] [DecidableEq B₁]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {C C' : Matrix s s ℂ} (hCC : C * C' = 1)
    (U : Finset (B₁ × s)) (hU : ∀ a a' : B₁ × s, a.1 = a'.1 → (a ∈ U ↔ a' ∈ U))
    (T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    legSpinSubst firstLegChart 1 ![C', C'] ∘ₗ
        localSubstitutionMap (sc := sc) p U (barRow C C' T₁) (barRow C C' T₂) (barRow C C' T₁b)
          (barRow C C' T₂b) =
      localSubstitutionMap (sc := sc) p U T₁ T₂ T₁b T₂b ∘ₗ
        legSpinSubst firstLegChart 1 ![C', C'] := by
  have hK : ∀ D D' : Matrix s s ℂ, ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ D).submatrix firstLegChart firstLegChart *
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ D').submatrix firstLegChart firstLegChart =
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ (D * D')).submatrix firstLegChart
        firstLegChart := fun D D' ↦ by
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  have hK1r : ∀ X : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ,
      X * ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ (1 : Matrix s s ℂ)).submatrix
          firstLegChart firstLegChart = X := fun X ↦ by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hUK : ∀ (D : Matrix s s ℂ) (j l : FirstLeg N sc s B₁),
      ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
        (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ D).submatrix firstLegChart firstLegChart
          j l ≠ 0 →
        (j ∈ U.map Function.Embedding.inl ↔ l ∈ U.map Function.Embedding.inl) := by
    intro D j l h
    rw [submatrix_firstLegChart_one_kronecker] at h
    rcases j with a | ξ <;> rcases l with a' | ξ'
    · have ha : a.1 = a'.1 := by
        by_contra hne
        simp [kroneckerMap_apply, Matrix.one_apply, hne] at h
      simpa using hU a a' ha
    · simp at h
    · simp at h
    · simp
  unfold localSubstitutionMap
  refine legSpinSubst_one_comp_pairMap firstLegChart C' ?_ ?_ <;>
    refine ExteriorAlgebra.transpose_mul_substRows (hUK C') fun j _ k ↦ ?_ <;>
    rw [substitutionRows_barRow, Matrix.mul_assoc (_ * _), hK, hCC, hK1r]

end SubstitutionReality

section ReconstructionReality

open EuclideanSpace

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))) (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ) (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N')))
  [DecidablePred (· ∈ Y)] (b μ h q : ℝ) {W W' : Matrix s s ℂ}

omit [NeZero L] [NeZero N'] in
/-- **The nested phases of `-Ā` are the conjugate phases** (FBM1's `τ_k` is real,
`nestedPhaseMap_star`). -/
theorem coe_nestedPhase_neg_star
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ)
    (c : Fin (2 + 1) → ZMod (L ^ k * N')) :
    (nestedPhase p q (-star A) c : ℂ) = starRingEnd ℂ (nestedPhase p q A c) :=
  coe_expPhaseC_neg_star q _ (nestedPhaseMap_star p L k ZMod.torusLift) A (c, 1)

/-- **The reality of the first reconstruction row** (the rows of `sub_{Y,B}` obey the identities of
`H_k`, QED3.tex 31a47c5 l.12366–12377; reduction to the reality matrix `ϰ = W`): for `W W' = 1`
and `W γ̄_μ W' = γ_μ`, `conj T_Y^{(1)}(-Ā) = (1 ⊗ W') T_Y^{(1)}(A) (1 ⊗ W)` at the link field
`e^{iqA}` and FBM1's nested phases. -/
theorem map_conj_reconstructionInC_neg_star (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ) :
    (reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q (-star A)) (nestedPhase p q (-star A))).map (starRingEnd ℂ) =
      ((1 : Matrix (Fin (2 + 1) → ZMod N') (Fin (2 + 1) → ZMod N') ℂ) ⊗ₖ W') *
        reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ (expLinkC q A)
          (nestedPhase p q A) *
        ((1 : Matrix ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
          ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) ℂ) ⊗ₖ W) := by
  have hW' : W' * W = 1 := mul_eq_one_comm.1 hW
  have hγ' : (fun μ ↦ (γ μ).map (starRingEnd ℂ)) = fun μ ↦ W' * γ μ * W := by
    funext μ
    have e : W' * (W * (γ μ).map (starRingEnd ℂ) * W') * W = (γ μ).map (starRingEnd ℂ) := by
      simp only [← Matrix.mul_assoc, hW', Matrix.one_mul]
      rw [Matrix.mul_assoc, hW', Matrix.mul_one]
    rw [← e, hγ μ]
  have hz : (fun l ↦ starRingEnd ℂ (expLinkC q (-star A) l)) = expLinkC q A := by
    rw [expLinkC_neg_star]
    funext l
    exact Complex.conj_conj _
  rw [map_conj_reconstructionInC p γ w ρ _ Y _ b μ _ (ψ₂ := nestedPhase p q A) fun v ↦ by
      rw [coe_nestedPhase_neg_star, Complex.conj_conj], hγ', hz,
    spinConj_reconstructionInC p γ w ρ _ Y _ b μ hW']

/-- **The reality of the second reconstruction row** (as `map_conj_reconstructionInC_neg_star`):
`conj T_Y^{(2)}(-Ā) = (1 ⊗ W') T_Y^{(2)}(A) (1 ⊗ W)`. -/
theorem map_conj_reconstructionOutC_neg_star (hW : W * W' = 1)
    (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ) :
    (reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
        (nestedPhase p q (-star A))).map (starRingEnd ℂ) =
      ((1 : Matrix (Fin (2 + 1) → ZMod N') (Fin (2 + 1) → ZMod N') ℂ) ⊗ₖ W') *
        reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
          (nestedPhase p q A) *
        ((1 : Matrix ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
          ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) ℂ) ⊗ₖ W) := by
  have hW' : W' * W = 1 := mul_eq_one_comm.1 hW
  have hγ' : (fun μ ↦ (γ μ).map (starRingEnd ℂ)) = fun μ ↦ W' * γ μ * W := by
    funext μ
    have e : W' * (W * (γ μ).map (starRingEnd ℂ) * W') * W = (γ μ).map (starRingEnd ℂ) := by
      simp only [← Matrix.mul_assoc, hW', Matrix.one_mul]
      rw [Matrix.mul_assoc, hW', Matrix.mul_one]
    rw [← e, hγ μ]
  rw [map_conj_reconstructionOutC p γ w ρ _ Y _ b h (ψ₂ := nestedPhase p q A) fun v ↦ by
      rw [coe_nestedPhase_neg_star, Complex.conj_conj], hγ',
    spinConj_reconstructionOutC p γ w ρ _ Y _ b h hW']

omit [NeZero L] [NeZero N'] [DecidableEq s] [Fintype s] in
/-- The coefficient conjugation is an involution on matrices. -/
theorem map_conj_map_conj {I J : Type*} (T : Matrix I J ℂ) :
    (T.map (starRingEnd ℂ)).map (starRingEnd ℂ) = T := by
  ext i j
  simp

omit [DecidableEq s] in
/-- **A row with a reality identity is a barred row of its conjugate**: `M̄ = (1 ⊗ W') M' (1 ⊗ W)`
gives `M = (1 ⊗ W̄') M̄' (1 ⊗ W̄)`, the barred row of `M̄'` for `C = W̄`, `C' = W̄'`. -/
theorem eq_barRow_map_conj_of_map_conj_eq
    {M M' : Matrix ((Fin (2 + 1) → ZMod N') × s)
      (((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) × s) ℂ}
    (hM : M.map (starRingEnd ℂ) =
      ((1 : Matrix (Fin (2 + 1) → ZMod N') (Fin (2 + 1) → ZMod N') ℂ) ⊗ₖ W') * M' *
        ((1 : Matrix ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
          ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) ℂ) ⊗ₖ W)) :
    M = barRow (W.map (starRingEnd ℂ)) (W'.map (starRingEnd ℂ)) (M'.map (starRingEnd ℂ)) := by
  rw [eq_map_conj_mul_mul_of_map_conj_eq hM, map_conj_one_kronecker_of, map_conj_one_kronecker_of]
  rfl

omit [DecidableEq s] in
/-- **The reality identity passes to the barred rows** (NLM1's "for the barred field use
`ϰ𝖢 = -𝖢ϰ`", QED3.tex 31a47c5 l.12373–12374, at the rows): for a real `𝖢 = V`, `𝖢⁻¹ = V'`
anticommuting with `W`, `W'`, `M̄ = (1 ⊗ W') M' (1 ⊗ W)` gives
`conj (𝖢⁻¹ M 𝖢) = (1 ⊗ W') (𝖢⁻¹ M' 𝖢) (1 ⊗ W)`. -/
theorem map_conj_barRow_of_map_conj_eq (V V' : Matrix s s ℂ) (hVc : V.map (starRingEnd ℂ) = V)
    (hV'c : V'.map (starRingEnd ℂ) = V') (hWV : W * V = -(V * W))
    (hV'W' : V' * W' = -(W' * V'))
    {M M' : Matrix ((Fin (2 + 1) → ZMod N') × s)
      (((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) × s) ℂ}
    (hM : M.map (starRingEnd ℂ) =
      ((1 : Matrix (Fin (2 + 1) → ZMod N') (Fin (2 + 1) → ZMod N') ℂ) ⊗ₖ W') * M' *
        ((1 : Matrix ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
          ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) ℂ) ⊗ₖ W)) :
    (barRow V V' M).map (starRingEnd ℂ) =
      ((1 : Matrix (Fin (2 + 1) → ZMod N') (Fin (2 + 1) → ZMod N') ℂ) ⊗ₖ W') * barRow V V' M' *
        ((1 : Matrix ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1)))
          ((Fin (2 + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (2 + 1))) ℂ) ⊗ₖ W) := by
  rw [barRow, barRow, Matrix.map_mul, Matrix.map_mul, map_conj_one_kronecker_of,
    map_conj_one_kronecker_of, hVc, hV'c, hM]
  simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hV'W']
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hWV]
  simp only [kronecker_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]

/-- **[NL1, eq:rg-step-substitution-covariances] for the reality map: `𝐊 sub_{Y,-B̄} =
sub_{Y,B} 𝐊`** on the generators (the reality part of "equivariant substitutions commute with
them on generators", QED3.tex 31a47c5 l.12286–12288, at the reconstruction substitution of level
`k`; reduction to the reality matrix `ϰ = W`): for `W W' = 1`, `W γ̄_μ W' = γ_μ`, a real `𝖢 = V`,
`𝖢⁻¹ = V'` anticommuting with `W`, `W'`, the rows `T_Y(B)` at the link field `e^{iqB}` and FBM1's
nested phases, barred rows `𝖢⁻¹ T_Y(-B) 𝖢`, and `S = legSpinSubst firstLegChart 1 ![W̄', W̄']`:
`star (S (sub_{Y,-B̄} v)) = sub_{Y,B} (star (S v))` for every `Y`, `b`, `μ`, `h`, `q`, every complex
connection `B`. -/
theorem star_legSpinSubst_reconstructionSubstitutionMap_neg_star {sc : ℕ}
    [DecidableEq (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (V V' : Matrix s s ℂ)
    (hW : W * W' = 1) (hγ : ∀ μ, W * (γ μ).map (starRingEnd ℂ) * W' = γ μ)
    (hVc : V.map (starRingEnd ℂ) = V) (hV'c : V'.map (starRingEnd ℂ) = V')
    (hWV : W * V = -(V * W)) (hV'W' : V' * W' = -(W' * V'))
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ)
    (v : FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ) :
    star (legSpinSubst firstLegChart 1 ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)]
        (reconstructionSubstitutionMap (sc := sc) p γ w ρ V V' Y b μ h q (-star A) v)) =
      reconstructionSubstitutionMap (sc := sc) p γ w ρ V V' Y b μ h q A
        (star (legSpinSubst firstLegChart 1 ![W'.map (starRingEnd ℂ), W'.map (starRingEnd ℂ)]
          v)) := by
  have hCC : W.map (starRingEnd ℂ) * W'.map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hW, Matrix.map_one _ (map_zero _) (map_one _)]
  have hA : -(-star A) = -star (-A) := by rw [star_neg]
  unfold reconstructionSubstitutionMap
  rw [eq_barRow_map_conj_of_map_conj_eq (map_conj_reconstructionInC_neg_star p γ w ρ Y b μ q hW
      hγ A),
    eq_barRow_map_conj_of_map_conj_eq (map_conj_reconstructionOutC_neg_star p γ w ρ Y b h q hW
      hγ A),
    eq_barRow_map_conj_of_map_conj_eq (M := barRow V V' (reconstructionInC p γ w ρ
      (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ (expLinkC q (-(-star A)))
        (nestedPhase p q (-(-star A)))))
      (map_conj_barRow_of_map_conj_eq V V' hVc hV'c hWV hV'W' (by
        rw [hA]; exact map_conj_reconstructionInC_neg_star p γ w ρ Y b μ q hW hγ (-A))),
    eq_barRow_map_conj_of_map_conj_eq (M := barRow V V' (reconstructionOutC p γ w ρ
      (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h (nestedPhase p q (-(-star A)))))
      (map_conj_barRow_of_map_conj_eq V V' hVc hV'c hWV hV'W' (by
        rw [hA]; exact map_conj_reconstructionOutC_neg_star p γ w ρ Y b h q hW hγ (-A)))]
  have key := LinearMap.congr_fun (legSpinSubst_one_comp_localSubstitutionMap_barRow (sc := sc) p
    hCC (unitLabelsOver Y) (fun a a' h ↦ by simp [unitLabelsOver, h])
    ((reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ (expLinkC q A)
      (nestedPhase p q A)).map (starRingEnd ℂ))
    ((reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
      (nestedPhase p q A)).map (starRingEnd ℂ))
    ((barRow V V' (reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ
      (expLinkC q (-A)) (nestedPhase p q (-A)))).map (starRingEnd ℂ))
    ((barRow V V' (reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
      (nestedPhase p q (-A)))).map (starRingEnd ℂ))) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [key, star_localSubstitutionMap]
  simp only [map_conj_map_conj]

end ReconstructionReality

end AbelianGauge.Extraction

namespace AbelianGauge.Extraction

open ExteriorAlgebra

section LocalInteractionReality

variable {G C V s : Type*} [Finite G] [LinearOrder G] [DecidableEq C] [Fintype V] [Fintype s]
  [DecidableEq s] {cube : V → C} {ψ ψb : V × s → G}

/-- **A bar-preserving monomial reality map with `conj (c̄_β c_β) = 1` fixes the mass form**
(NLM1: "`ϰᵀ ϰ = 1` preserves the mass form", QED3.tex 31a47c5 l.12378–12379; the reality form of
`map_monomialSubst_diagBilin_one`): `𝐊 ⟨ψ̄, ψ⟩_X = ⟨ψ̄, ψ⟩_X` for `𝐊 = conj ∘ map S`,
`S ψ(x, β) = c_β ψ(x, π β)`, `S ψ̄(x, β) = c̄_β ψ̄(x, π β)`. -/
theorem mapRingHom_map_monomialSubst_diagBilin_one (τ : G ≃ G) (lam : G → ℂ) (π : s ≃ s)
    (c cb : s → ℂ) (hc : ∀ β, starRingEnd ℂ (cb β * c β) = 1)
    (hτψ : ∀ a, τ (ψ a) = ψ (a.1, π a.2)) (hτψb : ∀ a, τ (ψb a) = ψb (a.1, π a.2))
    (hlψ : ∀ a, lam (ψ a) = c a.2) (hlψb : ∀ a, lam (ψb a) = cb a.2) (ν : ℝ) (X : Finset C) :
    mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam) (diagBilin cube ψ ψb ν 1 X)) =
      diagBilin cube ψ ψb ν 1 X := by
  rw [mapRingHom_map_monomialSubst_diagBilin τ lam π c cb hτψ hτψb hlψ hlψb]
  refine congrArg (fun A ↦ diagBilin cube ψ ψb ν A X) ?_
  ext γ γ'
  rw [Matrix.of_apply]
  by_cases h : γ = γ'
  · subst h
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, hc]
  · rw [Matrix.one_apply_ne fun e ↦ h (π.symm.injective e), Matrix.one_apply_ne h, mul_zero,
      map_zero]

/-- **The reality map on the local terms** (QED3.tex 31a47c5 l.12414–12423 for `𝐊`: the reality of
`I(X) = 𝓔(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X`): for a monomial reality map as in
`mapRingHom_map_monomialSubst_diagBilin_one` and a real mass `m̄ = m`, if `𝐊 F'(X) = F(X)` for every
`X`, then `𝐊 I'(X) = I(X)` for the local terms of `F'` and `F`. -/
theorem mapRingHom_map_monomialSubst_localInteraction (τ : G ≃ G) (lam : G → ℂ) (π : s ≃ s)
    (c cb : s → ℂ) (hc : ∀ β, starRingEnd ℂ (cb β * c β) = 1)
    (hτψ : ∀ a, τ (ψ a) = ψ (a.1, π a.2)) (hτψb : ∀ a, τ (ψb a) = ψb (a.1, π a.2))
    (hlψ : ∀ a, lam (ψ a) = c a.2) (hlψb : ∀ a, lam (ψb a) = cb a.2) (ν : ℝ) {m : ℂ}
    (hm : starRingEnd ℂ m = m) {F' F : Finset C → ExteriorAlgebra ℂ (G → ℂ)}
    (hF : ∀ X, mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam) (F' X)) = F X)
    (X : Finset C) :
    mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam) (localInteraction cube ψ ψb ν m F' X)) =
      localInteraction cube ψ ψb ν m F X := by
  dsimp only [AbelianGauge.localInteraction]
  rw [map_sub, map_sub, hF]
  split_ifs
  · rw [map_smul, mapRingHom_smul, hm,
      mapRingHom_map_monomialSubst_diagBilin_one τ lam π c cb hc hτψ hτψb hlψ hlψb]
  · rw [map_zero, map_zero]

end LocalInteractionReality

end AbelianGauge.Extraction

/-! ### The photon field at real parameters -/

namespace LatticeGauge.Abelian

open Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n L N M K M' K' : ℕ} [NeZero n] [NeZero L]
  [NeZero N] [NeZero K] [NeZero K'] {κb : Type*} [Fintype κb]

/-- A real matrix read in `ℂ` is real. -/
theorem map_conj_map_ofReal {m m' : Type*} (R : Matrix m m' ℝ) :
    (R.map ((↑) : ℝ → ℂ)).map (starRingEnd ℂ) = R.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp

variable (n L M K M' K') in
/-- **The weakened fluctuation field has real coefficients** (home: `LineWeakenedFluctuation`,
after `weakenedFluctuation`): `conj 𝒵(s, s') = 𝒵(s̄, s̄')`; the minimiser, the coordinate map,
the covariance root and the weakening weights are real. -/
theorem map_conj_weakenedFluctuation (k : ℕ) (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ) :
    (weakenedFluctuation (N := N) n L M K M' K' k b s s').map (starRingEnd ℂ) =
      weakenedFluctuation n L M K M' K' k b (fun c ↦ starRingEnd ℂ (s c))
        fun c ↦ starRingEnd ℂ (s' c) := by
  have hroot : (weakenedSliceCovarianceRoot (N := N) L M' K' k b s').map (starRingEnd ℂ) =
      weakenedSliceCovarianceRoot L M' K' k b fun c ↦ starRingEnd ℂ (s' c) := by
    ext i j
    simp [weakenedSliceCovarianceRoot, map_prod]
  rw [weakenedFluctuation, weakenedFluctuation, Matrix.map_mul, Matrix.map_mul, map_conj_map_ofReal,
    hroot]
  congr 2
  split_ifs
  · rw [Matrix.map_mul, map_conj_map_ofReal]
    congr 1
    ext i j
    simp [weakenedDiagonal, diagonal_apply, apply_ite (starRingEnd ℂ), map_prod]
  · ext i j
    simp [weakenedLineMinimizer, minimizerWeight, map_sum, map_prod]

variable (n L M K M' K') in
/-- **The weakened photon field of real box coordinates is real at real parameters**:
`conj Z(s'; z) = Z(s̄'; z)` (`map_conj_weakenedFluctuation`, `z` real). -/
theorem star_weakenedBasisFluctuation (k : ℕ) (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L))
    (z : (ι → ZMod N) × κb ⊕ NoncentralFace ι L N → ℝ) (σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ) :
    star (weakenedBasisFluctuation n L M K M' K' k b z σ') =
      weakenedBasisFluctuation n L M K M' K' k b z (star σ') := by
  funext l
  rw [Pi.star_apply, Complex.star_def, weakenedBasisFluctuation, RingHom.map_mulVec,
    map_conj_weakenedFluctuation]
  have hz : (⇑(starRingEnd ℂ) ∘ fun Υ ↦ (z Υ : ℂ)) = fun Υ ↦ (z Υ : ℂ) := by
    funext Υ
    simp
  rw [hz]
  rfl

variable (n L M K M' K') in
/-- **The photon field at the reflected box point and a real vertex** (the photon part of NLM1's
"transform `ζ ↦ -ζ`", QED3.tex 31a47c5 l.12358–12361, the premise `hZ` of
`mapRingHom_map_legSpinSubst_weakenedFirstFamily_neg_star`): at real parameters `σ̄' = σ'`,
`Z(σ'; -z) = -conj Z(σ'; z)` (`weakenedBasisFluctuation_piCongrRight_iccNeg`,
`star_weakenedBasisFluctuation`). -/
theorem weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star (k : ℕ)
    (b : OrthonormalBasis κb ℝ (blockAxialKernel ι L)) {p₀ : ℝ}
    (Φ : (ι → ZMod N) × κb ⊕ NoncentralFace ι L N → Set.Icc (-p₀) p₀)
    {σ' : (ι → ZMod K) ⊕ (ι → ZMod K') → ℂ} (hσ' : star σ' = σ') :
    weakenedBasisFluctuation n L M K M' K' k b
        (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ)))
        σ' =
      -star (weakenedBasisFluctuation n L M K M' K' k b (fun c ↦ (Φ c : ℝ)) σ') := by
  rw [weakenedBasisFluctuation_piCongrRight_iccNeg, star_weakenedBasisFluctuation, hσ']

end LatticeGauge.Abelian
