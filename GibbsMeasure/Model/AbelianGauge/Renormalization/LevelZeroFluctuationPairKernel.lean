/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationPairKernel
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovarianceChargeConjugation

/-!
# The pair expectations of the level-zero fluctuation substitution under charge conjugation

The comparison of Wick covariances in the charge symmetry of [NL1, prop:rgnl-symmetries]
(QED3.tex 31a47c5 l.12437–12474) at the first level `k = 0`. The fluctuation substitution
replaces the extra generators by `W_0^#(s'', B) = evalMatrix (H_0(s'') Γ_0(s'', B)) δ_{α,B}` and
`W̄_0^#(s'', B) = evalMatrix H_0(s'') δ_{α,-B}` (`levelZeroFluctuationField`,
`barLevelZeroFluctuationField`; `H̄_0 = H_0`); the level-zero fluctuation Gaussian has the
constant mode weight `ν = 1/48` (l.10990–10992), so its pair expectations are the kernel
`E_B 𝒢_U(B) E_{-B}ᵀ / ν` of `𝒢_U(B) = H_0 Γ_0 H̄_0ᵀ` (l.12453–12460: "with `ν = 1/48` at zero
... the same formula holds at every level").

* `AffineSignedPerm.transpose_mul_mul_transpose_eq_neg`: for a symmetric `H` commuting with
  `1 ⊗ V` and `Γ₁ᵀ = (1 ⊗ -V) Γ₀ (1 ⊗ V)`, `(H Γ₁ Hᵀ)ᵀ = -(1 ⊗ -V) (H Γ₀ Hᵀ) (1 ⊗ -V)`.
* `AffineSignedPerm.transpose_levelZeroDiagonal`,
  `AffineSignedPerm.levelZeroDiagonal_mul_one_kronecker`: `H_0` is symmetric and spin-scalar.
* `transpose_levelZeroPairKernel_neg_chamber`: the printed `𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹`
  (l.12461–12464) at `k = 0`, the chamber spinors, `𝖢 = iγ₂`, every weakening parameter, from
  `Γ_0(t, -B)ᵀ = 𝖢⁻¹ Γ_0(t, B) 𝖢` (`transpose_levelZeroCovariance_neg_chamber`); no hypothesis.
* `gaussianMoment_pairMap_evalMatrix_chargeConj`: the pair expectations of evaluated fields on
  the activity legs (no unit columns) for a Gaussian of a constant mode weight `c` at `-B` are
  those at `B` after `chamberChargeConj` (the level-zero form of
  `gaussianMoment_pairMap_fromCols_evalMatrix_chargeConj`).
* `gaussianMoment_levelZeroFluctuationField_neg_chamber`: the instance at the level-zero
  fluctuation fields of the chamber spinors, every weakening parameter, every constant weight.
* `gaussianMoment_levelZeroFluctuationField_neg_vertex`: the premise `hcov` of
  `isChargeConjugate_fluctuationActivity_of_val_eq` at the level-zero fluctuation fields
  (connection `ζ.1 + ζ.2`, weakening `1_U`, `ν = 1/48` or any constant weight) for RN1's
  `Cg = chamberChargeConj (iγ₂)`; no hypothesis.

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, proof of prop:rgnl-symmetries.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AffineSignedPerm

/-- **The transpose of a symmetric spin-scalar sandwich**: if `H` is symmetric and commutes with
`1 ⊗ V`, and `Γ₁ᵀ = (1 ⊗ -V) Γ₀ (1 ⊗ V)`, then `(H Γ₁ Hᵀ)ᵀ = -((1 ⊗ -V) (H Γ₀ Hᵀ) (1 ⊗ -V))`
(the step from the covariance to the pair kernel `𝒢 = H Γ H̄ᵀ`, `H̄ = H`, at `𝖢⁻¹ = -𝖢`). -/
theorem transpose_mul_mul_transpose_eq_neg {S s : Type*} [Fintype S] [DecidableEq S] [Fintype s]
    {H Γ₀ Γ₁ : Matrix (S × s) (S × s) ℂ} {V : Matrix s s ℂ}
    (hH : H * ((1 : Matrix S S ℂ) ⊗ₖ V) = ((1 : Matrix S S ℂ) ⊗ₖ V) * H) (hHt : Hᵀ = H)
    (hΓ : Γ₁ᵀ = ((1 : Matrix S S ℂ) ⊗ₖ (-V)) * Γ₀ * ((1 : Matrix S S ℂ) ⊗ₖ V)) :
    (H * Γ₁ * Hᵀ)ᵀ =
      -(((1 : Matrix S S ℂ) ⊗ₖ (-V)) * (H * Γ₀ * Hᵀ) * ((1 : Matrix S S ℂ) ⊗ₖ (-V))) := by
  have hH' : H * ((1 : Matrix S S ℂ) ⊗ₖ (-V)) = ((1 : Matrix S S ℂ) ⊗ₖ (-V)) * H := by
    rw [Matrix.kronecker_neg, Matrix.mul_neg, Matrix.neg_mul, hH]
  calc (H * Γ₁ * Hᵀ)ᵀ = H * (Γ₁ᵀ * H) := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hHt]
    _ = H * ((1 : Matrix S S ℂ) ⊗ₖ (-V)) * Γ₀ * (((1 : Matrix S S ℂ) ⊗ₖ V) * H) := by
        rw [hΓ]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix S S ℂ) ⊗ₖ (-V)) * H * Γ₀ * (H * ((1 : Matrix S S ℂ) ⊗ₖ V)) := by
        rw [hH', hH]
    _ = ((1 : Matrix S S ℂ) ⊗ₖ (-V)) * (H * Γ₀ * Hᵀ) * ((1 : Matrix S S ℂ) ⊗ₖ V) := by
        rw [hHt]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Matrix.kronecker_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

section Diagonal

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s]

/-- **`H_0(s)` is symmetric** (it is diagonal). -/
theorem transpose_levelZeroDiagonal (sc K L : ℕ) (t : (Fin (n + 1) → ZMod K) → ℂ) :
    (levelZeroDiagonal (N := N) (s := s) sc K L t)ᵀ = levelZeroDiagonal sc K L t :=
  diagonal_transpose _

/-- **`H_0(s)` commutes with the spin matrices** (`levelZeroDiagonal_eq_kronecker`). -/
theorem levelZeroDiagonal_mul_one_kronecker [Fintype s] (sc K L : ℕ)
    (t : (Fin (n + 1) → ZMod K) → ℂ) (W : Matrix s s ℂ) :
    levelZeroDiagonal sc K L t *
        ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ W) *
        levelZeroDiagonal sc K L t := by
  rw [levelZeroDiagonal_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

end Diagonal

end AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **The pair expectations of evaluated fields at `-B` are those at `B` after charge
conjugation, for a constant mode weight** (QED3.tex 31a47c5 l.12466–12474; the level-zero form of
`gaussianMoment_pairMap_fromCols_evalMatrix_chargeConj`, with the fields on the activity legs
directly and the Gaussian of mode weight `c`, `c = 1/48` at `k = 0`): for kernels with
`𝒢(-B)ᵀ = -(1 ⊗ 𝖢⁻¹) 𝒢(B) (1 ⊗ 𝖢⁻¹)`, `𝖢ᵀ = 𝖢⁻¹ = -𝖢`, and spin-diagonal Hölder quotients
`δ`, `δ'` at `B`, `-B`, `⟨φ(u) φ(v)⟩_{-B} = ⟨φ(Cg u) φ(Cg v)⟩_B` for `Cg = chamberChargeConj 𝖢`. -/
theorem gaussianMoment_pairMap_evalMatrix_chargeConj {N sc : ℕ} [NeZero N] {s B : Type*}
    [Fintype s] [Fintype B] [LinearOrder (B × s)] [LinearOrder (ActivityLeg N sc s)]
    {C : Matrix s s ℂ} (hCt : Cᵀ = -C) {G G' Hb Hb' : Matrix (ChamberSite N × s) (B × s) ℂ}
    {δ δ' : Matrix (HolderPair N sc × s) (ChamberSite N × s) ℂ}
    (hδ : δ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) =
      ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C) * δ)
    (hδ' : δ' * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) =
      ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C) * δ')
    (hT : (G' * Hb'ᵀ)ᵀ = -(((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (-C)) *
      (G * Hbᵀ) * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (-C))))
    (c : ℂˣ) (u v : ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :
    gaussianMoment (diagonal fun _ : B × s ↦ (c : ℂ))
        [pairMap (evalMatrix G' δ') (evalMatrix Hb' δ) u,
          pairMap (evalMatrix G' δ') (evalMatrix Hb' δ) v] =
      gaussianMoment (diagonal fun _ : B × s ↦ (c : ℂ))
        [pairMap (evalMatrix G δ) (evalMatrix Hb δ') (chamberChargeConj C u),
          pairMap (evalMatrix G δ) (evalMatrix Hb δ') (chamberChargeConj C v)] := by
  refine gaussianMoment_diagonal_pairMap_eq_of_barSwap (fun _ ↦ c) _ _ _ _ _ _
    (chamberChargeConj C) (chamberChargeConj_apply_toLex_zero C)
    (chamberChargeConj_apply_toLex_one C) ?_ u v
  have hd : (diagonal fun _ : B × s ↦ ((c⁻¹ : ℂˣ) : ℂ)) =
      ((c⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) := (smul_one_eq_diagonal _).symm
  have key := transpose_evalMatrix_mul_evalMatrix_eq hCt hδ hδ' hT
  simp only [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, transpose_smul,
    transpose_transpose, Matrix.mul_neg, neg_neg]
  rw [key]

section LevelZero

variable {N K sc : ℕ} [NeZero N] [NeZero K] (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The transpose identity of the level-zero fluctuation pair kernel** (NLM1, QED3.tex 31a47c5
l.12461–12464: "The transpose identities for the fermion kernels give
`𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹`", at `k = 0`): for `𝒢(s''; B) = H_0(s'') Γ_0(s'', B) H̄_0(s'')ᵀ`
(l.12453–12455; `H̄_0 = H_0`) of the chamber spinors (`γ_μ = diag(σ_μ, -σ_μ)`), RN1's
`𝖢 = iγ₂`, `𝖢⁻¹ = -𝖢`, the link field `e^{iqB}` and the phases `e^{iqτB}`, at every weakening
parameter `s''` (the source's `s'' = 1_U`), every block map and every `Γ`; no hypothesis
(`transpose_levelZeroCovariance_neg_chamber`, `transpose_mul_mul_transpose_eq_neg`). -/
theorem transpose_levelZeroPairKernel_neg_chamber
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    (levelZeroDiagonal (s := Fin 2 ⊕ Fin 2) sc K L s'' *
        levelZeroCovariance chamberGamma w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
          (expLinkC q fun c ↦ (-Bl) (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q τ fun c ↦ (-Bl) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s'' *
        (levelZeroDiagonal (s := Fin 2 ⊕ Fin 2) sc K L s'')ᵀ)ᵀ =
      -(((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (-(Complex.I • chamberGamma 1))) *
        (levelZeroDiagonal (s := Fin 2 ⊕ Fin 2) sc K L s'' *
          levelZeroCovariance chamberGamma w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
            (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s'' *
          (levelZeroDiagonal (s := Fin 2 ⊕ Fin 2) sc K L s'')ᵀ) *
        ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (-(Complex.I • chamberGamma 1)))) := by
  obtain ⟨-, -, -, hC, -, -, -, -, -, -, -⟩ := chamberChargeConj_spec
  have hγ : (fun μ : Fin 3 ↦ fromBlocks (Matrix.pauli μ) 0 0 (-Matrix.pauli μ)) =
      chamberGamma := rfl
  rw [hγ] at hC
  have hΓ0 := transpose_levelZeroCovariance_neg_chamber w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
    cubeNeighbours q τ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s''
  rw [hγ, hC] at hΓ0
  exact transpose_mul_mul_transpose_eq_neg
    (levelZeroDiagonal_mul_one_kronecker sc K L s'' _) (transpose_levelZeroDiagonal sc K L s'') hΓ0

/-- **The pair expectations of the level-zero fluctuation substitution at `-B` are those at `B`
after charge conjugation** (QED3.tex 31a47c5 l.12466–12474 at `k = 0`): for the level-zero
fluctuation fields `W_0^#(s'', ±B)`, `W̄_0^#(s'', ±B)` of the chamber spinors and RN1's
`Cg = chamberChargeConj (iγ₂)`, the Gaussian of any constant mode weight `c` (the source's
`ν = 1/48`) gives `⟨φ(u) φ(v)⟩_{-B} = ⟨φ(Cg u) φ(Cg v)⟩_B`, at every weakening parameter `s''`,
every block map, every `Γ` and every linear phase map `τ`; no hypothesis
(`transpose_levelZeroPairKernel_neg_chamber`, the spin-diagonal Hölder quotients at `±B`). -/
theorem gaussianMoment_levelZeroFluctuationField_neg_chamber
    [LinearOrder (ChamberSite N × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (c : ℂˣ)
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (u v : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :
    gaussianMoment (@diagonal (ChamberSite N × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ (c : ℂ))
        [pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L (-Bl) s'')
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L (-Bl) s'') u,
        pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L (-Bl) s'')
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L (-Bl) s'') v] =
      gaussianMoment (@diagonal (ChamberSite N × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ (c : ℂ))
        [pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L Bl s'')
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L Bl s'')
          (chamberChargeConj (Complex.I • chamberGamma 1) u),
        pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L Bl s'')
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L Bl s'')
          (chamberChargeConj (Complex.I • chamberGamma 1) v)] := by
  obtain ⟨-, -, -, hC, -, hCt, -, -, -, -, -⟩ := chamberChargeConj_spec
  have hγ : (fun μ : Fin 3 ↦ fromBlocks (Matrix.pauli μ) 0 0 (-Matrix.pauli μ)) =
      chamberGamma := rfl
  rw [hγ] at hC
  rw [hC] at hCt
  have hT := transpose_levelZeroPairKernel_neg_chamber (sc := sc) w ρ p β ℓ m Γ bL τ q L Bl s''
  have hδ := holderQuotient_mul_one_kronecker (s := Fin 2 ⊕ Fin 2)
    (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
    (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1) (Complex.I • chamberGamma 1)
  have hδ' := holderQuotient_mul_one_kronecker (s := Fin 2 ⊕ Fin 2)
    (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
    (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1) (Complex.I • chamberGamma 1)
  have key := gaussianMoment_pairMap_evalMatrix_chargeConj hCt hδ hδ' hT c u v
  simp only [levelZeroFluctuationField, barLevelZeroFluctuationField, neg_neg]
  exact key

/-- **The input `hcov` of the charge symmetry of `E_0^#`** (QED3.tex 31a47c5 l.12466–12474 at
`k = 0`; the premise `hcov` of `isChargeConjugate_fluctuationActivity_of_val_eq` at the
fluctuation fields of the level-zero `F`, `levelZeroFiniteActivity`): at the connection
`ζ.1 + ζ.2`, every union `U` (the weakening parameter `1_U = vertex U`) and every constant mode
weight `c` (the level-zero Gaussian has `c = 1/48`), RN1's `Cg = chamberChargeConj (iγ₂)` gives
`⟨φ(u) φ(v)⟩_{-ζ} = ⟨φ(Cg u) φ(Cg v)⟩_ζ`; no hypothesis. -/
theorem gaussianMoment_levelZeroFluctuationField_neg_vertex
    [LinearOrder (ChamberSite N × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (c : ℂˣ)
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (U : Finset (Fin 3 → ZMod K)) (u v : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :
    gaussianMoment (@diagonal (ChamberSite N × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ (c : ℂ))
        [pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L
            ((-ζ).1 + (-ζ).2) (Localization.vertex U))
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L ((-ζ).1 + (-ζ).2)
            (Localization.vertex U)) u,
        pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L
            ((-ζ).1 + (-ζ).2) (Localization.vertex U))
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L ((-ζ).1 + (-ζ).2)
            (Localization.vertex U)) v] =
      gaussianMoment (@diagonal (ChamberSite N × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ (c : ℂ))
        [pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2)
            (Localization.vertex U))
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L (ζ.1 + ζ.2)
            (Localization.vertex U))
          (chamberChargeConj (Complex.I • chamberGamma 1) u),
        pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2)
            (Localization.vertex U))
          (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L (ζ.1 + ζ.2)
            (Localization.vertex U))
          (chamberChargeConj (Complex.I • chamberGamma 1) v)] := by
  have hζ : (-ζ).1 + (-ζ).2 = -(ζ.1 + ζ.2) := by rw [Prod.fst_neg, Prod.snd_neg, neg_add]
  rw [hζ]
  exact gaussianMoment_levelZeroFluctuationField_neg_chamber w ρ p β ℓ m Γ bL τ q α L c
    (ζ.1 + ζ.2) (Localization.vertex U) u v

end LevelZero

end AbelianGauge
