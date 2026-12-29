/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSecondActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SharpRows
public import GibbsMeasure.Model.ChamberDirac.WeakenedCovarianceChargeConjugation
public import GibbsMeasure.Model.ChamberDirac.TerminalTorus
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickBarSwap

/-!
# The pair expectations of the fluctuation substitution under charge conjugation

The comparison of Wick covariances in the charge symmetry of [NL1, prop:rgnl-symmetries]
(QED3.tex:12437–12474 at 31a47c5). The fluctuation substitution `I_{s'', B}` replaces the
extra generators by `W_k^#(s'', B) = H_k Γ_k W` and `W̄_k^#(s'', B) = H̄_k W̄` and their Hölder
quotients (`weakenedFluctuationField`, `barWeakenedFluctuationField`). Its pair expectations for
the identity Gaussian of `W` are the kernel `E_B 𝒢_U(B) E_{-B}ᵀ` of
`𝒢_U(B) = H_k Γ_k H̄_kᵀ` (QED3.tex:12450–12456), `E_B = (1; δ_B)` the evaluation of the ordinary
legs and of the Hölder quotients at `B`.

* `chamberChargeConj_apply_toLex_zero`, `chamberChargeConj_apply_toLex_one`: the charge
  conjugation `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ` of the chamber generators exchanges the bars with the
  leg matrices `-(1 ⊗ 𝖢)ᵀ` and `(1 ⊗ 𝖢)ᵀ`.
* `evalMatrix_eq_transpose_fromRows_mul`: the evaluation matrix is `(E_δ H)ᵀ`.
* `transpose_evalMatrix_mul_evalMatrix_eq`: from `𝒢(-B)ᵀ = -𝖢⁻¹ 𝒢(B) 𝖢⁻¹` (`𝖢ᵀ = 𝖢⁻¹ = -𝖢`)
  and spin-diagonal Hölder quotients, the kernel at `-B` is `(1 ⊗ 𝖢)` times the transposed kernel
  at `B` times `(1 ⊗ 𝖢)ᵀ`.
* `gaussianMoment_pairMap_fromCols_evalMatrix_chargeConj`: hence the pair expectations at `-B` are
  those at `B` after charge conjugation (QED3.tex:12466–12474, "Anticommuting `φ̄_-` and `φ_-`
  therefore gives …; Same-bar pair expectations vanish in both substitutions. The pair generators
  are obtained by the identical linear Hölder maps at `B, -B`").
* `gaussianMoment_weakenedFluctuationField_neg_chamber`: the instance at the fluctuation fields
  of the three-dimensional chamber spinors (`𝖢 = iγ₂`), for every weakening parameter `s''` and
  blocks of `N₁ ≠ 0` chamber sites; `gaussianMoment_weakenedFluctuationField_neg_torusBlocks`
  at the aligned torus blocks (`card_filter_torusBlockIndex_chamberSite`: `ℓ³ · 48` sites);
  `gaussianMoment_weakenedFluctuationField_neg_vertex`: the premise `hcov` of
  `isChargeConjugate_fluctuationActivity_of_val_eq` at the fluctuation fields of
  `sum_chamberFiniteActivity_filter_subset` (connection `ζ.1 + ζ.2`, weakening `1_U`), for the
  first-localization `Cg` (`legSpinSubst firstLegChart`).

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, proof of prop:rgnl-symmetries.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge.Extraction

variable {N sc : ℕ} [NeZero N] {s : Type*} [Fintype s]

/-- **The charge conjugation at the unbarred generators**: `(Cg u)(ξ, 0) = ∑_{ξ'}
-(1 ⊗ 𝖢)ᵀ_{ξ ξ'} u(ξ', 1)`, `1 ⊗ 𝖢` on the ordinary and the Hölder legs. -/
theorem chamberChargeConj_apply_toLex_zero (C : Matrix s s ℂ)
    (u : ActivityLeg N sc s ×ₗ Fin 2 → ℂ) (ξ : ActivityLeg N sc s) :
    chamberChargeConj C u (toLex (ξ, 0)) =
      ∑ ξ', (-(fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) 0 0
        ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C))ᵀ) ξ ξ' *
        u (toLex (ξ', 1)) := by
  simp only [chamberChargeConj, legSpinSubst_activityLegChart_apply, ofLex_toLex,
    Equiv.symm_swap, Equiv.swap_apply_left]
  rcases ξ with ⟨x, σ⟩ | ⟨r, σ⟩ <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, legSpin, legRespin, Matrix.one_apply]

/-- **The charge conjugation at the barred generators**: `(Cg u)(ξ, 1) = ∑_{ξ'}
(1 ⊗ 𝖢)ᵀ_{ξ ξ'} u(ξ', 0)`. -/
theorem chamberChargeConj_apply_toLex_one (C : Matrix s s ℂ)
    (u : ActivityLeg N sc s ×ₗ Fin 2 → ℂ) (ξ : ActivityLeg N sc s) :
    chamberChargeConj C u (toLex (ξ, 1)) =
      ∑ ξ', (fromBlocks ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) 0 0
        ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C))ᵀ ξ ξ' *
        u (toLex (ξ', 0)) := by
  simp only [chamberChargeConj, legSpinSubst_activityLegChart_apply, ofLex_toLex,
    Equiv.symm_swap, Equiv.swap_apply_right]
  rcases ξ with ⟨x, σ⟩ | ⟨r, σ⟩ <;>
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, legSpin, legRespin, Matrix.one_apply]

end AbelianGauge.Extraction

namespace AffineSignedPerm

/-- **The evaluation matrix is a transposed product**: `evalMatrix H δ = (E_δ H)ᵀ` with the
evaluation `E_δ = fromRows 1 δ` of the ordinary legs and of the Hölder quotients. -/
theorem evalMatrix_eq_transpose_fromRows_mul {C V Q : Type*} [Fintype C] [DecidableEq C]
    (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) : evalMatrix H δ = (fromRows 1 δ * H)ᵀ := by
  rw [fromRows_mul, Matrix.one_mul, transpose_fromRows]
  rfl

/-- **The evaluated pair kernel at `-B`** (QED3.tex:12466–12474 at 31a47c5): if
`𝒢(-B)ᵀ = -(1 ⊗ 𝖢⁻¹) 𝒢(B) (1 ⊗ 𝖢⁻¹)` for `𝒢 = G Hbᵀ` and `𝖢ᵀ = 𝖢⁻¹ = -𝖢`, and the Hölder
quotients `δ`, `δ'` at `B`, `-B` commute with the spin action, then the kernel
`E_{-B} 𝒢(-B) E_Bᵀ` of the evaluated fields at `-B` is `(1 ⊗ 𝖢) (E_B 𝒢(B) E_{-B}ᵀ)ᵀ (1 ⊗ 𝖢)ᵀ`,
`1 ⊗ 𝖢` on the ordinary and the Hölder legs. -/
theorem transpose_evalMatrix_mul_evalMatrix_eq {S Q B s : Type*} [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] [Fintype B] [Fintype s] {C : Matrix s s ℂ} (hCt : Cᵀ = -C)
    {G G' Hb Hb' : Matrix (S × s) (B × s) ℂ} {δ δ' : Matrix (Q × s) (S × s) ℂ}
    (hδ : δ * ((1 : Matrix S S ℂ) ⊗ₖ C) = ((1 : Matrix Q Q ℂ) ⊗ₖ C) * δ)
    (hδ' : δ' * ((1 : Matrix S S ℂ) ⊗ₖ C) = ((1 : Matrix Q Q ℂ) ⊗ₖ C) * δ')
    (hT : (G' * Hb'ᵀ)ᵀ =
      -(((1 : Matrix S S ℂ) ⊗ₖ (-C)) * (G * Hbᵀ) * ((1 : Matrix S S ℂ) ⊗ₖ (-C)))) :
    (evalMatrix G' δ')ᵀ * evalMatrix Hb' δ =
      fromBlocks ((1 : Matrix S S ℂ) ⊗ₖ C) 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ C) *
        ((evalMatrix G δ)ᵀ * evalMatrix Hb δ')ᵀ *
        (fromBlocks ((1 : Matrix S S ℂ) ⊗ₖ C) 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ C))ᵀ := by
  classical
  have hE : ∀ δ₀ : Matrix (Q × s) (S × s) ℂ,
      δ₀ * ((1 : Matrix S S ℂ) ⊗ₖ C) = ((1 : Matrix Q Q ℂ) ⊗ₖ C) * δ₀ →
      fromBlocks ((1 : Matrix S S ℂ) ⊗ₖ C) 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ C) * fromRows 1 δ₀ =
        fromRows 1 δ₀ * ((1 : Matrix S S ℂ) ⊗ₖ C) := fun δ₀ h ↦ by
    rw [fromBlocks_mul_fromRows, fromRows_mul, h]
    simp
  have hC1 : ((1 : Matrix S S ℂ) ⊗ₖ (-C))ᵀ = (1 : Matrix S S ℂ) ⊗ₖ C := by
    rw [← kroneckerMap_transpose, transpose_one, transpose_neg, hCt, neg_neg]
  have hC2 : ((1 : Matrix S S ℂ) ⊗ₖ C)ᵀ = -((1 : Matrix S S ℂ) ⊗ₖ C) := by
    rw [← kroneckerMap_transpose, transpose_one, hCt, kronecker_neg]
  have h𝒢 : G' * Hb'ᵀ =
      ((1 : Matrix S S ℂ) ⊗ₖ C) * (G * Hbᵀ)ᵀ * ((1 : Matrix S S ℂ) ⊗ₖ C)ᵀ := by
    rw [← transpose_transpose (G' * Hb'ᵀ), hT]
    simp only [transpose_neg, transpose_mul, transpose_transpose, hC1, hC2, Matrix.mul_neg,
      Matrix.mul_assoc]
  have h2 : (fromRows 1 δ)ᵀ *
      (fromBlocks ((1 : Matrix S S ℂ) ⊗ₖ C) 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ C))ᵀ =
        ((1 : Matrix S S ℂ) ⊗ₖ C)ᵀ * (fromRows 1 δ)ᵀ := by
    rw [← transpose_mul, hE δ hδ, transpose_mul]
  calc (evalMatrix G' δ')ᵀ * evalMatrix Hb' δ =
        fromRows 1 δ' * (G' * Hb'ᵀ) * (fromRows (1 : Matrix (S × s) (S × s) ℂ) δ)ᵀ := by
        simp only [evalMatrix_eq_transpose_fromRows_mul, transpose_transpose, transpose_mul,
          Matrix.mul_assoc]
    _ = fromBlocks ((1 : Matrix S S ℂ) ⊗ₖ C) 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ C) *
          fromRows (1 : Matrix (S × s) (S × s) ℂ) δ' * (Hb * Gᵀ) *
        ((fromRows (1 : Matrix (S × s) (S × s) ℂ) δ)ᵀ *
          (fromBlocks ((1 : Matrix S S ℂ) ⊗ₖ C) 0 0 ((1 : Matrix Q Q ℂ) ⊗ₖ C))ᵀ) := by
        rw [h𝒢, hE δ' hδ', h2]
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = _ := by
        simp only [evalMatrix_eq_transpose_fromRows_mul, transpose_transpose, transpose_mul,
          Matrix.mul_assoc]

/-- **The aligned blocks of chamber sites**: the block of side `ℓ` of `(ℤ/ℓJ)³` around each
`e : (ℤ/J)³` carries `ℓ³ · 48` chamber sites (`ℓ³` photon sites, `|SignedPerm (Fin 3)| = 48`);
in particular `torusBlockIndex ℓ J` is onto. -/
theorem card_filter_torusBlockIndex_chamberSite (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
    (e : Fin 3 → ZMod J) :
    #{v : (Fin 3 → ZMod (ℓ * J)) × SignedPerm (Fin 3) | torusBlockIndex ℓ J v.1 = e} =
      ℓ ^ 3 * 48 := by
  have h := (isTorusBlocks_torusBlockIndex (ι := Fin 3) ℓ J).card_filter (NeZero.pos ℓ)
    (p := ZMod.torusCast (ℓ * J)) (fun μ ↦ ZMod.torusCast_single _ μ) (torusBlockCenter ℓ J e)
  rw [torusBlockIndex_torusBlockCenter] at h
  have h48 : Fintype.card (SignedPerm (Fin 3)) = 48 := by
    rw [← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hprod : ({v | torusBlockIndex ℓ J v.1 = e} :
      Finset ((Fin 3 → ZMod (ℓ * J)) × SignedPerm (Fin 3))) =
      ({x | torusBlockIndex ℓ J x = e} : Finset _) ×ˢ univ := by
    ext v
    simp
  rw [hprod, card_product, h, card_univ, h48]

end AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **The pair expectations of the evaluated fields at `-B` are those at `B` after charge
conjugation** (QED3.tex:12466–12474 at 31a47c5): for fields `fromCols 0 (evalMatrix · ·)` on the
generators of the first localization (zero at the unit labels) whose kernels satisfy
`𝒢(-B)ᵀ = -(1 ⊗ 𝖢⁻¹) 𝒢(B) (1 ⊗ 𝖢⁻¹)`, `𝖢ᵀ = 𝖢⁻¹ = -𝖢`, with spin-diagonal Hölder quotients `δ`,
`δ'` at `B`, `-B`, and for every `cg` acting on the activity legs as `Cg ψ = 𝖢 ψ̄`,
`Cg ψ̄ = -𝖢 ψ` (`chamberChargeConj`), the identity Gaussian of the extra generators gives
`⟨φ(u) φ(v)⟩_{-B} = ⟨φ(cg u) φ(cg v)⟩_B`. -/
theorem gaussianMoment_pairMap_fromCols_evalMatrix_chargeConj {N sc : ℕ} [NeZero N]
    {s B₁ : Type*} [Fintype s] [Fintype B₁] [LinearOrder (B₁ × s)]
    [LinearOrder (FirstLeg N sc s B₁)] {C : Matrix s s ℂ} (hCt : Cᵀ = -C)
    {G G' Hb Hb' : Matrix (ChamberSite N × s) (B₁ × s) ℂ}
    {δ δ' : Matrix (HolderPair N sc × s) (ChamberSite N × s) ℂ}
    (hδ : δ * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) =
      ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C) * δ)
    (hδ' : δ' * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ C) =
      ((1 : Matrix (HolderPair N sc) (HolderPair N sc) ℂ) ⊗ₖ C) * δ')
    (hT : (G' * Hb'ᵀ)ᵀ = -(((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (-C)) *
      (G * Hbᵀ) * ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ (-C))))
    (cg : (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) → FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)
    (hcg : ∀ u, cg u ∘ lexMap Sum.inr = chamberChargeConj C (u ∘ lexMap Sum.inr))
    (u v : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) :
    gaussianMoment (diagonal fun _ : B₁ × s ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (fromCols 0 (evalMatrix G' δ')) (fromCols 0 (evalMatrix Hb' δ)) u,
          pairMap (fromCols 0 (evalMatrix G' δ')) (fromCols 0 (evalMatrix Hb' δ)) v] =
      gaussianMoment (diagonal fun _ : B₁ × s ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (fromCols 0 (evalMatrix G δ)) (fromCols 0 (evalMatrix Hb δ')) (cg u),
          pairMap (fromCols 0 (evalMatrix G δ)) (fromCols 0 (evalMatrix Hb δ')) (cg v)] := by
  let _ : LinearOrder (ActivityLeg N sc s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [pairMap_fromCols_zero, pairMap_fromCols_zero, pairMap_fromCols_zero, pairMap_fromCols_zero,
    hcg u, hcg v]
  refine gaussianMoment_diagonal_pairMap_eq_of_barSwap (fun _ ↦ 1) _ _ _ _ _ _
    (chamberChargeConj C) (chamberChargeConj_apply_toLex_zero C)
    (chamberChargeConj_apply_toLex_one C) ?_ _ _
  simp only [inv_one, Units.val_one, diagonal_one, Matrix.mul_one, transpose_transpose,
    Matrix.mul_neg, neg_neg]
  exact transpose_evalMatrix_mul_evalMatrix_eq hCt hδ hδ' hT

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] (w : Fin 4 → ℝ) (ρ : ℝ)
  {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (L : ℕ) [NeZero L]
  (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The pair expectations of the chamber fluctuation substitution at `-B` are those at `B`
after charge conjugation** (QED3.tex:12466–12474 at 31a47c5; the input `hcov` of
`isChargeConjugate_fluctuationActivity_of_val_eq` at the chamber fields, for every `cg` acting
on the activity legs as `chamberChargeConj` with NLM1's `𝖢 = iγ₂`, e.g. the first-localization
`Cg`, `legSpinSubst_firstLegChart_swap_comp_lexMap_inr`): for the fluctuation fields
`W_k^#(s'', ±B)`, `W̄_k^#(s'', ±B)` of the three-dimensional chamber spinors
(`γ_μ = diag(σ_μ, -σ_μ)`, `γ₅ = [[0, 1], [1, 0]]`, `H̄ = (1 ⊗ 𝖢⁻¹) H(-B) (1 ⊗ 𝖢)`), at the
coarse phases `e^{iqτ_c B}` of any linear `τ_c` (`e^{iqτ_c(-B)} = e^{-iqτ_c B}`,
`expPhaseC_neg`), at every weakening parameter `s''` and for blocks of `N₁ ≠ 0` chamber sites,
`⟨φ(u) φ(v)⟩_{-B} = ⟨φ(cg u) φ(cg v)⟩_B` for the identity Gaussian of `W`. From
`𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹`
(`transpose_weakenedPairKernel_inv`) and the spin-diagonal Hölder quotients at `±B`. -/
theorem gaussianMoment_weakenedFluctuationField_neg_chamber [LinearOrder (B₁ × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁)] {N₁ : ℕ} (hN0 : N₁ ≠ 0)
    (hN : ∀ e, #{v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) | β₁ v.1 = e} = N₁) (c' : ℝ)
    (Bl : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (cg : (FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ) →
      FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ)
    (hcg : ∀ u, cg u ∘ lexMap Sum.inr =
      chamberChargeConj (Complex.I • chamberGamma 1) (u ∘ lexMap Sum.inr))
    (u v : FirstLeg (n * Nc) sc (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ) :
    gaussianMoment (@diagonal (B₁ × (Fin 2 ⊕ Fin 2)) ℂ (fun a b ↦ LinearOrder.toDecidableEq a b) _
        fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
          (expPhaseC q τc) q a b' α ℓ₁ c' (-Bl) s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (-Bl) s'') u,
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
          (expPhaseC q τc) q a b' α ℓ₁ c' (-Bl) s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (-Bl) s'') v] =
      gaussianMoment (@diagonal (B₁ × (Fin 2 ⊕ Fin 2)) ℂ (fun a b ↦ LinearOrder.toDecidableEq a b) _
        fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
          (expPhaseC q τc) q a b' α ℓ₁ c' Bl s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Bl s'') (cg u),
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
          (expPhaseC q τc) q a b' α ℓ₁ c' Bl s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a
            b' α ℓ₁ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Bl s'')
          (cg v)] := by
  obtain ⟨-, -, -, hC, -, hCt, hCC, hCC', hγC, hΓC, -⟩ := chamberChargeConj_spec
  have hγ : (fun μ : Fin 3 ↦ fromBlocks (Matrix.pauli μ) 0 0 (-Matrix.pauli μ)) =
      chamberGamma := rfl
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      chamberGammaFive := rfl
  rw [hγ] at hC hγC
  rw [hC] at hCt hCC hCC' hγC hΓC
  rw [hΓ] at hΓC
  have hz : expLinkC q (fun c ↦ (-Bl) (LatticeLink.equivCubicalCell.symm c)) =
      (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))⁻¹ := expLinkC_neg q _
  have hψ : expPhaseC q τ (fun c ↦ (-Bl) (LatticeLink.equivCubicalCell.symm c)) =
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))⁻¹ := expPhaseC_neg q τ _
  have hψc : expPhaseC q τc (fun c ↦ (-Bl) (LatticeLink.equivCubicalCell.symm c)) =
      (expPhaseC q τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))⁻¹ := expPhaseC_neg q τc _
  have hT := transpose_weakenedPairKernel_inv chamberGamma w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc
    chamberGammaFive cubeNeighbours π
    (expPhaseC q τc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b' c'
    (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
    (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) hCC hCt hCC' hγC
    (Or.inr hΓC) hN0 hN s''
  rw [← hz, ← hψ, ← hψc] at hT
  have hδ := holderQuotient_mul_one_kronecker (s := Fin 2 ⊕ Fin 2)
    (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
    (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1) (Complex.I • chamberGamma 1)
  have hδ' := holderQuotient_mul_one_kronecker (s := Fin 2 ⊕ Fin 2)
    (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
    (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1) (Complex.I • chamberGamma 1)
  have key := gaussianMoment_pairMap_fromCols_evalMatrix_chargeConj hCt hδ hδ' hT cg hcg u v
  simp only [weakenedFluctuationField, barWeakenedFluctuationField, neg_neg]
  exact key


/-- **The charge-conjugation identity of the pair expectations at the aligned torus blocks**
(QED3.tex:12466–12474 at 31a47c5): `gaussianMoment_weakenedFluctuationField_neg_chamber` for
the unit blocks `β₁ = torusBlockIndex ℓ J` of side `ℓ` of `(ℤ/ℓJ)³`, which have `ℓ³ · 48` chamber
sites each (`card_filter_torusBlockIndex_chamberSite`). -/
theorem gaussianMoment_weakenedFluctuationField_neg_torusBlocks {ℓ J : ℕ} [NeZero ℓ] [NeZero J]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (ℓ * J)))
    (τ : (CubicalCell (Fin 3 → ZMod (ℓ * J)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (ℓ * J)) × SignedPerm (Fin 3) → ℂ)) (π : (Fin 3 → ZMod J) → Bc)
    (τc : (CubicalCell (Fin 3 → ZMod (ℓ * J)) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod J) → ℂ))
    [LinearOrder ((Fin 3 → ZMod J) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (ℓ * J) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod J))] (c' : ℝ)
    (Bl : LatticeLink (Fin 3 → ZMod (ℓ * J)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ)
    (cg : (FirstLeg (ℓ * J) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod J) ×ₗ Fin 2 → ℂ) →
      FirstLeg (ℓ * J) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod J) ×ₗ Fin 2 → ℂ)
    (hcg : ∀ u, cg u ∘ lexMap Sum.inr =
      chamberChargeConj (Complex.I • chamberGamma 1) (u ∘ lexMap Sum.inr))
    (u v : FirstLeg (ℓ * J) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod J) ×ₗ Fin 2 → ℂ) :
    gaussianMoment (@diagonal ((Fin 3 → ZMod J) × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ c' (-Bl) s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (-Bl) s'') u,
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ c' (-Bl) s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (-Bl) s'') v] =
      gaussianMoment (@diagonal ((Fin 3 → ZMod J) × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ c' Bl s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) Bl s'') (cg u),
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ c' Bl s'')
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L (torusBlockIndex ℓ J) m
            chamberGammaFive τ π (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) Bl s'') (cg v)] :=
  gaussianMoment_weakenedFluctuationField_neg_chamber w ρ p L (torusBlockIndex ℓ J) m τ π τc q a b'
    α ℓ₁ (mul_ne_zero (pow_ne_zero _ (NeZero.ne ℓ)) (by norm_num))
    (card_filter_torusBlockIndex_chamberSite ℓ J) c' Bl s'' cg hcg u v

/-- **The input `hcov` of the charge symmetry of `E_k^#` at the assembly** (QED3.tex:12466–12474
at 31a47c5; the premise `hcov` of `isChargeConjugate_fluctuationActivity_of_val_eq` at the
fluctuation fields of `sum_chamberFiniteActivity_filter_subset`, with `ν = 1`): at the fine torus
`(ℤ/L^k N')³`, `N' = L M K'`, the unit blocks `β₁ = torusCoarse (L^k) N'` (the blocks of
`chamberFluctuationLogarithm_mem_supportAlg`), the connection `ζ.1 + ζ.2`, every union `U` (the
weakening parameter `1_U = vertex U`) and the charge conjugation `Cg` of the first-localization
generators (`legSpinSubst firstLegChart` with `(𝖢, -𝖢)`, `𝖢 = iγ₂`; an involution,
`legSpinSubst_swap_involutive`): `⟨φ(u) φ(v)⟩_{-ζ} = ⟨φ(Cg u) φ(Cg v)⟩_ζ`. -/
theorem gaussianMoment_weakenedFluctuationField_neg_vertex {k M K' : ℕ} [NeZero M] [NeZero K']
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
    (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K')))
    (hβ : ∀ x, β₁ x = EuclideanSpace.torusCoarse (L ^ k) (L * (M * K')) x)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (c' : ℝ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (U : Finset (Fin 3 → ZMod K))
    (u v : FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2 → ℂ) :
    gaussianMoment (@diagonal ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ
            π (expPhaseC q τc) q a b' α ℓ₁ c' ((-ζ).1 + (-ζ).2) (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            ((-ζ).1 + (-ζ).2) (Localization.vertex U)) u,
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ
            π (expPhaseC q τc) q a b' α ℓ₁ c' ((-ζ).1 + (-ζ).2) (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            ((-ζ).1 + (-ζ).2) (Localization.vertex U)) v] =
      gaussianMoment (@diagonal ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ
        (fun a b ↦ LinearOrder.toDecidableEq a b) _ fun _ ↦ ((1 : ℂˣ) : ℂ))
        [pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ
            π (expPhaseC q τc) q a b' α ℓ₁ c' (ζ.1 + ζ.2) (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            (ζ.1 + ζ.2) (Localization.vertex U))
          (legSpinSubst firstLegChart (Equiv.swap 0 1)
            ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)] u),
        pairMap (weakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ
            π (expPhaseC q τc) q a b' α ℓ₁ c' (ζ.1 + ζ.2) (Localization.vertex U))
          (barWeakenedFluctuationField (sc := sc) chamberGamma w ρ p L β₁ m chamberGammaFive τ π
            (expPhaseC q τc) q a b' α ℓ₁ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            (ζ.1 + ζ.2) (Localization.vertex U))
          (legSpinSubst firstLegChart (Equiv.swap 0 1)
            ![Complex.I • chamberGamma 1, -(Complex.I • chamberGamma 1)] v)] := by
  obtain rfl : β₁ = torusBlockIndex (L ^ k) (L * (M * K')) := funext fun x ↦ (hβ x).trans rfl
  have hζ : (-ζ).1 + (-ζ).2 = -(ζ.1 + ζ.2) := by rw [Prod.fst_neg, Prod.snd_neg, neg_add]
  rw [hζ]
  exact gaussianMoment_weakenedFluctuationField_neg_torusBlocks w ρ L m q a b' α ℓ₁ p τ π τc c'
    (ζ.1 + ζ.2) (Localization.vertex U) _
    (legSpinSubst_firstLegChart_swap_comp_lexMap_inr _) u v

end AbelianGauge
