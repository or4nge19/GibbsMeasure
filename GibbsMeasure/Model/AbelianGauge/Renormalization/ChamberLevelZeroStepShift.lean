/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepContours
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepAssembly
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationMaps
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepMeanField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationField
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianExpectation
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockGauge

/-!
# The shift identity of the step at level zero, and the two normalisations of `W`

**Label RV127-k (review RV127), verbatim:** `R_48 = map ((pairMap (48 • 1) 1).prodMap id)` (W ↦ 48
W, W̄ ↦ W̄ on the fluctuation generators) identifies lane C9's generators, which are the print's
(Ψ^f = Ψ^c + F₀⁻¹W, Ψ̄^f = Ψ̄^c + W̄ against `e^{-⟨W̄,W⟩^ch}`, mode measure 1/48, l.10838–10849,
l.10989–10995, l.11390–11393, l.12730–12731), with the counting generators of the level-zero block
integration (48 F₀⁻¹W and W̄ against the unit Gaussian, a READING): W_C9 = 48 W_bi, W̄_C9 = W̄_bi.
The split (48, 1) is not fixed by the two Gaussians (any (a, b) with ab = 48 carries one to the
other); it is fixed by the block integration's substitution, which keeps W̄. Compiled: the Gaussian
identity and the shift identity with a general factor P (no premise); the insertion `(48⁻¹F)⁻ᵀ` at P
= 48 as a REDUCTION on `hΓ₀ : Γ_0(1) = F⁻¹` for a given matrix F. Not compiled: the failure of the
shift identity at P = 1 as a statement about maps (only `(48⁻¹F)⁻ᵀ ≠ F⁻ᵀ`, linear algebra); that the
F of hΓ₀ is the block integration's F; any norm statement. R_48 does not preserve the weighted
coefficient norms off the balanced sector (weight √48 on W and W̄ against 48 on W and 1 on W̄).
(The identity of the `F` of `hΓ₀` with the block integration's `F` is stated downstream, in
`ChamberLevelZeroStepCovariance`.)

QED3.tex 31a47c5, proof of thm:rgnl-current-step at `k = 0`: the shift identity
`ev ∘ shift 1 = ev_1` (l.12753–12756, l.12795–12797) between lane C9's level-zero fluctuation
field `W_0^#(1, B)` (`levelZeroFluctuationField`) and the substitution `Ψ^f = Ψ^c + Γ W`,
`Ψ̄^f = Ψ̄^c + W̄` of the level-zero block integration
(`val_blockIntegral_chamberLevelZeroDensity`,
`inl_comp_pairMap_inv_smul_terminalFineMaps_add_inr_single_zero`).

**The two normalisations, said first.** They do NOT match as they stand: lane C9's field at
`s'' = 1` shifts `ψ ↦ ψ + F_0⁻¹ W`, `ψ̄ ↦ ψ̄ + W̄` (`Γ_0(1) = F_0⁻¹`, `H_0(1) = 1`) and integrates
`W` against the weight `ν_t = 1/48` (two-point kernel `48`, print l.10993–10995, weight
`w_W = √48`, l.11398–11399); the block integration substitutes `Ψ ↦ Ψ^c + 48 F_0⁻¹ W` against the
unit Gaussian `e^{-W̄ W}` (the counting `Γ = 48 F_0⁻¹`, READING of l.10989–10995). With the
carrier's evaluation `secondEvaluation`, which fixes `W`, the shift gives the insertion
`F_0⁻ᵀ` where the block integration has `48 F_0⁻ᵀ`: the factor is exactly `48` on the unbarred
fluctuation generator, `1` on the barred one (`inv_transpose_inv_fortyEight_smul_eq`,
`inv_transpose_inv_fortyEight_smul_ne`). Both two-point kernels are `48 F_0⁻¹`; the rescaling
`R_48 : W ↦ 48 W, W̄ ↦ W̄` of the fluctuation generators carries lane C9's Gaussian to the unit one
(`gaussianPartialIntegral_eq_one_map_pairMap_fortyEight`) AND makes the shift identity hold with
the substitution of the block integration
(`map_fortyEight_secondEvaluation_fluctuationShift_levelZero_of_eq_inv`): the identification of
the generators is `W_C9 = 48 W`, `W̄_C9 = W̄`, not the identity.

* `ExteriorAlgebra.gaussianPartialIntegral_map_pairMap_prodMap`: a substitution `(P, Q)` of the
  integration pairs with `Q diag(ν') Pᵀ = diag(ν)` turns the Gaussian of weight `ν` into the one of
  weight `ν'`, times `∏ ν⁻¹ ∏ ν' det P det Q`.
* `ExteriorAlgebra.gaussianPartialIntegral_eq_one_map_pairMap_fortyEight`: the level-zero
  Gaussian (`ν_t = 1/48`) is the unit Gaussian after `R_48`.
* `AbelianGauge.map_pairMap_prodMap_secondEvaluation_map_inr`: the rescaled evaluation of an
  element of the first localization.
* `AbelianGauge.levelZeroFluctuationField_one_eq`,
  `AbelianGauge.barLevelZeroFluctuationField_one_eq`:
  `W_0^#(1, B)` has the rows `Γ_0(1)ᵀ` of the level-zero leg reading `evalMatrix 1 δ_B`, and
  `W̄_0^#(1, B)` the rows `1` of `evalMatrix 1 δ_{-B}` (no premise).
* `AbelianGauge.map_pairMap_prodMap_secondEvaluation_fluctuationShift_levelZero`: THE SHIFT
  IDENTITY AT LEVEL ZERO with the factor `P` (no premise): `R_P ∘ ev ∘ shift(W_0^#(1))` on the
  legs is the insertion `inl ∘ pairMap (P Γ_0(1)ᵀ) 1 + inr ∘ φ`.
* `AbelianGauge.map_fortyEight_secondEvaluation_fluctuationShift_levelZero_of_eq_inv`: at
  `P = 48`, PREMISE `Γ_0(1) = F⁻¹` named first (lane C9's
  `AffineSignedPerm.exists_levelZeroCovariance_one_eq_inv` on its domain), it is the insertion
  `inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ φ` of the block integration.
* `AbelianGauge.inv_transpose_inv_fortyEight_smul_eq`,
  `AbelianGauge.inv_transpose_inv_fortyEight_smul_ne`:
  the exact factor: `(48⁻¹ F)⁻ᵀ = 48 F⁻ᵀ`, and `≠ F⁻ᵀ` for invertible `F` on a nonempty index.

## References

* QED3.tex 31a47c5: l.10838–10849, l.10989–10995, l.11376–11399, l.12753–12756, l.12795–12797.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace ExteriorAlgebra

section Rescaling

variable {κ N : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]

/-- **A substitution of the integration pairs changes the Gaussian weight**: if
`Q diag(ν') Pᵀ = diag(ν)`, the Gaussian partial integral of weight `ν` of the substituted element
`(pairMap P Q × id)_* x` is `∏ₜ νₜ⁻¹ ∏ₜ ν'ₜ det P det Q` times the Gaussian partial integral of
weight `ν'` of `x` (`berezinPartial_map_pairMap` and the substitution of the quadratic form). -/
theorem gaussianPartialIntegral_map_pairMap_prodMap (ν ν' : κ → ℂˣ) (P Q : Matrix κ κ ℂ)
    (h : Q * diagonal (fun t ↦ (ν' t : ℂ)) * Pᵀ = diagonal fun t ↦ (ν t : ℂ))
    (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν (map ((pairMap P Q).prodMap LinearMap.id) x) =
      ((∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) * (∏ t, (ν' t : ℂ)) * (P.det * Q.det)) •
        gaussianPartialIntegral ν' x := by
  have e : (pairMap P Q).prodMap (LinearMap.id : N →ₗ[ℂ] N) ∘ₗ
      LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N = LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N ∘ₗ pairMap P Q :=
    LinearMap.ext fun _ ↦ by simp
  have e2 : ∀ y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ),
      map ((pairMap P Q).prodMap LinearMap.id) (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) y) =
        map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) (map (pairMap P Q) y) := fun y ↦ by
    rw [← AlgHom.comp_apply, map_comp_map, e, ← map_comp_map, AlgHom.comp_apply]
  have hinl : map ((pairMap P Q).prodMap LinearMap.id) (map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N)
      (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν' t : ℂ))))) =
      map (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N)
        (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : ℂ)))) := by
    rw [e2, IsNilpotent.map_exp (isNilpotent_gaussianForm _) (map (pairMap P Q)),
      map_pairMap_gaussianForm, h]
  have h1 : (∏ t, (ν' t : ℂ)) * ∏ t, (((ν' t)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun t _ ↦ Units.mul_inv (ν' t)
  rw [gaussianPartialIntegral_apply, gaussianPartialIntegral_apply, ← hinl, ← map_mul,
    berezinPartial_map_pairMap, smul_smul, smul_smul]
  congr 1
  linear_combination (-((∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) * (P.det * Q.det))) * h1

/-- **The level-zero fluctuation Gaussian is the unit Gaussian after `W ↦ 48 W`** (QED3.tex
31a47c5 l.10847–10849 and l.10993–10995: the Gaussian `e^{-⟨W̄, W⟩^ch} dW` of mode measure `1/48`,
two-point kernel `48` times the identity, against the unit Gaussian `e^{-W̄ W}` of the counting
generators): for a weight `νₜ = 1/48` on every mode, the normalised Gaussian partial integral is the
unit one of the rescaled element `R_48 x`, `R_48 = pairMap (48 · 1) 1 × id` (`W ↦ 48 W`, `W̄ ↦ W̄`).
-/
theorem gaussianPartialIntegral_eq_one_map_pairMap_fortyEight {dκ : DecidableEq κ}
    (ν : κ → ℂˣ) (hν : ∀ t, (ν t : ℂ) = 48⁻¹) (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    gaussianPartialIntegral ν x =
      gaussianPartialIntegral 1
        (map ((pairMap ((48 : ℂ) • (1 : Matrix κ κ ℂ)) 1).prodMap LinearMap.id) x) := by
  obtain rfl : dκ = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  have key := gaussianPartialIntegral_map_pairMap_prodMap (N := N) 1 ν
    ((48 : ℂ) • (1 : Matrix κ κ ℂ)) 1 (by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [hν]
      · simp [hij, Matrix.one_apply_ne hij]) x
  rw [det_smul, det_one] at key
  have hc : (∏ t : κ, ((((1 : κ → ℂˣ) t)⁻¹ : ℂˣ) : ℂ)) * (∏ t, (ν t : ℂ)) *
      ((48 : ℂ) ^ Fintype.card κ * 1 * 1) = 1 := by
    simp only [Pi.one_apply, inv_one, Units.val_one, Finset.prod_const_one, one_mul, mul_one, hν,
      Finset.prod_const, Finset.card_univ]
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (48 : ℂ) ≠ 0), one_pow]
  rw [key, hc, one_smul]

end Rescaling

end ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Rescaled

variable {G F E : Type*} [Fintype G] [DecidableEq G] [Fintype F] [AddCommGroup E] [Module ℂ E]

/-- **The rescaled evaluation of an element of the first localization**: for an insertion
`inl ∘ pairMap A Ab + inr ∘ φ` (a fluctuation part and a `W`-free part `φ`), the rescaling
`R_P = pairMap P 1 × id` of the fluctuation generators after the evaluation of `(map inr) y` is the
exterior map of `R_P ∘ Φ₀ ∘ pairMap U Ub + (inl ∘ pairMap (P A) Ab + inr ∘ φ) ∘ pairMap R Rb`. -/
theorem map_pairMap_prodMap_secondEvaluation_map_inr (P A Ab : Matrix G G ℂ)
    (Φ₀ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) (φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (U Ub R Rb : Matrix G F ℂ) (y : ExteriorAlgebra ℂ (F ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map ((pairMap P 1).prodMap LinearMap.id)
        (secondEvaluation Φ₀ (LinearMap.inl ℂ _ E ∘ₗ pairMap A Ab + LinearMap.inr ℂ _ E ∘ₗ φ)
          U Ub R Rb (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _) y)) =
      ExteriorAlgebra.map ((pairMap P 1).prodMap LinearMap.id ∘ₗ Φ₀ ∘ₗ pairMap U Ub +
        (LinearMap.inl ℂ _ E ∘ₗ pairMap (P * A) Ab + LinearMap.inr ℂ _ E ∘ₗ φ) ∘ₗ
          pairMap R Rb) y := by
  classical
  let _ : LinearOrder G := LinearOrder.lift' _ (Fintype.equivFin G).injective
  have hA : ∀ g, pairMap P 1 (pairMap A Ab g) = pairMap (P * A) Ab g := fun g ↦ by
    rw [← LinearMap.comp_apply (pairMap P 1) (pairMap A Ab), pairMap_comp_pairMap, Matrix.one_mul]
  rw [secondEvaluation_map_inr, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  refine congrArg (fun f ↦ ExteriorAlgebra.map f y) (LinearMap.ext fun g ↦ Prod.ext ?_ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prodMap_apply, Prod.fst_add,
      LinearMap.inl_apply, LinearMap.inr_apply, map_add, map_zero, hA]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prodMap_apply, Prod.snd_add,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.id_apply]

end Rescaled

/-- **The exact factor between the two normalisations** (QED3.tex 31a47c5 l.10989–10995): the
fluctuation part `(48⁻¹ F)⁻ᵀ` of the substitution of the level-zero block integration is `48` times
the transposed inverse `F⁻ᵀ` that lane C9's field `W_0^#(1, B)` inserts (no premise; `(c A)⁻¹ =
c⁻¹ A⁻¹` for `c ≠ 0`). -/
theorem inv_transpose_inv_fortyEight_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Fm : Matrix ι ι ℂ) : ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ = (48 : ℂ) • Fm⁻¹ᵀ := by
  rw [Matrix.inv_smul_of_ne_zero _ (by norm_num : (48 : ℂ)⁻¹ ≠ 0), inv_inv, transpose_smul]

/-- **`(48⁻¹ F)⁻ᵀ ≠ F⁻ᵀ`** (linear algebra): for an invertible `F` on a nonempty index,
`(48⁻¹ F)⁻ᵀ = 48 F⁻ᵀ` (`inv_transpose_inv_fortyEight_smul_eq`) differs from `F⁻ᵀ`. It is a statement
about these two matrices only, not about the evaluation maps. -/
theorem inv_transpose_inv_fortyEight_smul_ne {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Fm : Matrix ι ι ℂ) (hF : IsUnit Fm.det) : ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ ≠ Fm⁻¹ᵀ := by
  rw [inv_transpose_inv_fortyEight_smul_eq]
  intro h
  have h47 : (47 : ℂ) • Fm⁻¹ᵀ = 0 := by
    rw [show (47 : ℂ) = 48 - 1 by norm_num, sub_smul, h, one_smul, sub_self]
  have h0 : Fm⁻¹ = 0 := by
    have := (smul_eq_zero.1 h47).resolve_left (by norm_num)
    rwa [transpose_eq_zero] at this
  have h1 := Matrix.mul_nonsing_inv Fm hF
  rw [h0, Matrix.mul_zero] at h1
  exact zero_ne_one h1

section LevelZeroShift

variable {N K sc : ℕ} [NeZero N] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The rows of `W_0^#(1, B)`** (QED3.tex 31a47c5 l.11376–11393 at `s'' = 1`, with `H_0(1) = 1`,
l.7823–7824): lane C9's level-zero fluctuation field at the parameters `1` is `Γ_0(1)ᵀ` times the
level-zero leg reading `evalMatrix 1 δ_{α,B}` (`transpose_mul_evalMatrix`, `levelZeroDiagonal_one`;
no premise). -/
theorem levelZeroFluctuationField_one_eq (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    levelZeroFluctuationField (sc := sc) (K := K) γ w ρ p β ℓ m Γ bL τ q α L Bl 1 =
      (levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
        (1 : (Fin 3 → ZMod K) → ℂ))ᵀ *
      evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
        (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
          (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
          (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)) := by
  rw [transpose_mul_evalMatrix, Matrix.one_mul, levelZeroFluctuationField, levelZeroDiagonal_one,
    Matrix.one_mul]

omit [NeZero K] in
/-- **The rows of `W̄_0^#(1, B)`** (QED3.tex 31a47c5 l.11376–11393 at `s'' = 1`): lane C9's barred
level-zero fluctuation field at the parameters `1` is `1` times the barred leg reading
`evalMatrix 1 δ_{α,-B}` (no premise). -/
theorem barLevelZeroFluctuationField_one_eq (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    barLevelZeroFluctuationField (s := s) (sc := sc) (K := K) q α L Bl 1 =
      (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ) *
      evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
        (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
          (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
          (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)) := by
  rw [Matrix.one_mul, barLevelZeroFluctuationField, levelZeroDiagonal_one]

/-- **The shift identity at level zero, with the factor `P` of the fluctuation generators**
(QED3.tex 31a47c5 l.12753–12756 and l.12795–12797 at `k = 0`: "Adding `W_k^#(1, B)` to `ψ^#` in a
polynomial and then applying `ev` gives `ev_1`"): for every rescaling `P` of the fluctuation
generators, every `W`-free insertion `φ` and every unit insertion `Φ₀`, the evaluation
`R_P ∘ secondEvaluation Φ₀ (inr ∘ φ) 0 0 (evalMatrix 1 δ_B) (evalMatrix 1 δ_{-B})` after the shift
`ψ^# ↦ ψ^# + W_0^#(1, B)` of lane C9's level-zero finite activity, on an element `(map inr) y` of
the first localization, is the exterior map of the insertion `inl ∘ pairMap (P Γ_0(1)ᵀ) 1 + inr ∘ φ`
on the leg reading (no premise). At `P = 1` (the evaluation that fixes `W`) the fluctuation part is
`Γ_0(1)ᵀ`; the block integration needs `48 Γ_0(1)ᵀ` (`inv_transpose_inv_fortyEight_smul_ne`). -/
theorem map_pairMap_prodMap_secondEvaluation_fluctuationShift_levelZero {E : Type*}
    [AddCommGroup E] [Module ℂ E] (P : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
    (Φ₀ : ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) × E)
    (φ : ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (y : ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map ((pairMap P 1).prodMap LinearMap.id)
        (secondEvaluation Φ₀ (LinearMap.inr ℂ _ E ∘ₗ φ) 0 0
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)))
          (fluctuationShift (pairMap
            (levelZeroFluctuationField (sc := sc) (K := K) γ w ρ p β ℓ m Γ bL τ q α L Bl 1)
            (barLevelZeroFluctuationField (s := s) (sc := sc) (K := K) q α L Bl 1))
            (ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _) y))) =
      ExteriorAlgebra.map ((LinearMap.inl ℂ _ E ∘ₗ pairMap (P *
          (levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
            (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
            (1 : (Fin 3 → ZMod K) → ℂ))ᵀ) 1 + LinearMap.inr ℂ _ E ∘ₗ φ) ∘ₗ
        pairMap
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)))) y := by
  have key := DFunLike.congr_fun (secondEvaluation_comp_fluctuationShift Φ₀
    (LinearMap.inr ℂ _ E ∘ₗ φ) 0 0
    (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
      (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
        (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))
    (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
      (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
        (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
        (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)))
    (levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
      (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod K) → ℂ))ᵀ 1)
    (ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _) y)
  rw [AlgHom.comp_apply] at key
  rw [levelZeroFluctuationField_one_eq, barLevelZeroFluctuationField_one_eq, key,
    map_pairMap_prodMap_secondEvaluation_map_inr, pairMap_zero_zero, LinearMap.comp_zero,
    LinearMap.comp_zero, zero_add]

/-- **The shift identity at level zero in the normalisation of the block integration** (QED3.tex
31a47c5 l.12753–12756, l.12795–12797 with l.10838–10849 and l.10989–10995 at `k = 0`). PREMISE,
named first: `hΓ₀ : Γ_0(1) = F⁻¹` (`Γ_0(1) = F_0(B)⁻¹`, eq:local-level-zero-families l.7764 with
"At `s = 1` these are the exact operators", l.7768; it is the conclusion of lane C9's
`AffineSignedPerm.exists_levelZeroCovariance_one_eq_inv` on its gauge domain, here assumed at the
given `F`; this theorem is a REDUCTION on it). Then, with the
rescaling `R_48 : W ↦ 48 W`, `W̄ ↦ W̄` of the fluctuation generators, the evaluation after the shift
`ψ^# ↦ ψ^# + W_0^#(1, B)` on the first localization is the insertion
`inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ φ` — at `φ = σ^c` the substitution `Ψ^f = Ψ^c + 48 F⁻¹ W`,
`Ψ̄^f = Ψ̄^c + W̄` of the level-zero block integration
(`inl_comp_pairMap_inv_smul_terminalFineMaps_add_inr_single_zero`). `R_48` carries lane C9's
fluctuation Gaussian of weight `1/48` to the unit Gaussian of the block integration
(`ExteriorAlgebra.gaussianPartialIntegral_eq_one_map_pairMap_fortyEight`). -/
theorem map_fortyEight_secondEvaluation_fluctuationShift_levelZero_of_eq_inv {E : Type*}
    [AddCommGroup E] [Module ℂ E] (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (Fm : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
    (hΓ₀ : levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
      (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod K) → ℂ) = Fm⁻¹)
    (Φ₀ : ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) × E)
    (φ : ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (y : ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map ((pairMap
        ((48 : ℂ) • (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)) 1).prodMap
          LinearMap.id)
        (secondEvaluation Φ₀ (LinearMap.inr ℂ _ E ∘ₗ φ) 0 0
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)))
          (fluctuationShift (pairMap
            (levelZeroFluctuationField (sc := sc) (K := K) γ w ρ p β ℓ m Γ bL τ q α L Bl 1)
            (barLevelZeroFluctuationField (s := s) (sc := sc) (K := K) q α L Bl 1))
            (ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _) y))) =
      ExteriorAlgebra.map ((LinearMap.inl ℂ _ E ∘ₗ pairMap ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ 1 +
          LinearMap.inr ℂ _ E ∘ₗ φ) ∘ₗ
        pairMap
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))
          (evalMatrix (1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
            (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
              (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
              (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)))) y := by
  rw [map_pairMap_prodMap_secondEvaluation_fluctuationShift_levelZero, hΓ₀,
    inv_transpose_inv_fortyEight_smul_eq, Matrix.smul_mul, Matrix.one_mul]

end LevelZeroShift

end AbelianGauge
