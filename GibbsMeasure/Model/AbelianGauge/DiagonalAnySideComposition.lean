/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideLevels
public import GibbsMeasure.Model.AbelianGauge.CubicQuotientAnySide
public import GibbsMeasure.Specification.RandomField.OneStepRoot

/-!
# The composition of the three folds of the any-side chessboard

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(L4566–4578, the chain of the three folds of L4496–4523 on the arrays of L4534–4555): the three
levels of `DiagonalAnySideLevels` are composed with the `2kₐ`-th roots of `lem:one-step`
(eq:sides-step L4386–4393), the fold observables of each level being re-indexed into the array of
the next one.

* `AbelianGauge.prod_prod_filter_eq_prod_subtype`: the re-indexing of a product over the
  observables of the slab `j` into a product over the index type of the next array;
* `AbelianGauge.integral_photonFermionWeight_diagTorus_exp_anySide_plus_le_rpow`,
  `AbelianGauge.integral_photonFermionWeight_diagTorus_exp_anySide_minus_le_rpow`,
  `AbelianGauge.integral_photonFermionWeight_cubicProjHom_exp_anySide_le_rpow`: the roots of the
  third, second and first fold;
* `AbelianGauge.integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_three_folds`: the chain
  of the three roots, a reduction to a uniform bound `X` of the final factors on `D_m`.

The final factors are identified with `Z_{D_m}[e^{t O^fold}]` in `DiagonalAnySideFinal`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **The observables of the slab `j` re-indexed by the next array** (the re-indexing of
L4534–4555): a product over `l` and over the indices `x` with `p x` is the product over the pairs
`(l, x)`, `x : {x // p x}`. -/
theorem prod_prod_filter_eq_prod_subtype {L ι M : Type*} [Fintype L] [Fintype ι] [CommMonoid M]
    (p : ι → Prop) [DecidablePred p] [Fintype {x // p x}] (f : L → ι → M) :
    ∏ l, ∏ x ∈ Finset.univ.filter p, f l x = ∏ y : L × {x // p x}, f y.1 y.2.1 := by
  rw [Fintype.prod_prod_type' (fun l (x : {x // p x}) ↦ f l x.1)]
  exact Finset.prod_congr rfl fun l _ ↦ Finset.prod_subtype _ (fun x ↦ by simp) (f l)

/-- **The root of the third fold at every size** ([LP1] `prop:fold-any-side` L4566–4578 with
`lem:one-step` eq:sides-step L4386–4393, on the third fold L4517–4523): under the data of
`abs_integral_photonFermionWeight_diagTorus_exp_anySide_axis_pow_le_prod_fold`, if the factors of
the third fold on `D_m = D(a, 2a, 2a)` are bounded by `X`, the fold observable of the slab `j₂` of
the second fold (its factor on `D(a, 2a, n)`) is at most `e₃^{1/(2k₃)} X^{(2k₃-1)/(2k₃)}`,
`k₃ = k + 1`, `e₃ = Z_{D(a, 2a, (2k + 2)(n - (2k + 1) h))}[1]` (`prod_prod_filter_eq_prod_subtype`,
`abs_le_rpow_mul_rpow_of_pow_le_prod_mul`). -/
theorem integral_photonFermionWeight_diagTorus_exp_anySide_plus_le_rpow
    {h k a n : ℕ} [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) (r : ℝ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) (j₁ : Fin (2 * k + 1))
    (j₂ : Fin (2 * (2 * k + 1) + 1)) {X : ℝ}
    (hX : ∀ j₃ : Fin (2 * k + 1), (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
            ∏ l : Fin (2 * k + 2), ∏ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * k + 1) + 2) ×
                {x : Fin (2 * k + 2) ×
                  {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                    (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
                  (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} ↦
                (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1)) = j₃),
              Real.exp (t * O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
                foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ l *
                  ofIsometry (finRotate 3) 1 0 *
                  (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
                    ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
                    (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                      ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
                      translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                        (Pi.single 0 1 + Pi.single 2 1))))) 2 (periodicExtension
                          (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                            ((2 * a : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c))))) ≤ X) :
    (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          (n : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) n 1 1 1) c *
          ∏ l : Fin (2 * (2 * k + 1) + 2), ∏ x ∈ Finset.univ.filter (fun x : Fin (2 * k + 2) ×
              {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} ↦
              (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂),
            Real.exp (t * O (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
              (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ l *
                (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                  ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ x.1 *
                  translation (∑ μ, ((x.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                    (Pi.single 0 1 + Pi.single 2 1)))) 2 (periodicExtension
                      (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) 2
                        (fieldStrength _ r 1 c))))) ≤
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) pauli w ρ M
            (diagTorusBackground a (2 * a) ((2 * k + 2) * (n - (2 * k + 1) * h)) 1 1 1) c) ^
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) *
        X ^ ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ))) := by
  refine Eq.trans_le ?_ ((le_abs_self _).trans
    (abs_le_rpow_mul_rpow_of_pow_le_prod_mul ?_ (fun _ ↦ ?_) hX
      (abs_integral_photonFermionWeight_diagTorus_exp_anySide_axis_pow_le_prod_fold hh h4 ha hn r
        w ρ M hr hw hρ hO hsupp t j₁ j₂)))
  · exact integral_congr_ae (ae_of_all _ fun c ↦ congrArg
      (photonFermionWeight _ pauli w ρ M _ c * ·) (prod_prod_filter_eq_prod_subtype _ _))
  · exact integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c
  · exact integral_nonneg fun c ↦ mul_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- **The root of the second fold at every size** ([LP1] `prop:fold-any-side` L4566–4578 with
`lem:one-step` eq:sides-step L4386–4393, on the second fold L4505–4515): under the data of
`abs_integral_photonFermionWeight_diagTorus_exp_anySide_pow_le_prod_fold`, if the factors of the
second fold on `D(a, 2a, n)` are bounded by `X`, the fold observable of the slab `j₁` of the first
fold (its factor on `D'(a, n, n)`) is at most `e₂^{1/(2k₂)} X^{(2k₂-1)/(2k₂)}`, `k₂ = 2k + 2`,
`e₂ = Z_{D(a, (4k + 4) j', n)}[1]`, `j' = n - (4k + 3) h/2` (`prod_prod_filter_eq_prod_subtype`,
`abs_le_rpow_mul_rpow_of_pow_le_prod_mul`). -/
theorem integral_photonFermionWeight_diagTorus_exp_anySide_minus_le_rpow {h k a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) (r : ℝ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) (j₁ : Fin (2 * k + 1))
    {X : ℝ}
    (hX : ∀ j₂ : Fin (2 * (2 * k + 1) + 1), (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
          (n : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) n 1 1 1) c *
          ∏ l : Fin (2 * (2 * k + 1) + 2), ∏ x ∈ Finset.univ.filter (fun x : Fin (2 * k + 2) ×
              {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} ↦
              (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂),
            Real.exp (t * O (fieldPull (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two
              (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ l *
                (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                  ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ x.1 *
                  translation (∑ μ, ((x.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                    (Pi.single 0 1 + Pi.single 2 1)))) 2 (periodicExtension
                      (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ))) 2
                        (fieldStrength _ r 1 c))))) ≤ X) :
    (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
          (diagTorusBackground a n n 1 0 1) c *
          ∏ l : Fin (2 * k + 2), ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 *
              (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) ↦
              (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁),
            Real.exp (t * O (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
              (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ l *
                translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                  (Pi.single 0 1 + Pi.single 2 1))) 2
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ)
                    (n : ℤ))) 2 (fieldStrength _ r 1 c))))) ≤
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ)))
            (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
              (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ)
                (n : ℤ))) pauli w ρ M (diagTorusBackground a
                  ((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2))) n 1 1 1) c) ^
          (1 / (2 * ((2 * k + 1 + 1 : ℕ) : ℝ))) *
        X ^ ((2 * ((2 * k + 1 + 1 : ℕ) : ℝ) - 1) / (2 * ((2 * k + 1 + 1 : ℕ) : ℝ))) := by
  refine Eq.trans_le ?_ ((le_abs_self _).trans
    (abs_le_rpow_mul_rpow_of_pow_le_prod_mul ?_ (fun _ ↦ ?_) hX
      (abs_integral_photonFermionWeight_diagTorus_exp_anySide_pow_le_prod_fold hh h4 ha hn r
        w ρ M hr hw hρ hO hsupp t j₁)))
  · exact integral_congr_ae (ae_of_all _ fun c ↦ congrArg
      (photonFermionWeight _ pauli w ρ M _ c * ·) (prod_prod_filter_eq_prod_subtype _ _))
  · exact integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c
  · exact integral_nonneg fun c ↦ mul_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- **The root of the first fold at every size** ([LP1] `prop:fold-any-side` L4566–4578 with
`lem:one-step` eq:sides-step L4386–4393, on the first fold L4496–4503 and the start
eq:sides-jensen L4471–4480): for even `h ≥ 4`, `a = (k + 1) h`, `2a ≤ n`, `w > 0`, `|ρ| < 1`, if
the factors of the first fold on `D'(a, n, n)` are bounded by `X`, then
`Z_{C(n)}[e^{t ∑_{κ ∈ 𝒦^reg} O(τ_{v(κ)} F̃)}] ≤ e₁^{1/(2k₁)} X^{(2k₁-1)/(2k₁)}`, `k₁ = k + 1`,
`e₁ = Z_{D'((k + 1)(n - (2k + 1) h), n, n)}[1]`: the array moved by `e₀ + e₂`
(`integral_photonFermionWeight_cubicProjHom_exp_sum_translateField_add`), read on `ℤ³ / nℤ³`
(`integral_photonFermionWeight_cubicProjHom_eq_cubicTorus`), then the first fold and its root. -/
theorem integral_photonFermionWeight_cubicProjHom_exp_anySide_le_rpow {h k a n : ℕ} [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) {X : ℝ}
    (hX : ∀ j : Fin (2 * k + 1), (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
          (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
          (diagTorusBackground a n n 1 0 1) c *
          ∏ l : Fin (2 * k + 2), ∏ κ ∈ Finset.univ.filter (fun κ : (∀ μ, Fin (2 *
              (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) ↦
              (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j),
            Real.exp (t * O (fieldPull (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two
              (Pi.single 0 1) ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j l *
                translation (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                  (Pi.single 0 1 + Pi.single 2 1))) 2
                  (periodicExtension (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ)
                    (n : ℤ))) 2 (fieldStrength _ r 1 c))))) ≤ X) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2
              (fieldStrength _ r 1 c)))) ≤
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus
          (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus
            (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground ((k + 1) * (n - (2 * k + 1) * h)) n n 1 0 1) c) ^
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) *
        X ^ ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ))) := by
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hρ2 : ρ ^ 2 ≠ 1 := fun h' ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hOc : Continuous O := (Complex.continuous_re.comp
    (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO).continuous).congr fun F ↦ by
      simp only [Function.comp_apply, hO, Complex.ofReal_re]
  have : Finite ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) := finite_quotient_of_cubicTorus_le le_rfl
  let _ : Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) := Fintype.ofFinite _
  let _ : DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) := Classical.decEq _
  have hΦ : Measurable fun F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
      ∏ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
        Real.exp (t * O (fieldPull (translation (∑ μ, ((κ μ : ℕ) : ℤ) •
          diagFrameStep (h / 2) μ + (Pi.single 0 1 + Pi.single 2 1))) 2 F)) :=
    (continuous_finsetProd _ fun κ _ ↦ Real.continuous_exp.comp
      (continuous_const.mul (hOc.comp (continuous_fieldPull _ 2)))).measurable
  refine (integral_photonFermionWeight_cubicProjHom_exp_sum_translateField_add hr hw' hρ2 M n
    (Pi.single 0 1 + Pi.single 2 1)
    (fun κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) ↦
      ∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) hOc.measurable t).trans_le
    (Eq.trans_le ?_ ((le_abs_self _).trans (abs_le_rpow_mul_rpow_of_pow_le_prod_mul ?_
      (fun _ ↦ ?_) hX (abs_integral_photonFermionWeight_cubicTorus_exp_anySide_pow_le_prod_fold
        hh h4 ha hn r w ρ M hr (fun i ↦ (hw i).le) hρ.le hO hsupp t))))
  · refine Eq.trans ?_ (integral_photonFermionWeight_cubicProjHom_eq_cubicTorus n hr w ρ M hΦ)
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    simp only [Finset.mul_sum, Real.exp_sum, fieldPull_translation_eq_translateField]
  · exact integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c
  · exact integral_nonneg fun c ↦ mul_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- **Reduction of the chain of the three folds** ([LP1] `prop:fold-any-side`, L4566–4578: the
first fold L4496–4503, the second L4505–4515 on each of its fold observables, the third
L4517–4523 on each of those, each followed by the `2kₐ`-th root of `lem:one-step` eq:sides-step
L4386–4393) **to a uniform bound `X` of the final factors on `D_m = D(a, 2a, 2a)`**: for even
`h ≥ 4`, `a = (k + 1) h`, `2a ≤ n`, `w > 0`, `|ρ| < 1` and every real character expression `O` in
the base cell,
`Z_{C(n)}[e^{t ∑_κ O(τ_{v(κ)} F̃)}] ≤ e₁^{1/(2k₁)} X₁^{(2k₁-1)/(2k₁)}`,
`X₁ = e₂^{1/(2k₂)} X₂^{(2k₂-1)/(2k₂)}`, `X₂ = e₃^{1/(2k₃)} X^{(2k₃-1)/(2k₃)}`,
`k₁ = k₃ = k + 1`, `k₂ = 2k + 2`, `e₁ = Z_{D'((k+1)(n - (2k+1)h), n, n)}[1]`,
`e₂ = Z_{D(a, (4k+4)(n - (4k+3)h/2), n)}[1]`, `e₃ = Z_{D(a, 2a, (2k+2)(n - (2k+1)h))}[1]`. The
missing fact is the identification of the final factors with `Z_{D_m}[e^{t O^fold}]`
(`DiagonalAnySideFinal`). -/
theorem integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_three_folds {h k a n : ℕ}
    [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ)
      (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) {X : ℝ}
    (hX : ∀ (j₁ : Fin (2 * k + 1)) (j₂ : Fin (2 * (2 * k + 1) + 1)) (j₃ : Fin (2 * k + 1)),
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
            ∏ l : Fin (2 * k + 2), ∏ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * k + 1) + 2) ×
                {x : Fin (2 * k + 2) ×
                  {κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) //
                    (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * k + 1)) = j₁} //
                  (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * k + 1) + 1)) = j₂} ↦
                (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * k + 1)) = j₃),
              Real.exp (t * O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
                foldChainCopy axisNormal axisNormal_dvd_two 0 (h : ℤ) ((h : ℤ) + 1) j₃ l *
                  ofIsometry (finRotate 3) 1 0 *
                  (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
                    ((h / 2 : ℕ) : ℤ) ((h / 2 : ℕ) : ℤ) j₂ y.1 *
                    (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                      ((h / 2 : ℕ) : ℤ) (((h / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
                      translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ +
                        (Pi.single 0 1 + Pi.single 2 1))))) 2 (periodicExtension
                          (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                            ((2 * a : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c))))) ≤ X) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2
              (fieldStrength _ r 1 c)))) ≤
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus
          (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus
            (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground ((k + 1) * (n - (2 * k + 1) * h)) n n 1 0 1) c) ^
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) *
        ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ)))
            (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
              (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ)
                (n : ℤ))) pauli w ρ M (diagTorusBackground a
                  ((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2))) n 1 1 1) c) ^
            (1 / (2 * ((2 * k + 1 + 1 : ℕ) : ℝ))) *
          ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) (Pi.single μ 1))
              r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
                ((2 * a : ℕ) : ℤ) (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) pauli w ρ M
                (diagTorusBackground a (2 * a) ((2 * k + 2) * (n - (2 * k + 1) * h)) 1 1 1) c) ^
              (1 / (2 * ((k + 1 : ℕ) : ℝ))) *
            X ^ ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ)))) ^
            ((2 * ((2 * k + 1 + 1 : ℕ) : ℝ) - 1) / (2 * ((2 * k + 1 + 1 : ℕ) : ℝ)))) ^
          ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ))) := by
  have hfin : ∀ {A B C : ℕ}, 0 < A → 0 < B → 0 < C →
      Finite ((Fin 3 → ℤ) ⧸ diagTorus (A : ℤ) (B : ℤ) (C : ℤ)) := fun hA hB hC ↦ by
    have : NeZero (2 * _ * _ * _) :=
      ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA.ne') hB.ne') hC.ne'⟩
    exact finite_quotient_of_cubicTorus_le (cubicTorus_le_diagTorus _ _ _)
  have ha0 : 0 < a := by
    rw [ha]
    exact Nat.mul_pos k.succ_pos (by omega)
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) :=
    hfin ha0 (by omega) (by omega)
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) := Fintype.ofFinite _
  let _ : DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) := Classical.decEq _
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ)) :=
    hfin ha0 (by omega) (by omega)
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ)) :=
    Fintype.ofFinite _
  let _ : DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (n : ℤ)) :=
    Classical.decEq _
  exact integral_photonFermionWeight_cubicProjHom_exp_anySide_le_rpow hh h4 ha hn hr hw hρ M hO
    hsupp t fun j₁ ↦ integral_photonFermionWeight_diagTorus_exp_anySide_minus_le_rpow hh h4 ha hn
      r w ρ M hr (fun i ↦ (hw i).le) hρ.le hO hsupp t j₁ fun j₂ ↦
        integral_photonFermionWeight_diagTorus_exp_anySide_plus_le_rpow hh h4 ha hn r w ρ M hr
          (fun i ↦ (hw i).le) hρ.le hO hsupp t j₁ j₂ (hX j₁ j₂)

/-! ### Witness -/

/-- **The chain of the three folds at the printed scale** (`h = 18`, `k = 1`, `a = 36`, `n = 73`:
`C(73)` → `D'(36, 73, 73)`, `D'(38, 73, 73)`; `D(36, 72, 73)`, `D(36, 80, 73)`;
`D_m = D(36, 72, 72)`, `D(36, 72, 76)`): the hypothesis of
`integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_three_folds` holds with `X` the sum of
the final factors, for every real character expression in the base cell. -/
theorem integral_photonFermionWeight_cubicProjHom_seventyThree_anySide_le_rpow_three_folds
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ) ((73 : ℕ) : ℤ)
      ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ)
      ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) (((2 * (2 * 1 + 1) + 2) *
      (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) (((2 * (2 * 1 + 1) + 2) *
      (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
      (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
      (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))]
    {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 73) 2
              (fieldStrength _ r 1 c)))) ≤
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus
          (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single
            μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus
            (((1 + 1) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli w
              ρ M
            (diagTorusBackground ((1 + 1) * (73 - (2 * 1 + 1) * 18)) 73 73 1 0 1) c) ^
          (1 / (2 * ((1 + 1 : ℕ) : ℝ))) *
        ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          (((2 * (2 * 1 + 1) + 2) * (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ)
            ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
              (diagTorus ((36 : ℕ) : ℤ)
              (((2 * (2 * 1 + 1) + 2) * (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2)) : ℕ) : ℤ)
                ((73 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36
                  ((2 * (2 * 1 + 1) + 2) * (73 - (2 * (2 * 1 + 1) + 1) * (18 / 2))) 73 1 1 1) c) ^
            (1 / (2 * ((2 * 1 + 1 + 1 : ℕ) : ℝ))) *
          ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
            ((2 * 36 : ℕ) : ℤ) (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))) (Pi.single μ 1))
              r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
                ((2 * 36 : ℕ) : ℤ) (((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18) : ℕ) : ℤ))) pauli w ρ M
                (diagTorusBackground 36 (2 * 36) ((2 * 1 + 2) * (73 - (2 * 1 + 1) * 18)) 1 1 1) c) ^
              (1 / (2 * ((1 + 1 : ℕ) : ℝ))) *
            (∑ j₁ : Fin (2 * 1 + 1), ∑ j₂ : Fin (2 * (2 * 1 + 1) + 1), ∑ j₃ : Fin (2 * 1 + 1),
      (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
            ((2 * 36 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 (2 * 36) (2 * 36) 1 1 1) c *
            ∏ l : Fin (2 * 1 + 2), ∏ y ∈ Finset.univ.filter (fun y : Fin (2 * (2 * 1 + 1) + 2) ×
                {x : Fin (2 * 1 + 2) ×
                  {κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)) //
                    (⟨κ 0, (κ 0).isLt⟩ : Fin (2 * 1 + 1)) = j₁} //
                  (⟨x.2.1 1, (x.2.1 1).isLt⟩ : Fin (2 * (2 * 1 + 1) + 1)) = j₂} ↦
                (⟨y.2.1.2.1 2, (y.2.1.2.1 2).isLt⟩ : Fin (2 * 1 + 1)) = j₃),
              Real.exp (t * O (fieldPull (ofIsometry (finRotate 3).symm 1 0 *
                foldChainCopy axisNormal axisNormal_dvd_two 0 ((18 : ℕ) : ℤ) (((18 : ℕ) : ℤ) + 1)
                  j₃ l *
                  ofIsometry (finRotate 3) 1 0 *
                  (foldChainCopy diagPlusNormal diagPlusNormal_dvd_two (Pi.single 0 1)
                    ((18 / 2 : ℕ) : ℤ) ((18 / 2 : ℕ) : ℤ) j₂ y.1 *
                    (foldChainCopy diagMinusNormal diagMinusNormal_dvd_two (Pi.single 0 1)
                      ((18 / 2 : ℕ) : ℤ) (((18 / 2 : ℕ) : ℤ) + 0) j₁ y.2.1.1 *
                      translation (∑ μ, ((y.2.1.2.1 μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ +
                        (Pi.single 0 1 + Pi.single 2 1))))) 2 (periodicExtension
                          (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
                            ((2 * 36 : ℕ) : ℤ))) 2 (fieldStrength _ r 1 c)))))) ^
              ((2 * ((1 + 1 : ℕ) : ℝ) - 1) / (2 * ((1 + 1 : ℕ) : ℝ)))) ^
            ((2 * ((2 * 1 + 1 + 1 : ℕ) : ℝ) - 1) / (2 * ((2 * 1 + 1 + 1 : ℕ) : ℝ)))) ^
          ((2 * ((1 + 1 : ℕ) : ℝ) - 1) / (2 * ((1 + 1 : ℕ) : ℝ))) := by
  refine integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_three_folds (h := 18) (k := 1)
    (a := 36) (n := 73) ⟨9, rfl⟩ (by norm_num) (by norm_num) (by norm_num) hr hw hρ M hO hsupp t
    fun j₁ j₂ j₃ ↦ ?_
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ j₁))
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ j₂))
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ ?_) (Finset.mem_univ j₃))
      · exact le_rfl
      · exact integral_nonneg fun c ↦ mul_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c)
          (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    · exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun c ↦ mul_nonneg
        (photonFermionWeight_nonneg _ _ _ _ _ _ c)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun c ↦
      mul_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

end AbelianGauge
