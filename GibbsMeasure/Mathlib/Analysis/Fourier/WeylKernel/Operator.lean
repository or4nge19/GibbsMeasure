/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Unique

/-!
# The continuous kernel of a Gaussian normal form

`weylKernel F s X` is the continuous kernel `k_X^{(s)}` of `QED3/QED3.tex` (31a47c5):3011–3016:
the sum of the regularized kernels of a finite Gaussian normal-form presentation
`X = ∑ⱼ W(δⱼ) (cⱼ e_{Qⱼ,λⱼ} Υⱼ)(E)` (and `0` for an operator without one). It does not depend on
the presentation:

* `weylKernel_eq_sum`: for every presentation over a finite type and `s > 0`, `weylKernel F s X`
  is the sum of its regularized kernels (`sum_regularizedKernel_eq_of_sum_eq`);
* `weylKernel_add`, `weylKernel_smul`: on the normal-form algebra it is additive and
  homogeneous (`exists_eq_sum_weyl_mul_gaussian` presents its members);
* `weylKernel_one`: the kernel of the identity is the regularized kernel of `δ = 0`, `Q = 0`,
  `λ = 0`, `c = 1`, `Υ = 1`, the heat kernel `gaussianKernel (2s I) 0 (x - y)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory BoundedContinuousFunction Complex EuclideanSpace Matrix

namespace MeasureTheory.Lp

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
open Classical in
/-- **The continuous kernel `k_X^{(s)}` of an operator** (QED3.tex 31a47c5:3011–3016): the sum of
the regularized kernels of a Gaussian normal-form presentation of `X` (exponents `δⱼ`, positive
semidefinite matrices `Qⱼ`, linear terms `λⱼ`, coefficients `cⱼ`, Fock operators `Υⱼ`), chosen
once; `0` if `X` has no presentation. It does not depend on the choice (`weylKernel_eq_sum`). -/
def weylKernel (s : ℝ)
    (X : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) (x y : EuclideanSpace ℝ ι) : F →L[ℂ] F :=
  if h : ∃ p : Σ n : ℕ, Fin n → EuclideanSpace ℝ ι × Matrix ι ι ℝ × (ι → ℂ) × ℂ × (F →L[ℂ] F),
      (∀ j, (p.2 j).2.1.PosSemidef) ∧ ∃ u : Fin p.1 → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F),
        (∀ j ξ, u j ξ = ((p.2 j).2.2.2.1 * scaledGaussian (p.2 j).2.1 (p.2 j).2.2.1 ξ) •
          (p.2 j).2.2.2.2) ∧ X = ∑ j, weyl F (p.2 j).1 * fourierMultiplierStarAlgHom F (u j)
  then ∑ j, regularizedKernel s (h.choose.2 j).2.1 (h.choose.2 j).2.2.1 (h.choose.2 j).2.2.2.1
    (h.choose.2 j).1 (h.choose.2 j).2.2.2.2 x y
  else 0

/-- **The kernel of an operator is the sum of the regularized kernels of any presentation**
(`sum_regularizedKernel_eq_of_sum_eq`), for `s > 0`. -/
theorem weylKernel_eq_sum {κ : Type*} [Fintype κ] {s : ℝ} (hs : 0 < s) {Q : κ → Matrix ι ι ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → ι → ℂ) (c : κ → ℂ) (δ : κ → EuclideanSpace ℝ ι)
    (Υ : κ → F →L[ℂ] F) (u : κ → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F))
    (hu : ∀ j ξ, u j ξ = (c j * scaledGaussian (Q j) (lam j) ξ) • Υ j)
    {X : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hX : X = ∑ j, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j)) (x y : EuclideanSpace ℝ ι) :
    weylKernel F s X x y = ∑ j, regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) x y := by
  classical
  let e := Fintype.equivFin κ
  have h : ∃ p : Σ n : ℕ, Fin n → EuclideanSpace ℝ ι × Matrix ι ι ℝ × (ι → ℂ) × ℂ × (F →L[ℂ] F),
      (∀ j, (p.2 j).2.1.PosSemidef) ∧ ∃ u : Fin p.1 → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F),
        (∀ j ξ, u j ξ = ((p.2 j).2.2.2.1 * scaledGaussian (p.2 j).2.1 (p.2 j).2.2.1 ξ) •
          (p.2 j).2.2.2.2) ∧ X = ∑ j, weyl F (p.2 j).1 * fourierMultiplierStarAlgHom F (u j) := by
    refine ⟨⟨Fintype.card κ, fun j ↦ (δ (e.symm j), Q (e.symm j), lam (e.symm j), c (e.symm j),
      Υ (e.symm j))⟩, fun j ↦ hQ _, fun j ↦ u (e.symm j), fun j ξ ↦ hu _ ξ, ?_⟩
    rw [hX]
    exact (Equiv.sum_comp e.symm fun j ↦ weyl F (δ j) * fourierMultiplierStarAlgHom F (u j)).symm
  rw [weylKernel, dite_eq_left h]
  obtain ⟨hQ', u', hu', hX'⟩ := h.choose_spec
  exact sum_regularizedKernel_eq_of_sum_eq hs hQ' _ _ _ _ u' hu' hQ lam c δ Υ u hu
    (hX'.symm.trans hX) x y

omit [CompleteSpace F] in
/-- The regularized kernel is linear in the coefficient. -/
theorem regularizedKernel_mul_left (s : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (a c : ℂ)
    (δ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F) (x y : EuclideanSpace ℝ ι) :
    regularizedKernel s Q lam (a * c) δ Υ x y = a • regularizedKernel s Q lam c δ Υ x y := by
  simp only [regularizedKernel, smul_smul]
  congr 1
  ring

variable {C : EuclideanSpace ℝ ι → Submodule ℂ (F →L[ℂ] F)} [SetLike.GradedMonoid C]
  {hC : ∀ δ, ∀ Υ ∈ C δ, star Υ ∈ C (-δ)}

/-- **The kernel is additive on the normal-form algebra** (presentations concatenate). -/
theorem weylKernel_add {s : ℝ} (hs : 0 < s)
    {X Y : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hX : X ∈ (weylPair (EuclideanSpace ℝ ι) F).subalgebra C hC)
    (hY : Y ∈ (weylPair (EuclideanSpace ℝ ι) F).subalgebra C hC) (x y : EuclideanSpace ℝ ι) :
    weylKernel F s (X + Y) x y = weylKernel F s X x y + weylKernel F s Y x y := by
  obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, -, -, hu, rfl⟩ := exists_eq_sum_weyl_mul_gaussian hX
  obtain ⟨m, δ', Q', lam', a', Υ', u', hQ', -, -, hu', rfl⟩ := exists_eq_sum_weyl_mul_gaussian hY
  rw [weylKernel_eq_sum hs hQ lam a δ Υ u hu rfl, weylKernel_eq_sum hs hQ' lam' a' δ' Υ' u' hu' rfl,
    weylKernel_eq_sum (κ := Fin n ⊕ Fin m) hs (Q := Sum.elim Q Q') (Sum.rec hQ hQ')
      (Sum.elim lam lam') (Sum.elim a a') (Sum.elim δ δ') (Sum.elim Υ Υ') (Sum.elim u u')
      (Sum.rec hu hu') (by rw [Fintype.sum_sum_type]; rfl), Fintype.sum_sum_type]
  rfl

/-- **The kernel is homogeneous on the normal-form algebra**. -/
theorem weylKernel_smul {s : ℝ} (hs : 0 < s)
    {X : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))}
    (hX : X ∈ (weylPair (EuclideanSpace ℝ ι) F).subalgebra C hC) (b : ℂ)
    (x y : EuclideanSpace ℝ ι) :
    weylKernel F s (b • X) x y = b • weylKernel F s X x y := by
  obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, -, -, hu, rfl⟩ := exists_eq_sum_weyl_mul_gaussian hX
  rw [weylKernel_eq_sum hs hQ lam a δ Υ u hu rfl,
    weylKernel_eq_sum hs hQ lam (fun j ↦ b * a j) δ Υ (fun j ↦ b • u j)
      (fun j ξ ↦ by rw [BoundedContinuousFunction.smul_apply, hu, smul_smul, mul_assoc])
      (by simp only [map_smul, mul_smul_comm, Finset.smul_sum]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ regularizedKernel_mul_left _ _ _ _ _ _ _ _ _

/-- **The kernel of the identity** is the regularized kernel of the term `δ = 0`, `Q = 0`,
`λ = 0`, `c = 1`, `Υ = 1`: the heat kernel `gaussianKernel (2s I) 0 (x - y)`. -/
theorem weylKernel_one {s : ℝ} (hs : 0 < s) (x y : EuclideanSpace ℝ ι) :
    weylKernel F s 1 x y = regularizedKernel s 0 0 1 0 1 x y := by
  have h := weylKernel_eq_sum (F := F) (κ := Unit) hs (Q := fun _ ↦ 0) (fun _ ↦ PosSemidef.zero)
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ (1 : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)).compContinuous twoPiSMul)
    (fun _ ξ ↦ by simp [scaledGaussian]) (X := 1)
    (by rw [Fintype.sum_unique, weyl_zero, one_mul, ← momentum_apply, map_one]) x y
  rw [h, Fintype.sum_unique]

end MeasureTheory.Lp
