/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Unique
public import GibbsMeasure.Model.AbelianGauge.CoverInsertionReflection
public import GibbsMeasure.Model.AbelianGauge.CoverInsertionTranslate
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorAlgebraReflection
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorKernelReflection
public import GibbsMeasure.Model.AbelianGauge.SliceRealisationKernel
public import GibbsMeasure.Model.AbelianGauge.SliceWeylTranslate

/-!
# Transport of the local operator insertions `G_X`

For `X ∈ 𝔚(S, Λ)` the insertion `G_X = G[k_X^{(s)}]` of `QED3/QED3.tex` (31a47c5):3011–3016 uses
the continuous kernel `k_X^{(s)}` of `e^{-s|E_S|²} X e^{-s|E_S|²}` (`s = 1/4` for `G_X`,
`s = 1/8` for `G'_X`). On the covering lattice it is `coverLatticeInsKernel` with the sum of the
`regularizedKernel`s of any Gaussian presentation of `X`; that sum does not depend on the
presentation (`MeasureTheory.Lp.sum_regularizedKernel_eq_of_sum_eq`).

This file proves the transport assertion of QED3.tex 31a47c5:3071–3081 for spatial coordinate
reflections and lattice translations, on the original labelled Hilbert space
`L²(ℝ^S; ℂ^{Finset Λ'})`, at every placement, both spatial mirror directions `ν`, every mirror
offset `c` and every heat parameter `s > 0`:

* `reflection_pauli_coverLatticeInsKernel_localWeyl`: the spatial reflection of `G_X` is the
  insertion `G_{X^θ}` of `X^θ = J X J⁻¹` at the reflected placement, with the source antiunitary
  `J = pauliLocalReflection`; here `X^θ ∈ 𝔚` of the reflected links and modes and
  `‖X^θ‖ = ‖X‖`. Both sides are computed from arbitrary Gaussian presentations of `X` and `X^θ`.
* `pauliLocalReflection_gaussianPresentation`: the reflected presentation itself (exponents
  `-θ_s*⁻¹ δⱼ`, forms `Oᵀ Qⱼ O`, linear parameters `-Oᵀ conj λⱼ`, constants `conj cⱼ`, coefficients
  `U conj(Υⱼ) U*`), with every condition of a local Gaussian presentation at the reflected data.
* `obsTranslate_coverLatticeInsKernel_localWeyl`: the translate of `G_X` is `G_X` at the
  translated placement (`X^g = X`, same labelled Hilbert space and norm).

Reflections in the time direction (`Θ_c G_X = G_{X*}`, eq:diag-insertion-reflection) are proved
on the covering lattice in `LocalOperatorInsertionTime`
(`obsReflect_timeMirror_coverLatticeInsKernel_localWeyl`); the box `B^♯` and the membership
`G_X ∈ 𝒢^{ev}(B^♯)` are in `CoverInsertionLocal`, `LocalOperatorInsertionLocal`. Coordinate
permutations and the coordinate bound `prop:diag-coordinate-insertions` are not stated here (owed,
Divergences row C10-P5).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Matrix ExteriorAlgebra AffineSignedPerm CubicalCell CubicalCochain
open scoped BoundedContinuousFunction

namespace AbelianGauge

section Reflection

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

omit [Fintype J] [DecidableEq J] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
/-- The orientation matrix `O = diag(η)`, `η_σ = -1` on links normal to the mirror direction `ν`,
is orthogonal. -/
theorem normalLinkSign_mul_transpose [DecidableEq S] (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2) :
    (diagonal fun σ ↦ if (L σ).2 = ν then (-1 : ℝ) else 1) *
      (diagonal fun σ ↦ if (L σ).2 = ν then (-1 : ℝ) else 1)ᵀ = 1 := by
  rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext σ
  split_ifs <;> norm_num

omit [Fintype J] [DecidableEq J] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
/-- The orientation signs `η • A` of the covering reflection are the orientation matrix applied to
`A`. -/
theorem units_smul_eq_normalLinkSign_mulVec [DecidableEq S] (ν : Fin 2)
    (L : S → (Fin 2 → ℤ) × Fin 2) (A : S → ℝ) :
    (fun σ ↦ if (L σ).2 = ν then (-1 : ℤˣ) else 1) • A =
      (diagonal fun σ ↦ if (L σ).2 = ν then (-1 : ℝ) else 1) *ᵥ A := by
  funext σ
  rw [mulVec_diagonal, Pi.smul_apply']
  split_ifs <;> simp

omit [Fintype J] [DecidableEq J] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
/-- The reflected Weyl exponent `-Oᵀ δ` of `Lp.arrowCongrSL_regularizedKernel` at the orientation
matrix is the reflected exponent `-θ_s*⁻¹ δ` of the gauge grading. -/
theorem toLp_neg_normalLinkSign_mulVec [DecidableEq S] (ν : Fin 2)
    (L : S → (Fin 2 → ℤ) × Fin 2) (δ : EuclideanSpace ℝ S) :
    (WithLp.toLp 2 (-((diagonal fun σ ↦ if (L σ).2 = ν then (-1 : ℝ) else 1)ᵀ *ᵥ δ.ofLp)) :
      EuclideanSpace ℝ S) = -(normalLinkReflection ν L).symm δ := by
  rw [normalLinkReflection_symm_apply, diagonal_transpose]
  ext σ
  simp only [PiLp.neg_apply, Pi.neg_apply, mulVec_diagonal]
  split_ifs <;> simp

/-- **Phases under the source antiunitary, as operators** (QED3.tex 31a47c5:3074–3075):
`J e^{i⟨δ, A⟩} J⁻¹ = e^{i⟨δ', A⟩}` with the reflected exponent `δ' = -θ_s*⁻¹ δ`. -/
theorem pauliLocalReflection_arrowCongrSL_weyl (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (δ : EuclideanSpace ℝ S) :
    (pauliLocalReflection (J := J) ν L).arrowCongrSL (pauliLocalReflection ν L)
        (Lp.weyl _ δ) = Lp.weyl _ (-(normalLinkReflection ν L).symm δ) := by
  have hδ : (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then δ σ else -δ σ : EuclideanSpace ℝ S) =
      -(normalLinkReflection ν L).symm δ := by
    rw [normalLinkReflection_symm_apply]
    ext σ
    simp only [PiLp.neg_apply]
    split_ifs <;> simp
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.arrowCongrSL_apply, pauliLocalReflection_weyl,
    LinearIsometryEquiv.apply_symm_apply, hδ]


/-- **Gaussian symbols under the source antiunitary** (QED3.tex 31a47c5:3073–3077): for
`u(ξ) = c e^{-⟨E, Q E⟩ + ⟨λ, E⟩} Υ` at `E = 2πξ`, `J u(E) J⁻¹ = u'(E)` with
`u'(ξ) = conj(c) e^{-⟨E, Oᵀ Q O E⟩ + ⟨-Oᵀ conj λ, E⟩} U conj(Υ) U*`. -/
theorem pauliLocalReflection_arrowCongrSL_fourierMultiplier_gaussian [DecidableEq S] (ν : Fin 2)
    (L : S → (Fin 2 → ℤ) × Fin 2) (Q : Matrix S S ℝ) (lam : S → ℂ) (cc : ℂ)
    (Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (u u' : EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))
    (hu : ∀ ξ, u ξ = (cc * EuclideanSpace.scaledGaussian Q lam ξ) • Υ) :
    let O : Matrix S S ℝ := diagonal fun σ ↦ if (L σ).2 = ν then -1 else 1
    (∀ ξ, u' ξ = (starRingEnd ℂ cc * EuclideanSpace.scaledGaussian (Oᵀ * Q * O)
      (-(Oᵀ.map ofReal *ᵥ star lam)) ξ) •
        (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) Υ) →
    (pauliLocalReflection (J := J) ν L).arrowCongrSL (pauliLocalReflection ν L)
        (Lp.fourierMultiplierStarAlgHom _ u) = Lp.fourierMultiplierStarAlgHom _ u' := by
  intro O hu'
  have hg : ∀ ξ, u' ξ = Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection ν.succ *
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (u (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then ξ σ else -ξ σ))).map star *
      (pauliFockReflection ν.succ)ᴴ) := by
    intro ξ
    have hξ : (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then ξ σ else -ξ σ : EuclideanSpace ℝ S) =
        WithLp.toLp 2 (-(O *ᵥ ξ.ofLp)) := by
      ext σ
      simp only [O, Pi.neg_apply, mulVec_diagonal]
      split_ifs <;> simp
    rw [← pauliFockConj_arrowCongrSL, hξ, hu, map_smulₛₗ, map_mul,
      EuclideanSpace.conj_scaledGaussian_neg_mulVec, hu']
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.arrowCongrSL_apply,
    pauliLocalReflection_fourierMultiplier ν L u u' hg, LinearIsometryEquiv.apply_symm_apply]

/-- The reflected Gaussian symbol is a bounded continuous symbol whenever the original one is
(witness for the symbol hypothesis of the reflected presentation). -/
theorem exists_pauliLocalReflection_gaussianSymbol [DecidableEq S] (ν : Fin 2)
    (L : S → (Fin 2 → ℤ) × Fin 2) (Q : Matrix S S ℝ) (lam : S → ℂ) (cc : ℂ)
    (Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (u : EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))
    (hu : ∀ ξ, u ξ = (cc * EuclideanSpace.scaledGaussian Q lam ξ) • Υ) :
    let O : Matrix S S ℝ := diagonal fun σ ↦ if (L σ).2 = ν then -1 else 1
    ∃ u' : EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))),
      ∀ ξ, u' ξ = (starRingEnd ℂ cc * EuclideanSpace.scaledGaussian (Oᵀ * Q * O)
        (-(Oᵀ.map ofReal *ᵥ star lam)) ξ) •
          (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) Υ := by
  intro O
  refine ⟨(u.compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans (normalLinkReflection ν L),
    ((LinearIsometryEquiv.neg ℝ).trans (normalLinkReflection ν L)).continuous⟩).comp
      ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν))
      ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν)).lipschitz, fun ξ ↦ ?_⟩
  have harg : ((LinearIsometryEquiv.neg ℝ).trans (normalLinkReflection ν L)) ξ =
      WithLp.toLp 2 (-(O *ᵥ ξ.ofLp)) := by
    ext σ
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
      normalLinkReflection_apply, PiLp.neg_apply, O, Pi.neg_apply, mulVec_diagonal]
    split_ifs <;> simp
  rw [BoundedContinuousFunction.comp_apply, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk, harg, hu, map_smulₛₗ, map_mul,
    EuclideanSpace.conj_scaledGaussian_neg_mulVec]

/-- **The reflected Gaussian presentation** (QED3.tex 31a47c5:3071–3077): conjugation by the source
antiunitary maps the normal form `∑ⱼ e^{i⟨δⱼ, A⟩} uⱼ(E)` to the normal form with exponents
`-θ_s*⁻¹ δⱼ`, quadratic forms `Oᵀ Qⱼ O`, linear parameters `-Oᵀ conj λⱼ`, constants `conj cⱼ` and
Fock coefficients `U conj(Υⱼ) U*`. -/
theorem pauliLocalReflection_arrowCongrSL_sum_weyl_mul_fourierMultiplier [DecidableEq S]
    (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2) {κ : Type*} [Fintype κ]
    (δ : κ → EuclideanSpace ℝ S) (Q : κ → Matrix S S ℝ) (lam : κ → S → ℂ) (cc : κ → ℂ)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (u u' : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j) :
    let O : Matrix S S ℝ := diagonal fun σ ↦ if (L σ).2 = ν then -1 else 1
    (∀ j ξ, u' j ξ = (starRingEnd ℂ (cc j) * EuclideanSpace.scaledGaussian (Oᵀ * Q j * O)
      (-(Oᵀ.map ofReal *ᵥ star (lam j))) ξ) •
        (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) (Υ j)) →
    (pauliLocalReflection (J := J) ν L).arrowCongrSL (pauliLocalReflection ν L)
        (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) =
      ∑ j, Lp.weyl _ (-(normalLinkReflection ν L).symm (δ j)) *
        Lp.fourierMultiplierStarAlgHom _ (u' j) := by
  intro O hu'
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearIsometryEquiv.arrowCongrSL_mul, pauliLocalReflection_arrowCongrSL_weyl,
    pauliLocalReflection_arrowCongrSL_fourierMultiplier_gaussian ν L (Q j) (lam j) (cc j) (Υ j)
      (u j) (u' j) (hu j) (hu' j)]

/-- **The reflected kernel is the kernel of the reflected presentation**: the kernel
`U conj(k(η A, η B)) U*` of `reflection_pauli_regularizedCoverLatticeInsKernel` is the sum of the
regularized kernels of the reflected Gaussian presentation, at every heat parameter `t`. The matrix
coordinates are read with the order's decidable equality, as in that theorem. -/
theorem pauliFockReflection_mul_sum_regularizedKernel_map_star_mul [DecidableEq S] (ν : Fin 2)
    (L : S → (Fin 2 → ℤ) × Fin 2) {κ : Type*} [Fintype κ] (t : ℝ) (Q : κ → Matrix S S ℝ)
    (lam : κ → S → ℂ) (cc : κ → ℂ) (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (A B : S → ℝ) :
    let η : S → ℤˣ := fun σ ↦ if (L σ).2 = ν then -1 else 1
    let O : Matrix S S ℝ := diagonal fun σ ↦ if (L σ).2 = ν then -1 else 1
    pauliFockReflection ν.succ * (∑ j, (@Matrix.toEuclideanCLM ℂ
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
        (WithLp.toLp 2 (η • A)) (WithLp.toLp 2 (η • B)))).map star *
        (pauliFockReflection ν.succ)ᴴ =
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Oᵀ * Q j * O) (-(Oᵀ.map ofReal *ᵥ star (lam j)))
          (starRingEnd ℂ (cc j)) (-(normalLinkReflection ν L).symm (δ j))
          ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) (Υ j))
          (WithLp.toLp 2 A) (WithLp.toLp 2 B)) := by
  intro η O
  have hO : O * Oᵀ = 1 := normalLinkSign_mul_transpose ν L
  have hη (A : S → ℝ) : (WithLp.toLp 2 (η • A) : EuclideanSpace ℝ S) =
      WithLp.toLp 2 (O *ᵥ (WithLp.toLp 2 A : EuclideanSpace ℝ S).ofLp) := by
    rw [WithLp.ofLp_toLp]
    exact congrArg _ (units_smul_eq_normalLinkSign_mulVec ν L A)
  have hterm (N : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) :
      pauliFockReflection ν.succ * ((@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          N).map star * (pauliFockReflection ν.succ)ᴴ =
      (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) N) := by
    have h1 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (pauliFockConj_arrowCongrSL (J := J) ν N)
    rw [StarAlgEquiv.symm_apply_apply] at h1
    rw [Matrix.toEuclideanCLM_symm_congr _ inferInstance N,
      Matrix.toEuclideanCLM_symm_congr _ inferInstance
        ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) N), h1]
  have hmap (M : κ → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ) :
      (∑ j, M j).map star = ∑ j, (M j).map star := by
    ext a b
    simp only [Matrix.map_apply, Matrix.sum_apply, star_sum]
  rw [hmap, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm, hη A, hη B, Lp.arrowCongrSL_regularizedKernel (pauliFockConj J ν) hO,
    toLp_neg_normalLinkSign_mulVec]


/-- **`Θ_θ G[k_P] = G[k_{P^θ}]` for a graded Gaussian presentation** (QED3.tex 31a47c5:3071–3081):
the spatial reflection of the covering insertion of the regularized kernel of a presentation `P`
is the covering insertion, at the reflected placement, of the regularized kernel of the reflected
presentation `P^θ` (`pauliLocalReflection_arrowCongrSL_sum_weyl_mul_fourierMultiplier`). Every heat
parameter `t` is allowed; `t = 1/4` gives `G_X` and `t = 1/8` gives `G'_X`. -/
theorem reflection_pauli_coverLatticeInsKernel_heatSandwich [DecidableEq S] {κ : Type*}
    [Fintype κ] {q : ℝ} (hq : 0 < q) (ν : Fin 2) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ : ℝ)
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) (t : ℝ)
    (δ : κ → EuclideanSpace ℝ S) (Q : κ → Matrix S S ℝ) (lam : κ → S → ℂ) (cc : κ → ℂ)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (hΥ : ∀ j, Υ j ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j))
    (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)
    let O : Matrix S S ℝ := diagonal fun σ ↦ if (L σ).2 = ν then -1 else 1
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
          (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
            (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
              (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
            (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
              (WithLp.toLp 2 A) (WithLp.toLp 2 B)))
          (CubicalCochain.pullback (fun z ↦ g • z) (Equiv.refl _)
            (fun i ↦ if i = ν.succ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â)) =
      coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L' (fun j ↦ h • yJ j)
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Oᵀ * Q j * O) (-(Oᵀ.map ofReal *ᵥ star (lam j)))
            (starRingEnd ℂ (cc j)) (-(normalLinkReflection ν L).symm (δ j))
            ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) (Υ j))
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) Â := by
  intro ε g h θ L' O
  refine (reflection_pauli_regularizedCoverLatticeInsKernel hq ν c x b w ρ t₀ yJ L δ Υ hΥ t
    Q lam cc Â).trans ?_
  exact congrArg (fun k ↦ coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L'
    (fun j ↦ h • yJ j) k Â) (funext fun A ↦ funext fun B ↦
      pauliFockReflection_mul_sum_regularizedKernel_map_star_mul ν L t Q lam cc δ Υ A B)

/-- **The reflected local operator and its Gaussian presentation** (QED3.tex 31a47c5:3071–3081):
for a Gaussian presentation of `X` with every condition of a local presentation of `𝔚(S, Λ)`
(positive semidefinite forms, integer charges, graded Fock coefficients), the reflected operator
`X^θ = J X J⁻¹` has the reflected presentation, which satisfies the same conditions for the
reflected links `L'` and modes `h y_j`, and `‖X^θ‖ = ‖X‖`. -/
theorem pauliLocalReflection_gaussianPresentation [DecidableEq S] {κ : Type*} [Fintype κ]
    {q : ℝ} (ν : Fin 2) (c : ℤ) (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hδ : ∀ j, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) (δ j))
    (hΥ : ∀ j, Υ j ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j))
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) :
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    let O : Matrix S S ℝ := diagonal fun σ ↦ if (L σ).2 = ν then -1 else 1
    ∃ u' : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))),
      (∀ j ξ, u' j ξ = (starRingEnd ℂ (cc j) * EuclideanSpace.scaledGaussian (Oᵀ * Q j * O)
        (-(Oᵀ.map ofReal *ᵥ star (lam j))) ξ) •
          (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) (Υ j)) ∧
      (pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X =
        ∑ j, Lp.weyl _ (-(normalLinkReflection ν L).symm (δ j)) *
          Lp.fourierMultiplierStarAlgHom _ (u' j) ∧
      (∀ j, (Oᵀ * Q j * O).PosSemidef) ∧
      (∀ j, HasIntegerCharge 0 q (fun σ ↦
        linkEquiv (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2))
        (-(normalLinkReflection ν L).symm (δ j))) ∧
      (∀ j, (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) (Υ j) ∈ gaugeGrading
        (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (h • yJ m.1))
          modeCharge)
        (linkCoboundary 0 fun σ ↦ linkEquiv
          (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)).toAddMonoidHom
        (-(normalLinkReflection ν L).symm (δ j))) ∧
      ‖(pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X‖ = ‖X‖ := by
  intro h O
  choose u' hu' using fun j ↦
    exists_pauliLocalReflection_gaussianSymbol ν L (Q j) (lam j) (cc j) (Υ j) (u j) (hu j)
  refine ⟨u', hu', ?_, fun j ↦ ?_, fun j ↦ hasIntegerCharge_mirrorReflection ν c L (hδ j),
    fun j ↦ pauliFockConj_mem_gaugeGrading ν c yJ L (hΥ j), norm_pauliLocalReflection_conj ν L X⟩
  · rw [hX]
    exact pauliLocalReflection_arrowCongrSL_sum_weyl_mul_fourierMultiplier ν L δ Q lam cc Υ u u'
      hu hu'
  · have hPSD := (hQ j).conjTranspose_mul_mul_same O
    rwa [conjTranspose_eq_transpose_of_trivial] at hPSD

/-- **`Θ_θ G_X = G_{X^θ}` with `‖X^θ‖ = ‖X‖`** (QED3.tex 31a47c5:3071–3081, a spatial coordinate
reflection `θ` in the direction `ν.succ` with mirror offset `c`). Let `X ∈ 𝔚(S, Λ)` and let the
insertions be built from the regularized kernels at heat parameter `t > 0` of an arbitrary Gaussian
presentation of `X` and of an arbitrary Gaussian presentation of `X^θ = J X J⁻¹`
(`J = pauliLocalReflection`). Then `X^θ ∈ 𝔚` of the reflected links `L'` and modes `h y_j`,
`‖X^θ‖ = ‖X‖`, and the reflection of the covering insertion `G_X` is the covering insertion
`G_{X^θ}` at the reflected placement. For `t = 1/4` these are `G_X`, `G_{X^θ}`; for `t = 1/8` they
are `G'_X`, `G'_{X^θ}`. This is the spatial-reflection case of the printed sentence; the time
direction (`Θ_c G_X = G_{X*}`) is `obsReflect_timeMirror_coverLatticeInsKernel_localWeyl`. -/
theorem reflection_pauli_coverLatticeInsKernel_localWeyl [DecidableEq S] {κ κ' : Type*}
    [Fintype κ] [Fintype κ'] {q : ℝ} (hq : 0 < q) (ν : Fin 2) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ : ℝ)
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      fun σ ↦ linkEquiv (L σ))
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ}
    {cc' : κ' → ℂ} {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (hX' : (pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X =
      ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j))
    (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)
    (pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X ∈ localWeylAlgebra 0 q
        (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (h • yJ m.1)) modeCharge
        (fun σ ↦ linkEquiv (L' σ)) ∧
      ‖(pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X‖ = ‖X‖ ∧
      reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
          (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
            (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
              (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
            (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
              (WithLp.toLp 2 A) (WithLp.toLp 2 B)))
          (CubicalCochain.pullback (fun z ↦ g • z) (Equiv.refl _)
            (fun i ↦ if i = ν.succ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â)) =
      coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L' (fun j ↦ h • yJ j)
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) Â := by
  intro ε g h θ L'
  refine ⟨pauliLocalReflection_mem_localWeylAlgebra ν c yJ L hx,
    norm_pauliLocalReflection_conj ν L X, ?_⟩
  have hP₀ : ∃ (n : ℕ) (δ₀ : Fin n → EuclideanSpace ℝ S) (Q₀ : Fin n → Matrix S S ℝ)
      (lam₀ : Fin n → S → ℂ) (a₀ : Fin n → ℂ)
      (Υ₀ : Fin n → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
      (u₀ : Fin n → EuclideanSpace ℝ S →ᵇ
        (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
          EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))),
      (∀ j, (Q₀ j).PosSemidef) ∧ (∀ j, Υ₀ j ∈ gaugeGrading
        (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
        (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ₀ j)) ∧
      (∀ j ξ, u₀ j ξ = (a₀ j * EuclideanSpace.scaledGaussian (Q₀ j) (lam₀ j) ξ) • Υ₀ j) ∧
      X = ∑ j, Lp.weyl _ (δ₀ j) * Lp.fourierMultiplierStarAlgHom _ (u₀ j) := by
    obtain ⟨n, δ₀, Q₀, lam₀, a₀, M₀, u₀, hQ₀, -, hM₀, hu₀, hX₀⟩ :=
      exists_sum_weyl_mul_gaussian_hasIntegerCharge hx
    exact ⟨n, δ₀, Q₀, lam₀, a₀, _, u₀, hQ₀, hM₀, hu₀, hX₀⟩
  obtain ⟨n, δ₀, Q₀, lam₀, a₀, Υ₀, u₀, hQ₀, hM₀, hu₀, hX₀⟩ := hP₀
  let O : Matrix S S ℝ := diagonal fun σ ↦ if (L σ).2 = ν then -1 else 1
  choose u₁ hu₁ using fun j ↦ exists_pauliLocalReflection_gaussianSymbol ν L (Q₀ j) (lam₀ j)
    (a₀ j) (Υ₀ j) (u₀ j) (hu₀ j)
  have hX₁ := (congrArg ((pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L))
    hX₀).trans (pauliLocalReflection_arrowCongrSL_sum_weyl_mul_fourierMultiplier ν L δ₀ Q₀ lam₀
      a₀ _ u₀ u₁ hu₀ hu₁)
  have hQ₁ (j : Fin n) : (Oᵀ * Q₀ j * O).PosSemidef := by
    have hPSD := (hQ₀ j).conjTranspose_mul_mul_same O
    rwa [conjTranspose_eq_transpose_of_trivial] at hPSD
  have hk (A B : S → ℝ) :
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B)) =
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q₀ j) (lam₀ j) (a₀ j) (δ₀ j) (Υ₀ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B)) := by
    rw [← map_sum, ← map_sum, Lp.sum_regularizedKernel_eq_of_sum_eq ht hQ lam cc δ Υ u hu hQ₀
      lam₀ a₀ δ₀ _ u₀ hu₀ (hX.symm.trans hX₀)]
  have hk' (A B : S → ℝ) :
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Oᵀ * Q₀ j * O) (-(Oᵀ.map ofReal *ᵥ star (lam₀ j)))
          (starRingEnd ℂ (a₀ j)) (-(normalLinkReflection ν L).symm (δ₀ j))
          ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) (Υ₀ j))
          (WithLp.toLp 2 A) (WithLp.toLp 2 B)) =
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B)) := by
    rw [← map_sum, ← map_sum, Lp.sum_regularizedKernel_eq_of_sum_eq ht hQ₁ _ _ _ _ u₁ hu₁ hQ'
      lam' cc' δ' Υ' u' hu' (hX₁.symm.trans hX')]
  refine (congrArg (fun k ↦ reflection
      (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
      (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ k
        (CubicalCochain.pullback (fun z ↦ g • z) (Equiv.refl _)
          (fun i ↦ if i = ν.succ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â)))
      (funext fun A ↦ funext fun B ↦ hk A B)).trans
    ((reflection_pauli_coverLatticeInsKernel_heatSandwich hq ν c x b w ρ t₀ yJ L t δ₀ Q₀ lam₀
      a₀ _ hM₀ Â).trans ?_)
  exact congrArg (fun k ↦ coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L'
    (fun j ↦ h • yJ j) k Â) (funext fun A ↦ funext fun B ↦ hk' A B)

end Reflection

section Translation

variable {J s : Type*} [Fintype J] [Fintype s] [LinearOrder (J × Fin 2 × s)]

/-- **Translates of `G_X`** (QED3.tex 31a47c5:3077–3081, "translations act by the corresponding
unitary relabeling"): a lattice translation by `v` maps the covering insertion `G_X` to the
covering insertion of the same operator `X^g = X` at the translated placement (time `t₀ + v₀`,
links, crossing sites and mode sites moved by `v`). `X` lies in the local algebra of the translated
links and modes exactly when it lies in the original one; its labelled Hilbert space and norm are
unchanged. Both insertions may be built from arbitrary Gaussian presentations of `X`. -/
theorem obsTranslate_coverLatticeInsKernel_localWeyl {n : ℕ} {S κ κ' : Type*} [Fintype S]
    [DecidableEq S] [Fintype κ] [Fintype κ'] (v : Fin (n + 1) → ℤ)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × s))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × s))) 2 (volume : Measure (EuclideanSpace ℝ S))}
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s))}
    {u : κ → EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s)))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ}
    {cc' : κ' → ℂ} {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s)))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (hX' : X = ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j)) :
    (X ∈ localWeylAlgebra 0 q (fun m : J × Fin 2 × s ↦ vertexEquiv (yJ m.1 + Fin.tail v))
        modeCharge (fun σ ↦ linkEquiv ((L σ).1 + Fin.tail v, (L σ).2)) ↔
      X ∈ localWeylAlgebra 0 q (fun m : J × Fin 2 × s ↦ vertexEquiv (yJ m.1)) modeCharge
        (fun σ ↦ linkEquiv (L σ))) ∧
    obsTranslate v (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ
      (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × s))
        inferInstance inferInstance (@Finset.decidableEq (J × Fin 2 × s)
          (@LinearOrder.toDecidableEq (J × Fin 2 × s) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B)))) =
      coverLatticeInsKernel (fun j ↦ ((x j).1 + v, (x j).2)) b V ε w ρ q (t₀ + v 0)
        (fun σ ↦ ((L σ).1 + Fin.tail v, (L σ).2)) (fun j ↦ yJ j + Fin.tail v)
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × s))
          inferInstance inferInstance (@Finset.decidableEq (J × Fin 2 × s)
            (@LinearOrder.toDecidableEq (J × Fin 2 × s) inferInstance))).symm
          (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) := by
  refine ⟨?_, ?_⟩
  · have hW := localWeylAlgebra_translate 0 q
      (fun m : J × Fin 2 × s ↦ vertexEquiv (yJ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L σ)) (Fin.tail v)
    exact Iff.of_eq (congrArg (X ∈ ·) hW)
  · rw [obsTranslate_coverLatticeInsKernel]
    refine congrArg (coverLatticeInsKernel (fun j ↦ ((x j).1 + v, (x j).2)) b V ε w ρ q
      (t₀ + v 0) (fun σ ↦ ((L σ).1 + Fin.tail v, (L σ).2)) (fun j ↦ yJ j + Fin.tail v))
      (funext fun A ↦ funext fun B ↦ ?_)
    rw [← map_sum, ← map_sum, Lp.sum_regularizedKernel_eq_of_sum_eq ht hQ lam cc δ Υ u hu hQ'
      lam' cc' δ' Υ' u' hu' (hX.symm.trans hX')]

end Translation

end AbelianGauge
