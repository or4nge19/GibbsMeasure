/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.EuclideanConjugation
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra.Isometry
public import GibbsMeasure.Mathlib.Analysis.Matrix.EuclideanConjugation
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.IsometryEquivCongr
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompIsometry
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompMeasurableEquiv
public import GibbsMeasure.Model.AbelianGauge.CoverFockReflection
public import GibbsMeasure.Model.AbelianGauge.SliceLocalNorm

/-!
# The local Pauli antiunitary

The source antiunitary of `QED3/QED3.tex` (31a47c5):3071–3072 acts on the
existing local Weyl Hilbert space. Its finite link coordinates change orientation,
and its original Fock coordinates transform by `pauliFockReflection` after
conjugation. The bounded-operator transport preserves the operator norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace AbelianGauge

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- The printed local antiunitary on exactly the original finite link and mode labels. -/
def pauliLocalReflection (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2) :
    Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) ≃ₗᵢ⋆[ℂ]
    Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) :=
  let h := LinearIsometryEquiv.piLpCongrRight 2 fun σ : S ↦
    if (L σ).2 = ν then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let u := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection (J := J) ν.succ),
      Unitary.map_mem Matrix.toEuclideanCLM (pauliFockReflection_mem_unitary ν.succ)⟩
  (Lp.compMeasurableEquivₗᵢ ℂ h.toMeasurableEquiv h.measurePreserving).trans
    ((EuclideanSpace.conjLIE.trans u).compLp 2 volume)

/-- The antiunitary has the printed formula `U conj(Φ(θ_s* A))`, almost everywhere. -/
theorem coeFn_pauliLocalReflection (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (f : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    pauliLocalReflection ν L f =ᵐ[volume] fun A ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection ν.succ)
        (WithLp.toLp 2 fun I ↦ star
          (f (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -A σ else A σ) I)) := by
  let h := LinearIsometryEquiv.piLpCongrRight 2 fun σ : S ↦
    if (L σ).2 = ν then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let u := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection (J := J) ν.succ),
      Unitary.map_mem Matrix.toEuclideanCLM (pauliFockReflection_mem_unitary ν.succ)⟩
  let a := EuclideanSpace.conjLIE.trans u
  filter_upwards [a.coeFn_compLp 2 volume
      (Lp.compMeasurableEquivₗᵢ ℂ h.toMeasurableEquiv h.measurePreserving f),
    Lp.coeFn_compMeasurableEquivₗᵢ ℂ h.toMeasurableEquiv h.measurePreserving f]
    with A h₁ h₂
  change (a.compLp 2 volume
    (Lp.compMeasurableEquivₗᵢ ℂ h.toMeasurableEquiv h.measurePreserving f)) A = _
  rw [h₁, h₂]
  have he : h A = WithLp.toLp 2 (fun σ ↦ if (L σ).2 = ν then -A σ else A σ) := by
    ext σ
    simp only [h, LinearIsometryEquiv.piLpCongrRight_apply]
    split_ifs <;> rfl
  change u (EuclideanSpace.conjLIE (f (h A))) = _
  rw [he]
  rfl

/-- The norm of every bounded operator is preserved by the constructed source reflection. -/
theorem norm_pauliLocalReflection_conj (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    ‖(pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X‖ = ‖X‖ :=
  ((pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L)).norm_map X

/-- `QED3.tex` (31a47c5):3075: the phase acquires the negative reflected exponent. -/
theorem pauliLocalReflection_weyl (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (δ : EuclideanSpace ℝ S)
    (f : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    pauliLocalReflection ν L (Lp.weyl _ δ f) =
      Lp.weyl _ (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then δ σ else -δ σ)
        (pauliLocalReflection ν L f) := by
  let h := LinearIsometryEquiv.piLpCongrRight 2 fun σ : S ↦
    if (L σ).2 = ν then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let u := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection (J := J) ν.succ),
      Unitary.map_mem Matrix.toEuclideanCLM (pauliFockReflection_mem_unitary ν.succ)⟩
  let a := EuclideanSpace.conjLIE.trans u
  have key := Lp.compLp_compMeasurePreserving_weyl h a δ f
  have he : -h.symm δ =
      WithLp.toLp 2 (fun σ ↦ if (L σ).2 = ν then δ σ else -δ σ) := by
    ext σ
    simp only [h, LinearIsometryEquiv.piLpCongrRight_symm,
      LinearIsometryEquiv.piLpCongrRight_apply, PiLp.neg_apply]
    split_ifs
    · exact neg_neg _
    · rfl
  rw [he] at key
  exact key

/-- The electric translation group transforms by oriented reflection of its parameter.
This is the bounded group law; no unbounded-generator domain assertion is included. -/
theorem pauliLocalReflection_translate (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (v : EuclideanSpace ℝ S)
    (f : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    pauliLocalReflection ν L (Lp.translate _ v f) =
      Lp.translate _ (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -v σ else v σ)
        (pauliLocalReflection ν L f) := by
  let h := LinearIsometryEquiv.piLpCongrRight 2 fun σ : S ↦
    if (L σ).2 = ν then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let u := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection (J := J) ν.succ),
      Unitary.map_mem Matrix.toEuclideanCLM (pauliFockReflection_mem_unitary ν.succ)⟩
  let a := EuclideanSpace.conjLIE.trans u
  have key := Lp.compLp_compMeasurePreserving_translate h a v f
  have he : h.symm v =
      WithLp.toLp 2 (fun σ ↦ if (L σ).2 = ν then -v σ else v σ) := by
    ext σ
    simp only [h, LinearIsometryEquiv.piLpCongrRight_symm,
      LinearIsometryEquiv.piLpCongrRight_apply]
    split_ifs <;> rfl
  rw [he] at key
  exact key

/-! ### The two factors of the antiunitary and the electric operators -/

/-- The orientation change `θ_s*` of the original links: the coordinate of every link normal to
the mirror direction `ν` changes sign. -/
def normalLinkReflection (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2) :
    EuclideanSpace ℝ S ≃ₗᵢ[ℝ] EuclideanSpace ℝ S :=
  LinearIsometryEquiv.piLpCongrRight 2 fun σ : S ↦
    if (L σ).2 = ν then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

omit [Fintype J] [DecidableEq J] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
theorem normalLinkReflection_apply (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (A : EuclideanSpace ℝ S) :
    normalLinkReflection ν L A = WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -A σ else A σ := by
  ext σ
  simp only [normalLinkReflection, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> rfl

variable (J) in
/-- The Fock antiunitary `x ↦ U conj(x)` of the source, `U = pauliFockReflection ν.succ`. -/
def pauliFockConj (ν : Fin 2) :
    EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ≃ₗᵢ⋆[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) :=
  EuclideanSpace.conjLIE.trans (Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection (J := J) ν.succ),
      Unitary.map_mem Matrix.toEuclideanCLM (pauliFockReflection_mem_unitary ν.succ)⟩)

/-- The source antiunitary is the orientation change followed by the Fock antiunitary. -/
theorem pauliLocalReflection_eq (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2) :
    pauliLocalReflection (J := J) ν L =
      (Lp.compMeasurableEquivₗᵢ ℂ (normalLinkReflection ν L).toMeasurableEquiv
        (normalLinkReflection ν L).measurePreserving).trans
        ((pauliFockConj J ν).compLp 2 volume) := rfl

/-- Conjugation by the Fock antiunitary is `M ↦ U conj(M) U*` on matrices. -/
theorem pauliFockConj_arrowCongrSL (ν : Fin 2)
    (M : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) :
    (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) M =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection ν.succ *
        ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm M).map star * (pauliFockReflection ν.succ)ᴴ) := by
  let U := pauliFockReflection (J := J) ν.succ
  let u := Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) U,
      Unitary.map_mem Matrix.toEuclideanCLM (pauliFockReflection_mem_unitary ν.succ)⟩
  have hus (z : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) :
      u.symm z = Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ z := by
    rw [← Matrix.star_eq_conjTranspose, map_star]
    rfl
  have hc (N : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ)
      (x : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) :
      EuclideanSpace.conjLIE (Matrix.toEuclideanCLM (𝕜 := ℂ) N (EuclideanSpace.conjLIE x)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (N.map star) x := by
    have ht := DFunLike.congr_fun (Matrix.conjLIE_arrowCongrSL_toEuclideanCLM N) x
    rw [LinearIsometryEquiv.arrowCongrSL_apply, EuclideanSpace.conjLIE_symm] at ht
    exact ht
  apply ContinuousLinearMap.ext
  intro z
  rw [LinearIsometryEquiv.arrowCongrSL_apply, map_mul, map_mul,
    mul_apply_eq_comp, mul_apply_eq_comp, ← hus, ← hc, StarAlgEquiv.apply_symm_apply]
  rfl

open scoped BoundedContinuousFunction in
/-- **Functions of the electric field under the source antiunitary**
(QED3.tex 31a47c5:3073–3074, bounded functional calculus): `J g(E) J⁻¹ = U conj(g(-θ_s* E)) U*`.
The characters `g` give `pauliLocalReflection_translate`; the generator is
`pauliLocalReflection_electric`. -/
theorem pauliLocalReflection_fourierMultiplier (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (g g' : EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))
    (hg : ∀ ξ, g' ξ = Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliFockReflection ν.succ *
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (g (WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then ξ σ else -ξ σ))).map star *
      (pauliFockReflection ν.succ)ᴴ))
    (f : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))) :
    pauliLocalReflection ν L (Lp.fourierMultiplierStarAlgHom _ g f) =
      Lp.fourierMultiplierStarAlgHom _ g' (pauliLocalReflection ν L f) := by
  have key := Lp.compLp_compMeasurePreserving_fourierMultiplier (normalLinkReflection ν L)
    (pauliFockConj J ν) g f
  have hsym : (g.compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans (normalLinkReflection ν L),
      ((LinearIsometryEquiv.neg ℝ).trans (normalLinkReflection ν L)).continuous⟩).comp
      ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν))
      ((pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν)).lipschitz = g' := by
    ext1 ξ
    have harg : ((LinearIsometryEquiv.neg ℝ).trans (normalLinkReflection ν L)) ξ =
        WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then ξ σ else -ξ σ := by
      ext σ
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
        normalLinkReflection_apply, PiLp.neg_apply, neg_neg]
    rw [BoundedContinuousFunction.comp_apply, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, harg, pauliFockConj_arrowCongrSL, hg]
  rw [hsym] at key
  exact key

open scoped LineDeriv SchwartzMap TemperedDistribution in
/-- Tempered derivatives under the source antiunitary: if `∂_{θ_s* m} f = g` in `L²`, then
`∂_m (J f) = J g`. -/
theorem pauliLocalReflection_lineDerivOp (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    {f g : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))} (m : EuclideanSpace ℝ S)
    (h : ∂_{normalLinkReflection ν L m} (f : 𝓢'(EuclideanSpace ℝ S,
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))) =
      (g : 𝓢'(EuclideanSpace ℝ S,
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))) :
    ∂_{m} ((pauliLocalReflection ν L f :
        Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
          (volume : Measure (EuclideanSpace ℝ S))) :
          𝓢'(EuclideanSpace ℝ S, EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))) =
      ((pauliLocalReflection ν L g :
        Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
          (volume : Measure (EuclideanSpace ℝ S))) :
          𝓢'(EuclideanSpace ℝ S, EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))) :=
  Lp.lineDerivOp_compLp_compMeasurePreserving (normalLinkReflection ν L) (pauliFockConj J ν) m h

open scoped LineDeriv SchwartzMap TemperedDistribution in
/-- **The electric operators under the source antiunitary** (QED3.tex 31a47c5:3073–3074):
`J` sends an oriented electric operator to the negative of the reflected one. With
`E_m = -i ∂_m` on its domain `{f ∈ L² | ∂_m f ∈ L²}`: if `E_{θ_s* m} f = e`, i.e.
`∂_{θ_s* m} f = i e`, then `J f` is in the domain of `E_m` and `E_m (J f) = -J e`. -/
theorem pauliLocalReflection_electric (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    {f e : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S))} (m : EuclideanSpace ℝ S)
    (h : ∂_{normalLinkReflection ν L m} (f : 𝓢'(EuclideanSpace ℝ S,
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))) =
      ((Complex.I • e : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
          (volume : Measure (EuclideanSpace ℝ S))) :
          𝓢'(EuclideanSpace ℝ S, EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))) :
    ∂_{m} ((pauliLocalReflection ν L f :
        Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
          (volume : Measure (EuclideanSpace ℝ S))) :
          𝓢'(EuclideanSpace ℝ S, EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))) =
      ((Complex.I • -pauliLocalReflection ν L e :
        Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
          (volume : Measure (EuclideanSpace ℝ S))) :
          𝓢'(EuclideanSpace ℝ S, EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))) := by
  rw [pauliLocalReflection_lineDerivOp ν L m h, map_smulₛₗ, Complex.conj_I, neg_smul, smul_neg]

end AbelianGauge
